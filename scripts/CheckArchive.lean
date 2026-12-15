import Std

/-!
在仓库根目录运行 `lean --run scripts/CheckArchive.lean`。
登记表的每个数据行依次为编号、名称、状态、说明。仅检查归档，不修改文件。
-/

open System

namespace Archive

def digits (s : String) : Bool := !s.isEmpty && s.toList.all Char.isDigit

def validKey (key : String) : Bool :=
  match key.toList with
  | [] => false
  | c :: rest =>
    c.isUpper && (rest.isEmpty || ((String.ofList rest).splitOn ".").all
      (fun n => digits n && !n.startsWith "0"))

def parent? (key : String) : Option String :=
  if key.length ≤ 1 then none
  else if key.contains '.' then some (String.intercalate "." (key.splitOn ".").dropLast)
  else some (key.take 1).toString

def validDate (s : String) : Bool :=
  s.length == 8 && digits s && !s.startsWith "0000" &&
    (Std.Time.PlainDate.fromSQLDateString
      s!"{s.take 4}-{(s.drop 4).take 2}-{s.takeEnd 2}").toOption.isSome

#guard validKey "A1.3.12.3" && parent? "A1.3.12.3" == some "A1.3.12"
#guard parent? "A12" == some "A" && parent? "A" == none
#guard ["A0", "B01", "A1.", "C1..3", "A1_2", "a3", "AA2"].all (!validKey ·)
#guard validDate "20261215" && validDate "20240229" && !validDate "20260229"

structure Entry where
  status : String
  evidence : String
  line : Nat

abbrev Registry := Std.HashMap String Entry

def requireOk (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def loadRegistry : IO Registry := do
  let mut reg : Registry := {}
  let mut lineNo := 0
  for raw in ← IO.FS.lines "docs/topics.md" do
    lineNo := lineNo + 1
    let row := raw.trimAscii.toString
    unless row.startsWith "|" do continue
    let cols := (row.splitOn "|").map fun s => s.trimAscii.toString
    let [_, key, title, status, evidence, _] := cols |
      throw <| IO.userError s!"docs/topics.md 第 {lineNo} 行需要四列"
    if key == "编号" || key == "---" then continue
    requireOk (validKey key && !title.isEmpty && !status.isEmpty)
      s!"docs/topics.md 第 {lineNo} 行的编号、名称或状态无效，编号为 {key}"
    if let some original := reg[key]? then
      throw <| IO.userError s!"课题 {key} 重号，见第 {original.line} 行和第 {lineNo} 行"
    reg := reg.insert key ⟨status, evidence, lineNo⟩
  requireOk (!reg.isEmpty) "docs/topics.md 中未找到课题"
  for (key, entry) in reg do
    if let some parent := parent? key then
      let some owner := reg[parent]? |
        throw <| IO.userError s!"{key} 缺少父项 {parent}"
      requireOk (owner.status != "封存" || entry.status == "封存")
        s!"{parent} 已封存，请核对 {key} 的状态"
    for part in (entry.evidence.splitOn "](results/").drop 1 do
      let link := ((part.splitOn ")").headD "").splitOn "#" |>.headD ""
      let path := FilePath.mk "docs/results" / link
      requireOk (← path.pathExists) s!"{key} 的成果链接失效，找不到 {path}"
  return reg

def checkResult (reg : Registry) (path : FilePath) : IO Unit := do
  let name := path.fileName.getD ""
  let key :: date :: rest := ((name.dropSuffix ".md").toString.splitOn "-") |
    throw <| IO.userError s!"文件名应为 课题号-YYYYMMDD-标题.md，见 {path}"
  let some entry := reg[key]? | throw <| IO.userError s!"{path} 使用未登记编号 {key}"
  requireOk (key.length > 1 && validDate date) s!"{path} 的课题号或日期无效"
  let title := String.intercalate "-" rest
  requireOk (!title.isEmpty && !title.startsWith "-" && !title.endsWith "-" &&
      title.toList.all (fun c => !c.isWhitespace && !"()[]#?|".contains c))
    s!"请检查 {path} 的标题"
  let folder := (key.splitOn ".").headD ""
  requireOk (path == FilePath.mk "docs/results" / folder / name)
    s!"{name} 应归入 docs/results/{folder}/"
  requireOk (entry.evidence.contains s!"](results/{folder}/{name})")
    s!"请在 docs/topics.md 的 {key} 行登记 {name}"
  let heading := (← IO.FS.lines path)[0]?.getD ""
  requireOk (heading.startsWith s!"# {key} ") s!"{name} 首行应以 # {key} 开头"

/-- 只给出当前可用的下一个编号，不预留、不写入。 -/
def nextKey (reg : Registry) (parent : String) : IO String := do
  let some entry := reg[parent]? | throw <| IO.userError s!"找不到父项 {parent}"
  requireOk (entry.status != "封存") s!"{parent} 已封存"
  let base := if parent.length == 1 then parent else parent ++ "."
  let mut n := 0
  for (key, _) in reg do
    if parent? key == some parent then
      n := max n (((key.drop base.length).toString.toNat?).getD 0)
  return base ++ toString (n + 1)

end Archive

def main (args : List String) : IO Unit := do
  let reg ← Archive.loadRegistry
  let mut count := 0
  for path in ← (System.FilePath.mk "docs/results").walkDir do
    if path.extension != some "md" || (← path.isDir) then continue
    Archive.checkResult reg path
    count := count + 1
  match args with
  | [] =>
    let routes := reg.toList.countP (fun (k, _) => k.length == 1)
    IO.println s!"已核对 {routes} 条路线、{reg.size - routes} 个课题和 {count} 份文字成果。"
  | ["--next", parent] => IO.println (← Archive.nextKey reg parent)
  | _ => throw <| IO.userError "用法为 lean --run scripts/CheckArchive.lean [--next 父项编号]"
