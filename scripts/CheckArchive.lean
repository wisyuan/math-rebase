import Std

/-!
在仓库根目录运行 `lean --run scripts/CheckArchive.lean`。
登记表的每个数据行依次为编号、名称、状态、说明。仅检查归档，不修改文件。
`--resolve 编号` 查询现行整题引用。数学等价性和发布凭据由研究者核实。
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

def columns (row : String) : List String :=
  (row.splitOn "|").map fun s => s.trimAscii.toString

def loadRegistry : IO Registry := do
  let mut reg : Registry := {}
  let mut lineNo := 0
  for raw in ← IO.FS.lines "docs/topics.md" do
    lineNo := lineNo + 1
    let row := raw.trimAscii.toString
    unless row.startsWith "|" do continue
    let [_, key, title, status, evidence, _] := columns row |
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

def checkName (reg : Registry) (path : FilePath) : IO (String × String × Entry) := do
  let name := path.fileName.getD ""
  let key :: date :: rest := ((name.dropSuffix ".md").toString.splitOn "-") |
    throw <| IO.userError s!"文件名应为 课题号-YYYYMMDD-标题.md，见 {path}"
  let some entry := reg[key]? | throw <| IO.userError s!"{path} 使用未登记编号 {key}"
  requireOk (key.length > 1 && validDate date) s!"{path} 的课题号或日期无效"
  let title := String.intercalate "-" rest
  requireOk (!title.isEmpty && !title.startsWith "-" && !title.endsWith "-" &&
      title.toList.all (fun c => !c.isWhitespace && !"()[]#?|".contains c))
    s!"请检查 {path} 的标题"
  return (key, title, entry)

def checkResult (reg : Registry) (path : FilePath) : IO Unit := do
  let (key, _, entry) ← checkName reg path
  let name := path.fileName.getD ""
  let folder := (key.splitOn ".").headD ""
  requireOk (path == FilePath.mk "docs/results" / folder / name)
    s!"{name} 应归入 docs/results/{folder}/"
  requireOk (entry.evidence.contains s!"](results/{folder}/{name})")
    s!"请在 docs/topics.md 的 {key} 行登记 {name}"
  let heading := (← IO.FS.lines path)[0]?.getD ""
  requireOk (heading.startsWith s!"# {key} ") s!"{name} 首行应以 # {key} 开头"

/-- 只接受规范的 UTC 日期或精确到秒的 UTC 时间，便于按原始精度比较。 -/
def validPublication (s : String) : Bool :=
  !s.startsWith "0000" &&
    ((s.length == 10 && (Std.Time.PlainDate.fromSQLDateString s).toOption.isSome) ||
     (s.length == 20 && s.endsWith "Z" &&
       (Std.Time.DateTime.fromISO8601String s).toOption.isSome))

/-- 日期只有日精度时排在同日所有时间之前，须把这一天的所有候选者一起比较。 -/
def primary (rows : List (String × String)) : String := Id.run do
  if rows.any (·.2 == "待核") then return "待定"
  let published := rows.filter (·.2 != "未发布")
  let some first := (published.map Prod.snd).min? | return "待定"
  let [(key, _)] := published.filter (fun r => r.2.startsWith first) | return "待定"
  return key

#guard validPublication "2026-12-15T09:30:00Z" && !validPublication "2026-02-29"
#guard primary [("A1", "2026-12-15T11:00:00Z"), ("B2", "2026-12-15T09:00:00Z")] == "B2"
#guard primary [("A1", "2026-12-15"), ("B2", "2026-12-15T09:00:00Z")] == "待定"
#guard primary [("A1", "2026-12-15"), ("B2", "2026-12-15")] == "待定"
#guard primary [("A1", "未发布"), ("B2", "2026-12-15"), ("C3", "2026-12-14")] == "C3"
#guard primary [("A1", "待核"), ("B2", "2026-12-15")] == "待定"
#guard primary [("A1", "未发布"), ("B2", "未发布")] == "待定"

structure Report where
  whole : Bool
  cite : String
  members : List String

def checkReport (reg : Registry) (path : FilePath) : IO (Option Report) := do
  let (key, title, _) ← checkName reg path
  let lines := (← IO.FS.lines path).toList.map fun s => s.trimAscii.toString
  let kind := (title.splitOn "-").headD ""
  requireOk ((kind == "重复报告" || kind == "等价报告") && title != kind &&
      (lines.headD "").startsWith s!"# {key} {kind}")
    s!"{path} 的文件名、报告类型或首行有误"
  let field (label : String) : IO String := do
    let mark := s!"**{label}** "
    let [line] := lines.filter (·.startsWith mark) |
      throw <| IO.userError s!"{path} 需要唯一的 {label} 字段"
    let value := (line.dropPrefix mark).trimAscii.toString
    requireOk (!value.isEmpty && !value.contains '〈') s!"请填写 {path} 的 {label}"
    return value
  let status ← field "状态"
  if status == "历史" then return none
  requireOk (status == "现行") s!"{path} 的状态应为现行或历史"
  let scope ← field "范围"
  requireOk (scope == "整题" || scope == "部分") s!"{path} 的范围应为整题或部分"
  let _ ← field "核验依据"
  let cite ← field "统一编号"
  let table := lines.dropWhile (fun s => !(s.startsWith "|" && (columns s)[1]? == some "编号"))
  let header :: divider :: body := table |
    throw <| IO.userError s!"{path} 缺少首次发布表"
  requireOk (columns header == ["", "编号", "首次发布（UTC）", "发布凭据", "原命题与版本", ""] &&
      columns divider == ["", "---", "---", "---", "---", ""]) s!"{path} 的发布表应沿用模板表头"
  let mut rows : List (String × String) := []
  for line in body.takeWhile (·.startsWith "|") do
    let ["", id, date, evidence, claim, ""] := columns line |
      throw <| IO.userError s!"{path} 的发布表需要四列，见 {line}"
    requireOk (id.length > 1 && reg.contains id && !rows.any (·.1 == id))
      s!"{path} 中的参与编号 {id} 未登记、重复或仅为路线"
    requireOk (!claim.isEmpty && !evidence.isEmpty && !line.contains '〈')
      s!"{path} 中 {id} 的命题或依据未填写"
    if date != "未发布" && date != "待核" then
      requireOk (validPublication date) s!"{path} 中 {id} 的发布时间无效"
      requireOk (evidence.contains "](" && !evidence.contains "]()")
        s!"{path} 中 {id} 缺少发布凭据链接"
    rows := (id, date) :: rows
  let members := rows.map Prod.fst
  requireOk (members.length ≥ 2 && members.contains key) s!"{path} 至少需要两个编号并包含 {key}"
  let expected := primary rows
  requireOk (cite == expected) s!"{path} 按首次发布时间应为 {expected}，报告填写的是 {cite}"
  return some ⟨scope == "整题", cite, members⟩

/-- 每个整题组只保留一份现行报告，所有旧号直接指向同一主编号。 -/
def loadReports (reg : Registry) : IO (Std.HashMap String String) := do
  let mut refs : Std.HashMap String String := {}
  let mut links : Std.HashSet (String × String) := {}
  for path in ← (FilePath.mk "docs/reports").walkDir do
    if path.extension != some "md" || path == "docs/reports/README.md" || (← path.isDir) then
      continue
    let some report ← checkReport reg path | continue
    let name := path.fileName.getD ""
    requireOk (path == FilePath.mk "docs/reports" / name) s!"{name} 应直接归入 docs/reports/"
    for key in report.members do
      if report.whole then
        requireOk (!refs.contains key) s!"{key} 出现在多份现行整题报告中，请合并比较全组"
        refs := refs.insert key report.cite
      let label := if !report.whole then "部分重合"
        else if report.cite == "待定" then "主编号待定"
        else if report.cite == key then "归并报告" else s!"统一引用 {report.cite}"
      let link := s!"[{label}](reports/{name})"
      requireOk (reg[key]?.any (·.evidence.contains link)) s!"请在登记表的 {key} 行添加 {link}"
      links := links.insert (key, name)
  for (key, entry) in reg do
    let cite := refs.getD key key
    requireOk ((entry.status == "已归并") == (cite != key && cite != "待定"))
      s!"登记表中 {key} 的归并状态与现行报告不符"
    for part in (entry.evidence.splitOn "](reports/").drop 1 do
      let name := (part.splitOn ")").headD ""
      requireOk (links.contains (key, name)) s!"{key} 引用了无效或不适用的报告，或重复引用了 {name}"
      -- 并行编辑可能使同一行同时保留两个指向同一报告却给出不同主编号的链接。
      links := links.erase (key, name)
  return refs

/-- 只给出当前可用的下一个编号，不预留、不写入。 -/
def nextKey (reg : Registry) (parent : String) : IO String := do
  let some entry := reg[parent]? | throw <| IO.userError s!"找不到父项 {parent}"
  requireOk (entry.status != "封存") s!"{parent} 已封存"
  requireOk (entry.status != "已归并") s!"{parent} 已归并，请用 --resolve 查询主编号"
  let base := if parent.length == 1 then parent else parent ++ "."
  let mut n := 0
  for (key, _) in reg do
    if parent? key == some parent then
      n := max n (((key.drop base.length).toString.toNat?).getD 0)
  return base ++ toString (n + 1)

end Archive

def main (args : List String) : IO Unit := do
  let reg ← Archive.loadRegistry
  let refs ← Archive.loadReports reg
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
  | ["--resolve", key] =>
    Archive.requireOk (key.length > 1 && reg.contains key) s!"找不到课题 {key}"
    let cite := refs.getD key key
    Archive.requireOk (cite != "待定") s!"{key} 的主编号待定，请并列注明来源"
    IO.println cite
  | _ => throw <| IO.userError "用法为 lean --run scripts/CheckArchive.lean [--next 父项编号 | --resolve 课题号]"
