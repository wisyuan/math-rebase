import Lake

open Lake DSL

package «math-rebase» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib MathRebase

@[test_driver]
lean_lib MathRebaseTest

/-- 构建后按模块重放证明，每个进程只加载当前模块及其依赖。 -/
script replay do
  let env ← getAugmentedEnv
  let files ← (System.FilePath.mk "MathRebase").walkDir
  let modules := (files.filter (·.extension == some "lean")).map fun file =>
    String.intercalate "." (file.withExtension "").components
  if modules.isEmpty then
    IO.eprintln "没有找到研究模块"
    return 1
  for name in modules.qsort (· < ·) do
    let child ← IO.Process.spawn {cmd := "leanchecker", args := #["-v", name], env}
    let code ← child.wait
    if code != 0 then
      IO.eprintln s!"{name} 重放失败，退出码 {code}"
      return code
  return 0
