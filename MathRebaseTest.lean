module

import MathRebase
import MathRebaseTest.Boundary
import MathRebaseTest.Stability
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-!
# MathRebase 回归测试与公理检查

运行 `lake test`。各主题的测试位于 `MathRebaseTest/`。
-/

-- 审计整个库的传递依赖，包括后来经入口模块导入的证明。
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for modName in env.header.moduleNames, modData in env.header.moduleData do
    unless (`MathRebase).isPrefixOf modName do continue
    for decl in modData.constants do
      let deps ← collectAxioms decl.name
      for dep in deps do
        unless allowed.contains dep do
          throwError "{decl.name} 使用了额外公理 {dep}"
      checked := checked + 1
  if checked == 0 then throwError "没有检查到库中的声明"
  logInfo m!"已检查 {checked} 个库声明的传递公理依赖。"
