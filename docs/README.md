# 研究文档与成果索引

[研究愿景](../README.md) · [项目工程设计](architecture.md) · [课题登记表](topics.md) · [第一阶段执行任务书](plans/phase-01.md)

**从哪里开始**　确定研究方向时读工程设计，新增课题时先查登记表，继续主线时从第一阶段任务 2.2（A2.1）开始。D 路线目前封存。

## 首批成果的证明入口

完整目录由[课题登记表](topics.md)维护。这里列出第一阶段已经复核的五项工作。

| 课题号 | 文字记录与适用边界 | Lean 源码 |
| --- | --- | --- |
| A1.1 | [群码切分秩与互信息](results/A1/A1.1-20261215-群码切分秩与互信息.md) | [GroupCodes](../MathRebase/GroupCodes/) |
| A1.2 | [双误差下的切分秩](results/A1/A1.2-20261215-双误差下的切分秩.md) | [Stability](../MathRebase/Stability/) |
| A1.3.1 | [三位偶校验码的展开秩](results/A1/A1.3.1-20261215-三位偶校验码的展开秩.md) | [Parity.lean](../MathRebase/Examples/Parity.lean) |
| B1.2 | [Smith 因子重建](results/B1/B1.2-20261215-Smith因子重建.md) | [Smith](../MathRebase/Smith/) |
| B2.1 | [七点码的全部切分](results/B2/B2.1-20261215-七点码的全部切分.md) | [SevenPointCuts.lean](../MathRebase/Examples/SevenPointCuts.lean) |

## 新增课题与成果

1. 在[登记表](topics.md)查找相同问题和已有别名。确需拆分时，在父项下登记新的正整数序号。阶段排期单独维护在 `docs/plans/phase-NN.md`。
2. 证明按数学主题放在 `MathRebase/`，经[全库入口](../MathRebase.lean)导出。测试放在 `MathRebaseTest/` 并从[测试入口](../MathRebaseTest.lean)导入。不同路线共用同一份证明。
3. 需要文字成果时使用[记录模板](templates/result.md)，按[编号与命名规则](architecture.md)归档到 `docs/results/<一级课题号>/<课题号>-<YYYYMMDD>-<简短标题>.md`。在登记表关联成果，更新相关任务的验收状态。
4. 发布前复查平行课题。确认重复或数学等价后，按[归并规则](reports/README.md)填写[报告](templates/equivalence.md)，统一使用最早发布该结论的编号。只交付 Lean 代码的成果同样适用。

例如，要给 A1.3 增加一个独立的子问题，可以先在仓库根目录查询下一个可用编号。

```sh
lean --run scripts/CheckArchive.lean --next A1.3
```

命令只给出建议，写入登记表才算正式分配。查询一级课题号时直接传路线字母，例如 `--next B`。每个数据行依次填写编号、名称、状态、成果或下一步四列。文字成果在对应课题行使用相对于 `docs/topics.md` 的链接，文件首行写成 `# 课题号 简短标题`。

引用前可运行 `lean --run scripts/CheckArchive.lean --resolve A1.3.1` 查询应使用的编号。当前没有归并记录的课题返回自身。若发布先后待核，命令会提示主编号待定。

## 复核

在仓库根目录使用 [lean-toolchain](../lean-toolchain) 指定的 Lean 版本和 [lake-manifest.json](../lake-manifest.json) 锁定的依赖。首次构建可先用 `lake exe cache get` 获取 Mathlib 缓存。

```sh
lean --run scripts/CheckArchive.lean
lake build
lake test
lake script run replay
```

- [归档检查](../scripts/CheckArchive.lean)核对课题号、父项、封存路线、日期、归档目录和成果链接，并按报告中的发布时间检查主编号和别名。数学关系与发布时间凭据仍需复核。只整理文档时可单独运行。
- `lake build` 编译全库。也可以先运行 `lake build MathRebase.Stability.Tensor` 这样的单模块构建。
- `lake test` 运行[边界样例](../MathRebaseTest/Boundary.lean)和[误差样例](../MathRebaseTest/Stability.lean)。[测试入口](../MathRebaseTest.lean)检查库声明的传递公理依赖，目前允许 `propext`、`Classical.choice` 和 `Quot.sound`。
- `lake script run replay` 在构建后逐模块调用 `leanchecker`，由 Lean 内核重放证明。

用 `import MathRebase` 可导入整个库。下例只导入 A1.2 主结果及其依赖，先看命题的完整类型，再检查逻辑公理。

```lean
import MathRebase.Stability.Tensor

#check MathRebase.Code.all_cuts_bound
#print axioms MathRebase.Code.all_cuts_eventually
```
