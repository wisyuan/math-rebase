# A 路线图 · 算术张量几何

[统一课题登记表](../topics.md) · [成果与复核](../README.md) · [B 线](B.md) · [C 线](C.md)

**核心问题**　精确群码的几何谱可以从切分信息计算。允许算术扰动和数值误差后，一般近似张量还要付出同样的渐近代价吗？

**现在从 A2.1 开始。** 先在 Lean 中固定谱泛函的定义和单位。两点共享一比特的代价应为 1，三位偶校验码在单位等边三角形上的精确代价应为 $3/2$。这两项校验决定后面的下界究竟在比较什么。

```mermaid
flowchart TD
    unit["A2.1 定义与归一化"] --> parity["A1.3.2 固定模 2 的整体下界"]
    rank["A1.3.1 已证展开秩"] --> parity
    basis["A1.3.3 换基精度"] -.->|检验一种方法| parity
    parity -->|下界成立| general["A2.2 交换群码的双误差下界"]
    loss["A1.2 已证切分秩界"] --> general
    parity -->|严格反例| revise["否证原命题并检查假设"]
```

## 已经可以使用的证明

| 课题 | 已验证的结论 | 可以据此做什么 |
| --- | --- | --- |
| [A1.1 群码切分](../results/A1/A1.1-20261215-群码切分秩与互信息.md) | 均匀群码的切分互信息等于展开矩阵复秩的二进制对数 | 从陪集计数或纤维熵交叉复核，覆盖空切分、全切分、冗余输入和零份副本 |
| [A1.2 双误差](../results/A1/A1.2-20261215-双误差下的切分秩.md) | 同一近似张量的全部切分共用一个相对秩损失上界和一个渐近阈值 | 在 A2.2 中控制所有切分，允许跨副本相关的误差 |
| [A1.3.1 三位码](../results/A1/A1.3.1-20261215-三位偶校验码的展开秩.md) | $n$ 份三位偶校验码的任意模 2 整数提升，三个展开的复秩均为 $2^n$ | 在 A1.3 中检验保持各切分秩能否保证整体谱下界 |

这三项都属于 A1 的切分与近似研究。A2 要处理平面布局及整体谱。一般整数提升可能已失去群码结构，精确群码的高斯切分公式不能直接套用。

## A2.1 · 确定几何谱的单位

1. 依照预印本的定义，形式化布局、局部限制、直和、张量积和跨布局相容性。分清谱点及其对数分别怎样作用于直和与张量积。记 $\mathcal P_x$ 为全平面相容谱泛函在布局 $x$ 上的逐点上确界。
2. 先交付可单独编译的定义和单位距离两点算例。再用三位偶校验码 $C=\{000,011,101,110\}$ 核对三个非平凡切分各为一比特，以及精确值 $3/2$。
3. **验收**　两个算例采用同一套归一化。每个计算都可追溯到具体声明。若精确公式尚依赖外部定理，把它写成显式前提，标明哪些计算已在 Lean 内完成。

## A1.3.2 · 固定模 2 的整体下界

固定上面的码和单位等边三角形布局。将各顶点的 $n$ 份因子合并。给定任意逐项保持奇偶性的整数张量序列 $Z_n$，检验

$$
Z_n \equiv T_C^{\otimes n}\pmod 2
\quad\Longrightarrow\quad
\liminf_{n\to\infty}\frac{\mathcal P_x(Z_n)}{n}\geq\frac32 .
$$

先用预印本第 3 页中切分秩相同但谱值有差异的张量，检验从 A1.3.1 出发的论证是否遗漏了条件。这个检查可以在 A2.1 进行期间开展。正式陈述整体代价时使用 A2.1 的定义。

| 得到的证据 | 接着做什么 |
| --- | --- |
| 覆盖任意提升序列的下极限证明 | 进入 A2.2，逐项放宽误差条件 |
| 逐项同余且下极限严格低于 $3/2$ 的序列 | 同时否证 A2.2 的原命题。保留反例，并为修改假设后的问题另行登记 |
| 只有有限副本上的偏差，或只得到高精度结论 | 保留检验范围，A1.3.2 继续开放。转查 A1.3.3 的精度损失 |

**A1.3.3 可独立检查换基。** 取 $F=\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$，逐份施加 $F^{\otimes 3}/4$。核对分母位数上界 $b_n+2n$ 和剩余同余精度下界 $q_n-2n$。先检验 $q_n/n\to\infty$ 的特例，说明换基如何影响范数误差。固定模 2 仍需单独论证。

## A2.2 · 一般有限交换群码的双误差稳定性

对任意固定平面布局 $x$ 和有限交换群码 $C$，令 $T_C$ 为码的指示张量。允许误差跨副本相关。对每个 $n$ 和每个条目 $i$，要求

$$
\begin{aligned}
T_C^{\otimes n} &= Z_n+G_n+L_n, \\
(Z_n)_i &\in 2^{-b_n}\mathbb Z, \qquad (G_n)_i\in 2^{q_n}\mathbb Z,\\
b_n/q_n &\longrightarrow 0, \qquad
\varepsilon_n=\frac{\lVert L_n\rVert_F}{\lVert T_C^{\otimes n}\rVert_F}\longrightarrow 0.
\end{aligned}
$$

$b_n\ge 0$、$q_n\ge 1$ 为整数，$G_n$ 的范数不受限制。记 $H_{\mathrm{geom}}(T_C,x)$ 为精确码张量的几何谱值。要证明或推翻

$$
\liminf_{n\to\infty}\frac{\mathcal P_x(Z_n)}n
\;\ge\; H_{\mathrm{geom}}(T_C,x).
$$

取 $b_n=0$、$q_n=1$、$L_n=0$ 就包含了 A1.3.2 的检验情形。推广时先在二元线性码上逐次加入范数误差和二进制分母，再扩展到有限域、素数幂剩余环和一般有限交换群。每一步分别记录新增假设、使用 A1.2 的位置和整体谱论证。已证特殊情形可独立交付。

## 何时转向其他问题

**A2.3 非交换群码**　在论证首次用到交换性时，用 $S_3$、八阶二面体群和四元数群区分陪集计数与谱论步骤。单切分公式已有 A1.1。进一步的验收目标是在一族非交换群码上证明高斯切分公式，或严格证明谱值偏离切分积分。

**与其他路线的联系**　B2.1 已用 A1.1 辨认群码。C2.1 可以直接复用 A1.2 的整数子式估计。两者都不依赖 A1.3.2 的成败，A 线也可以独立复核上述谱命题。

**文献与复核**　对照 [《Arithmetic tensor geometry》2026 年 12 月 11 日版](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026)的[定理 1.1、推论 1.2](https://raw.githubusercontent.com/openai/math/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=3)、[定理 2.1](https://raw.githubusercontent.com/openai/math/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=6)和[附录 A](https://raw.githubusercontent.com/openai/math/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=92)。用[公开形式化范围说明](https://github.com/openai/math/blob/main/lean/docs/382.md)核对外部依赖。
