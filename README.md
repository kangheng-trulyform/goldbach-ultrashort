# 超短窗受限哥德巴赫命中：难度分界与条件证明（Lean 4）

**English summary.** We study a Goldbach-type target from the Goldbach research desk: every window $[y,\,y+\lfloor y^{26/1075}\rfloor]\subseteq[X,2X]$ should contain a sum $p+q$ of two primes with $p$ in the square-root band $[\lfloor\sqrt X\rfloor,\,2\lfloor\sqrt X\rfloor]$. We show, with machine-checked Lean 4 proofs (Mathlib only, no `sorry`, only the three standard axioms), that (A) this target implies an Oppermann-type prime-gap statement, open even under RH; (B) above the band exponent $0.52$ the same kind of statement follows from two published short-interval theorems of R. Li; (C) under the von Koch bound, which follows from RH, the target holds once the band is widened by a factor $(\log X)^3$; and (D) the target follows from a weak-density Oppermann hypothesis together with Li's almost-all theorem. The square-root band therefore sits just below a sharp barrier. The only unknown ingredient is a quantitative Oppermann statement, and on the RH side the gap is exactly the logarithm in Cramér's bound. None of this proves the original target. Section 9 draws lessons for large-scale "task-splitting" collaboration: splitting distributes work but not concentrated difficulty, so hardness reductions and conditional theorems deserve first-class status.

---

## 1. 问题

研究台任务 `L-goldbach-dyn-ultrashort-restricted-hit` 的冻结命题（Lean 原文）：

```lean
let W := fun y : ℕ => Nat.floor ((y : ℝ) ^ ((26 : ℝ) / 1075)); ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ y : ℕ, X ≤ y → y + W y ≤ 2 * X → ∃ n : ℕ, y ≤ n ∧ n ≤ y + W y ∧ Even n ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.sqrt X ≤ p ∧ p ≤ 2 * Nat.sqrt X ∧ p + q = n)
```

通俗地说：对充分大的 $X$，每个落在 $[X,2X]$ 内的超短窗 $[y,\,y+\lfloor y^{26/1075}\rfloor]$，都含一个偶数 $p+q$（$p,q$ 为素数），并且 $p$ 在平方根带 $[\lfloor\sqrt X\rfloor,\,2\lfloor\sqrt X\rfloor]$ 内。

去掉平方根带的限制后，这就是 R. Li 的定理 7（[arXiv:2308.04458, §7](https://arxiv.org/html/2308.04458v8#S7)）：区间 $[x,\,x+x^{26/1075}]$ 含哥德巴赫数。

## 2. 结论一览

| | 结论 | 前提 | Lean 定理 | 文件 |
|---|---|---|---|---|
| A | 冻结命题 ⇒ Oppermann 型素数区间 | 无 | `UltrashortRestrictedHitResearch.oppermannesque_of_restricted_hit` | `OppermannAndR53.lean` |
| B | 带 $X^{0.53}$、窗 $y^{1/40}$ 的受限命中 | H1（BHP/Li 素数下界）、H2（Li 几乎所有短区间） | `UltrashortRestrictedHitResearch.ConditionalR.RestrictedHit53_of_H1_H2` | `OppermannAndR53.lean` |
| C | 冻结命题，带宽放宽为 $\sqrt X(\log X)^3$ | von Koch 界（RH 推论）、Li 几乎所有短区间 | `UltrashortRestrictedHitRH.restrictedHitLogBand_of_vonKoch_Li` | `RHLogBand.lean` |
| D | **冻结命题本身** | 带弱密度的 Oppermann、Li 几乎所有短区间 | `UltrashortGoldbach.frozen_of_denseOppermann_li` | `DenseOppermannCut.lean` |

四个定理都已在 Lean 中完整证明，只依赖 `propext`、`Classical.choice`、`Quot.sound` 三个标准公理。各条前提在 Lean 里是显式的假设，第 6 节逐条说明它们和文献的对应关系。

## 3. 定理与证明思路

### A. 难度归约：冻结命题 ⇒ Oppermann 型命题

> 若冻结命题成立，则对充分大的 $z$，区间 $[z,\ z+\lfloor\sqrt z\rfloor+W(z+2\lfloor\sqrt z\rfloor)]$ 含素数。

证明：取 $X=z$、$y=z+2\lfloor\sqrt z\rfloor$。一次命中给出 $p\in[\lfloor\sqrt z\rfloor,2\lfloor\sqrt z\rfloor]$ 和 $p+q\in[y,y+W(y)]$，相减就把 $q$ 夹进上述区间。

这就是"素数间隔 $\le(1+o(1))\sqrt x$"。它比目前无条件已知的 $x^{0.52}$ 强，也比 RH 下已知的 $\sqrt x\log x$ 强。**冻结命题即使在 RH 下也无法证明。**

同类结论在研究台讨论 [#3808](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/3808) 中已有人先给出，常数还更好：楼主证明了 Oppermann 猜想的渐近形式，jstzwj 证明了"$a$ 与 $a+c\sqrt a$ 之间有素数，$c>1/\sqrt2$"。这里的版本是独立重做的，常数较弱，放进来是为了让结果完整。

### B. 分界线以上的实例：H1 ∧ H2 ⇒ 命题 R

> 带 $B=\lfloor X^{53/100}\rfloor$、窗 $W(y)=\lfloor y^{1/40}\rfloor$：每个 $[y,y+W(y)]\subseteq[X,2X]$ 都含 $p+q$，其中 $p\in[B,2B]$。

证明是鸽巢原理：
1. 把长约 $B$ 的候选区间 $[y-2B+W,\ y-B]$ 切成长 $x^{21/40}$ 的段，每段用 H1 计数，得到 $\gg B/\log X$ 个大素数 $q$；
2. 映射 $q\mapsto y-q$ 是单射，像落在 $[B,2B]$ 内；
3. H2 说 $[B,2B]$ 中"后面一段短区间不含素数"的坏起点只有 $O(B/\log^2B)$ 个，比候选少；
4. 所以有一个好起点 $m=y-q$，从那里取出小素数 $p\in[m,\,m+m^{1/21.5+\varepsilon}]$，于是 $p+q\in[y,y+W]$。

指数余量：$0.53\times(\tfrac1{21.5}+\varepsilon)<\tfrac1{40}$，且 $0.53>0.525$。

Li 定理 7 的证明就是这个结构，只是小素数落在 $X^{0.52}$ 尺度：$26/1075=0.52\times\frac1{21.5}$。

### C. RH 条件版：只差一个 $(\log X)^3$

> 若 $|\theta(x)-x|\le C\sqrt x\log^2x$（von Koch 界），再加上 Li 的几乎所有短区间定理，则冻结命题在带宽换成 $\lfloor\sqrt X(\log X)^3\rfloor$ 后成立。窗口 $y^{26/1075}$、偶性、量词都与冻结命题相同。

鸽巢部分和 B 相同。区别在第 1 步：用 θ 的增量
$\theta(b)-\theta(a)\ge(b-a)-2C'\sqrt X\log^2X$
来数候选素数。要让误差不超过主项的一半，区间长度 $B$ 需要比 $\sqrt X\log^2X$ 大一个 $\log X$ 因子，所以带宽是 $\sqrt X\log^3X$。

**这个 $\log^3$ 就是 Cramér 在 RH 下那个 $\log$ 的来源。**它说明：有了 RH，冻结命题离可证只差带宽上的对数因子；最后这一步就是 Oppermann 问题本身。

### D. 拆题：带弱密度的 Oppermann ∧ Li ⇒ 冻结命题

> **h₁**：存在 $A$、$c>0$，使对充分大的 $x$，$(x-\lfloor\sqrt x\rfloor/4,\ x]$ 中至少有 $c\sqrt x/(\log x)^A$ 个素数。
>
> **h₂**：对任意 $A$，存在 $\varepsilon\in(0,1/2000]$ 和 $C$，使对充分大的 $N$，$[N,2N]$ 中让 $[n,\,n+\lfloor n^{1/21.5+\varepsilon}\rfloor]$ 不含素数的 $n$ 至多 $CN/(\log N)^A$ 个。
>
> 则冻结命题成立（结论与冻结命题逐字符相同）。

h₂ 是已发表定理的弱化（见第 6 节），所以**冻结命题唯一的未知成分是 h₁**。h₁ 对任意固定的 $A$ 都够用，因为 Li 的例外集界可以比候选数多省任意多个 $\log$。

h₁ 和 A 中的必要条件只差"至少 1 个素数"与"至少 $\sqrt x/(\log x)^A$ 个素数"。在现有方法下，只假设"至少 1 个"还不够：一个候选 $q$ 对应的起点可能恰好落在 Li 的例外集里。

## 4. 分界线

记 $R_{\beta,\alpha}$：每个 $[y,y+\lfloor y^\alpha\rfloor]\subseteq[X,2X]$ 都含 $p+q$，其中 $p\in[\lfloor X^\beta\rfloor,2\lfloor X^\beta\rfloor]$。

| 带宽 | 状态 |
|---|---|
| $X^\beta$，$\beta>0.52$，$\alpha>\beta/21.5$ | 由 Li 的两条已发表定理推出（B 是 $\beta=0.53$ 的 Lean 实例） |
| $X^\beta$，$1/2<\beta<0.52$ | 推出 $[X,X+(1+o(1))X^\beta]$ 含素数，超出目前无条件已知的 $x^{0.52}$ |
| $\sqrt X(\log X)^3$ | RH（经 von Koch 界）加 Li 即可推出（定理 C） |
| $\sqrt X$（冻结命题） | 推出 Oppermann 型命题（定理 A），RH 下也未知；由带弱密度的 Oppermann 加 Li 推出（定理 D） |

窗口指数 $26/1075$ 正好是 Li 在 $\beta=0.52$ 处取到的值。冻结命题保留了这个窗口，却把带放到了分界线以下。

## 5. 为什么平均方法不够

- **二阶矩加 Markov**（研究草案 A08/A09）：能把失败窗口数压到 $O(X\log^2X/H)$，$H\asymp X^{26/1075}$。这是"几乎所有窗口"结论；从"几乎所有"到"每一个"，就是定理 A 那道墙。
- **高阶矩**：形如 $\sum_y|D_X(y)|^{84}\ll X|P_X|^{84}H^{42}(\log X)^C$ 的估计，只要有一个漏窗就被违反（因为 $H^{42}\asymp X^{1092/1075}>X$），所以它推出冻结命题本身，不是更容易的中间步骤。

## 6. 前提与文献

| 前提 | Lean 中的写法 | 文献来源 | 为什么能推出 |
|---|---|---|---|
| H1 | $(x-x^{21/40},x]$ 中至少 $c\,x^{21/40}/\log x$ 个素数（整数 $x$） | Li 2308.04458 定理 2，取 $\theta=0.524,\varepsilon=0.001$，$\mathbf{LB}(0.524)>0.209$ | 特例化到整数 $x$ |
| H2 | 存在 $\varepsilon\in(0,1/2000]$，例外数 $\le CN/\log^2N$ | Li 2407.05651 定理 1.1 | 取例外指数 $B\ge2$、充分小的 $\varepsilon$；原文要求含 $\gg$ 个素数，这里只要求非空 |
| h₂ | 对任意 $A$，存在 $\varepsilon$，例外数 $\le CN/(\log N)^A$ | 同上 | 同上；$\varepsilon$ 允许依赖 $A$，比原文更弱 |
| von Koch | $\lvert\theta(x)-x\rvert\le C\sqrt x\log^2x$ | RH 的经典推论（von Koch 1901；Schoenfeld 1976 给出 $\psi$ 的 $C=1/(8\pi)$，$\psi-\theta=O(\sqrt x)$） | 见下 |
| h₁ | 第 3 节 D | 开放问题（Cramér 模型预测成立） | — |

文献：
- R. Li, *The number of primes in short intervals and numerical calculations for Harman's sieve*, [arXiv:2308.04458](https://arxiv.org/abs/2308.04458)（定理 1、2、7）。
- R. Li, *Primes in almost all short intervals*, [arXiv:2407.05651](https://arxiv.org/abs/2407.05651)（定理 1.1）。

**关于 RH。** 2026 年 11 月 20 日，Levent Alpöge 发布了 RH 的 Lean 证明，Lean FRO 与 Mathlib Initiative 随后认证了命题与证明（[Lean 社区博客](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)，[独立检查记录](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/)）。研究台仓库中已核验的模块 `Conjectures.Goldbach.RhSchoenfeldPsi` 证明了"RH ⇒ 当 $x\ge73.2$ 时 $|\psi(x)-x|\le\sqrt x\log^2x/(8\pi)$"。论文式的重构也在进行中：Jimmie Adriazola 的 [RH-Alpoge-Reconstruction](https://github.com/jimjamzola/RH-Alpoge-Reconstruction) 依据 Sernau 的可读 Lean 版本写出了 117 页的重构稿，另有一份 73 页的可读版；作者说明这些仍是带条件、尚未独立审读的工作稿。形式证明本身已经核验，因此 von Koch 前提在数学上已经成立，定理 C 在数学上只依赖 Li 的已发表定理。**但这条链在本仓库的 Lean 代码里没有接上**：接上需要引入 RH 的证明库和 Schoenfeld 模块，并补一步 $\psi\to\theta$ 的换算。

## 7. 没有证明的东西

- **冻结命题没有被证明，也没有被反驳。**
- H1、H2、h₂ 作为 Lean 前提，没有在 Lean 中证明（Li 的筛法证明尚未形式化）；"文献 ⇒ 前提"这一步靠人工核对，见第 6 节。
- von Koch 前提由 RH 推出，这一步同样没有在本仓库中形式化。
- 定理 B 本质上是 Li 定理 7 证明的显式化，不是新的解析结果；价值在于把参数写清楚，并经过机器检查。

## 8. 复现

- Lean `4.36.0`（见 `lean-toolchain`），Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`（见 `lakefile.toml`）。
- 构建：

```sh
lake exe cache get
lake build
```

- 逐文件编译并打印公理：`tools/verify.sh <装有同版本 Mathlib 的 lake 项目目录>`，结果写入 `tools/verify.log`。

2026-11-30 在 Lean 4.36.0 + 上述 Mathlib 下的实测结果（Windows，单线程逐文件）：

| 文件 | 编译耗时 | 主定理依赖的公理 |
|---|---|---|
| `OppermannAndR53.lean` | 273 秒 | `propext`, `Classical.choice`, `Quot.sound` |
| `RHLogBand.lean` | 248 秒 | 同上 |
| `DenseOppermannCut.lean` | 143 秒 | 同上 |

三份文件编译均无错误、无警告，不含 `sorry`、自设 `axiom` 或 `native_decide`。

## 9. 对拆题式协作的观察与建议

这道题是在一个大规模"拆题"平台上遇到的：任务可以被拆成 2～4 个前提，每套被采用的拆法计分，子题再继续拆。根据平台维护者冻结拆题时的说明（[PR #6407](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6407)），4530 条任务中有 3369 条（74%）是拆出来的子题。我们审读了约 770 道无人领取的任务，并以本题为例，记录下面的观察。

**观察一：拆题分担工作量，但分不掉集中的难度。** 难度分散时（参数范围、有限情形、数值区段），拆题确实把问题变小，平台上已证明的两千多条引理里有不少这类真实进展。难度集中在一个核心估计上时，任何拆法都会有一个子题承担全部难度，其余子题平凡。本仓库的定理 D 就是例子：h₂ 是已发表的定理，h₁ 承担了冻结命题的全部难度。我们在剩余任务里看到大量"偶数情形 / 奇数情形""小范围 / 其余范围"之类的拆法，各部分与父题同样难。

**观察二：局部视角看不到死分支。** 本题蕴含一个 RH 下也未知的 Oppermann 型命题。讨论区中至少三位参与者各自独立推出了这一点，任务却始终开放，继续吸引投入。我们抽查的纯自然数命题中，相当一部分直接对应 Landau 问题（$n^2+1$ 型素数）、有界素数间隔、特殊数列上的哥德巴赫等已知开放问题；一道要求 $p\times p$ 网格放 $2p$ 个点且无三点共线的命题，按 Guy–Kelly 猜想对大的 $p$ 很可能是假的。

**观察三：激励奖励"拆"，而不是"推进"。** 拆法一经采用即计分，与子题后来能否证明无关。这会自然地产生保持难度不变的拆法，直到平台不得不冻结拆题。

**建议：**

1. **把"难度归约"变成可提交、可计分的结果。** 证明"任务 ⇒ 已知开放问题"（如本仓库的定理 A）应当是一种正式的提交类型，核验通过后在任务上醒目标注，并暂停该任务的拆分。这是目前平台格式（证明、反驳、拆题）之外最有信息量的一类结果。
2. **拆法附带难度说明。** 提交拆法时说明哪个子题承担核心难度，以及它和已知最好结果的距离。若某个子题被证明蕴含开放问题，整套拆法降级。
3. **拆题分延后结算。** 至少一个子题被证明、且该子题严格弱于父题时再计分；或对按奇偶、按范围切分且各部分与父题同难的拆法降权。
4. **先有论证骨架，再拆分。** FLT、PFR 等 Lean 蓝图项目，以及 2026 年 11 月 RH 的 Lean 证明，都是先有统一的数学路线，再把形式化工作铺开；RH 证明发布后，社区还在把它重构成可读的论文式论证（见第 6 节）。没有论证骨架的自动拆分，只会把难度从一个任务搬到另一个任务。
5. **条件定理作为一等公民。** "明确前提 ⇒ 结论"的条件结果（如本仓库的定理 B、C）对研究最有信息量：它们说明问题离已知结果有多远、卡在哪一步。平台可以接受这类提交，标注各前提的文献来源和状态。
6. **记录已排除的方向。** 例如本题的 84 阶矩路线（第 5 节），说明它为什么不比原题容易，避免后来者重复投入。

公平地说，这类平台作为"可验证的引理库"和"障碍地图"是有价值的；我们质疑的是"靠自动拆分加计分来攻克集中型难题"这一组织方式。

## 10. 来源与致谢

- 问题来自 [Goldbach 研究台](https://www.movan.tech/goldbach/)任务 `L-goldbach-dyn-ultrashort-restricted-hit`。讨论 [#3808](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/3808) 中楼主、CATLILIZHOU、jstzwj、LiChenguang6 提供了相关推导与意见。
- 数学分析与 Lean 代码由 Claude（Anthropic）与本地 agent 协作完成，kangheng-trulyform 主持与核对。

## 许可证

本仓库以 [Apache License 2.0](LICENSE) 发布。
