# 公开先例与证明范围 / Prior work and scope

> **核查截止日期 / Audit cutoff**：`2026-12-26`（UTC）  
> **适用范围**：本文件分别核查本仓库四大数学/形式化主线的**数学结论优先权**与**Lean 4 形式化优先权**，所有对比均基于 2026-12-26 当日直接拉取并归档的一手公开记录（OEIS API、Palomar Registry API、GitHub 仓库/PR、Zenodo DOI 与 arXiv 预印本）。

---

## 1. 混合范德瓦尔登数下界 $W(3, 46) \ge 1684$ 至 $W(3, 50) \ge 1844$（OEIS `A007783` / Ben Green #14）

**原题与出处**：二色非对角（混合）范德瓦尔登数 $W(3, k) \coloneqq w(2; 3, k)$ 定义为使 $\{1,\dots,N\}$ 的任意红蓝二染色必含红色 3-AP 或蓝色 $k$-AP 的最小正整数 $N$，最早见于 van der Waerden (1927) 的一般存在性定理，具体 $W(3,k)$ 数值序列收录于 OEIS [A007783](https://oeis.org/A007783)（注：重复条目 [A171081](https://oeis.org/A171081) 已于 `2026-12-21 15:31:57 -05:00` 正式标记为 `Duplicate of A007783`），并列为 Ben Green *100 Open Problems* Problem #14 与 `google-deepmind/formal-conjectures` [`FormalConjectures/GreensOpenProblems/14.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/14.lean)。  
**我方证明入口**：[`Results.lean`](Results.lean)（`MixedVdWResults.world_records_W_3_46_to_50`）、[`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean)（`Green14.W_3_46_gt_1683`–`Green14.W_3_50_gt_1843`）与零 Mathlib 独立内核文件 [`VdWLowerBounds/StandaloneKernelCerts.lean`](VdWLowerBounds/StandaloneKernelCerts.lean)。

| 公开时间及时区 | 来源与版本 | 已证明/公开范围 | 与本项的关系 |
| --- | --- | --- | --- |
| `2011-02-28` / `2014` | Ahmed, Kullmann, Snevily, [arXiv:1102.5433](https://arxiv.org/abs/1102.5433) / *Discrete Appl. Math.* 174 (2014) | 精确值至 $W(3,19)=349$；显式好划分下界至 $k=39$（$W(3,39) > 1418$）；猜想 $20 \le k \le 30$ 精确值 | 历史基准；无 $k \ge 40$ 有限显式下界 |
| `2015` | Kouril, *Parallel Computing* (2015) | FPGA-SAT 确定精确值 $W(3,20) = 389$ | 更小参数精确值；不覆盖 $k \ge 46$ |
| `2023-05` / `2024-04` | Chowdhury, Codel, Heule, [NFM 2023](https://www.cs.cmu.edu/~mheule/publications/NFM23.pdf) & [TaSSAT/PaSSAT (TACAS 2024)](https://doi.org/10.1007/978-3-031-57246-3_3) / `solimul/TACAS-24-solve_details` | 反驳 $W(3,29)=868$（$>868$）与 $W(3,30)=903$（$>903$）；刷新 $k=31..39$ 下界（$W(3,38) > 1379$, $W(3,39) > 1418$） | 局部搜索前驱；无 $k \ge 40$ 下界，无 Lean 形式化 |
| `2026-08-21` | Juan Lopez Marcano, [Zenodo 21943191](https://zenodo.org/records/21943191) & OEIS `A007783` 评论 | 下界 $W(3,31) \ge 954$, $W(3,33) \ge 1072$ | 仅覆盖 $k=31,33$（已被 Roland 超越）；无 $k \ge 46$ |
| `2026-10` | Eitan Nahmias, [Zenodo 23776306](https://doi.org/10.5281/zenodo.23776306) & `formal-conjectures` PR #7702 | 两级 Cube-and-Conquer + `cake_lpr` 确定 $W(3,21) = 416$ | 精确值前沿（$k=21$）；与 $k=46..50$ 下界无关 |
| `2026-12-06 13:56 UTC` | Kevin Buehler, [`PALOMAR-2026-12-06-000048`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000048&version=1) (`Kbuehler17/vdw-3-33-lean`) | Lean 4 `decide +kernel` 证明 $W(3,33) > 1083$（匹配 `Green14.W`） | 仅覆盖 $k=33$；我方适配其与 Dabish (`@Deldor14`) 的 Hales–Jewett 桥接框架 |
| `2026-12-14` – `2026-12-18` | Rodrigue Roland, [Zenodo 25171800](https://doi.org/10.5281/zenodo.25171800) / OEIS `A007783` (`Dec 14 2026`) / [`PALOMAR-2026-12-18-000041`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000041&version=1) (`rodrigueroland/palomar-vdw-w3-31-to-37`) | Lean 4 `decide +kernel` 连续刷新 7 项下界：$W(3,31) \ge 955$ 至 $W(3,37) \ge 1342$ | 仅覆盖 $31 \le k \le 37$；我方沿用其多定理 `Green14.W` + `StandaloneKernelCerts` 组织范式 |
| `2026-12-15 01:30 UTC` | MelQiao, [`PALOMAR-2026-12-15-000006`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000006&version=1) (`MelQiao/lean-proofs` `Green14/`) | Lean 4.36.0 证明 $\neg (W(3,29) = 868)$ | 仅覆盖 $k=29$ 反驳；共享相同 `v4.36.0` Mathlib 锁定版本 |
| `2026-12-21` | Rodrigue Roland, [Zenodo 25447538](https://doi.org/10.5281/zenodo.25447538) (`rodrigueroland/vdw-w2-3-40-to-42-lean4` v2.0.0) | 独立 Lean 4.36.0 证书：$W(3,40) \ge 1457$, $W(3,41) \ge 1497$, $W(3,42) \ge 1534$, $W(3,43) \ge 1567$, $W(3,44) \ge 1614$, $W(3,45) \ge 1650$（尚未注册 Palomar 或录入 OEIS `A007783`） | 截至 2026-12-26 之前公开的最远有限下界前沿（止于 $k=45$）；**未覆盖 $k \ge 46$** |
| `2026-12-26 05:25 UTC` *(公开发布于 `Helton091/mixed-vdw-w3k-lean4`)* | **本仓库 (`OurGoldbachProofs`)** · [`Results.lean`](Results.lean) · [`paper/main.pdf`](paper/main.pdf) | Lean 4.36.0 `decide +kernel` + Mathlib `Green14.W` 与零 Mathlib 独立双认证：$W(3,46) \ge 1684$, $W(3,47) \ge 1726$, $W(3,48) \ge 1762$, $W(3,49) \ge 1802$, $W(3,50) \ge 1844$ | **新增五个连续区间 $46 \le k \le 50$ 的首次显式下界与完整 Lean 4.36.0 内核形式化** |

- **关于易混淆文献与渐近结果的排除核查**：
  - Seonbin Kim (`arXiv:2610.32000`) 与 Fox–Hunter (`arXiv:2606.02541`) 中的 $W(3,k)$ 指**三色对角** $w(3;k,k,k)$，与本文二色混合 $w(2;3,k)$ 不同；
  - Haitao Cao (`arXiv:2609.31798`, Sept 2026, $W(3,k) \ge k^{\Omega(\log k)}$)、Green (2022)、Hunter (2022) 及 Kitamura (`KitaKen1/green14-explicit-coloring`, $W(3,r) \ge 2r^2$ 于 $r \approx 5.2 \times 10^{26}$) 均为渐近或超大参数显式下界，不蕴含 $k \in \{46..50\}$ 的具体有限界 $1684..1844$；
  - `openai/math` Family 160 (`QuantitativeVanDerWaerden.lean`) 仅涉及渐近对角超指数下界，不涉及有限非对角 $W(3,k)$；
  - `CGandGameEngineLearner/goldbach-proofs`（`Conjectures/BenGreen/`，核查至 `b5f9ba76`, 2026-12-25）无任何已合入的 `MixedThree` / `Waerden` 证明。

**检索记录**：截至 `2026-12-26`，已交叉检索 OEIS API（`A007783` 与 `A171081` 内部记录及评论）、Palomar Registry API（`data.palomar-registry.org/recent.json` 及 `rodrigueroland` / `Kbuehler17` / `MelQiao` 全部条目）、GitHub（`google-deepmind/formal-conjectures` `14.lean` 及公开 PR、`rodrigueroland/*` 全部 15 个仓库、`solimul/TACAS-24-solve_details`、`daniel-munro/leaps-in-bounds`、`CGandGameEngineLearner/goldbach-proofs`、`openai/math`）、Zenodo（`21943191`, `23776306`, `25171800`, `25447538`）及 arXiv `math.CO`/`math.NT`。检索局限：无法访问未公开的私人仓库、审稿中未挂网稿件或尚在 OEIS / Palomar 审阅队列中未发布的条目；此外，OEIS 与 Palomar 尚未公开我方条目，最终时间优先权以正式公开发布时点为准。

**结论**：
- **数学优先权**：截至 `2026-12-26`，在所查公开来源中未发现更早的 $W(3,46)$、$W(3,47)$、$W(3,48)$、$W(3,49)$、$W(3,50)$ 有限显式下界，更一般渐近定理或已有结果组合亦不能推出这五个具体数值界。
- **Lean 4 形式化优先权**：截至 `2026-12-26`，在所查公开来源中未发现更早的 `W(3, 46..50)` Lean 4 形式化证明（同时包含 `Green14.W` Mathlib 桥接版与零 Mathlib 独立内核版）。

---

## 2. 有限 $W(3,k)$ 凸松弛层次障碍（`T2`、`T2-EXT`）与 $\mathrm{SA}_3$ / $\tau_3(L,k)$ 突破

**原题与出处**：研究有限混合范德瓦尔登多面体（$0$–$1$ 变量 $x_i \in \{0,1\}$ 对应红点集 $R \subseteq [N]$，受 3-AP 排除约束与 $k$-AP 击中约束）在 Sherali–Adams（$\mathrm{SA}_2$, $\mathrm{SA}_3$）、Level-1 Lasserre PSD 与 $r_3(L)$ 填充割下的精确松弛强度。  
**我方证明入口**：[`VdWTheory/BernoulliBarrier.lean`](VdWTheory/BernoulliBarrier.lean)（`T2`, 14 条定理）、[`VdWTheory/SA2PSDBarrier.lean`](VdWTheory/SA2PSDBarrier.lean)（`T2-EXT`, 18 条定理）、手稿 [§2](paper/main.pdf)（含 Tier II 的 $\mathrm{SA}_3$ Farkas 证明 $W(3,3)=9$ 与归纳 $\tau_3(L,k)$ 全局界）。

| 公开时间及时区 | 来源与版本 | 已证明范围 | 与本项的关系 |
| --- | --- | --- | --- |
| `2014`–`2026-10` | AKS14、Kouril (2015)、Nahmias (2026)、Kbuehler17 (`PALOMAR-2026-12-03-000044`, `12-06-000047`, `12-08-000037`) | 全部有限 $W(3,k)$ 上界均依赖 SAT / 回溯树搜索 | 未使用或分析 LP / SDP / Sherali–Adams / Lasserre 凸松弛层次 |
| `2026-11` | Roldán-Pensado, Raggi, Garibay, [arXiv:2611.41715v2](https://arxiv.org/abs/2611.41715) | 对 Sidon–Ramsey 数 $\mathrm{SR}(k)$（$k=9..12$）使用整数点权 LP 计数上界 | 方法思想邻近（点权 LP 计数），但针对 Sidon–Ramsey 而非混合 $W(3,k)$，且未证明 $\mathrm{SA}_2 + \text{Lasserre-1 PSD}$ 障碍或形式化 |
| `2026-12-26 05:25 UTC` *(公开发布于 `Helton091/mixed-vdw-w3k-lean4`)* | **本仓库 (`OurGoldbachProofs`)** · `BernoulliBarrier.lean` & `SA2PSDBarrier.lean` | 精确闭式障碍定理 `T2`（Bernoulli$(1/k)$ $M_1 \succ 0$ 及精确对角负 $\mathrm{SA}_2$ 违背 $-(k-1)/k^2$）与 `T2-EXT`（完整 $\mathrm{SA}_2$ 与 $\mathrm{SA}_2 + \text{Lasserre-1 PSD} + r_3$ 填充割上界 $\frac{N-1}{k-1}$）及精确 $\tau_3(L,k)$ 突破 | **首次给出有限 $W(3,k)$ 的解析 $\mathrm{SA}_2 + \text{Lasserre-1 PSD}$ 闭式障碍及其 Lean 4.36.0 完整形式化** |

**检索记录**：截至 `2026-12-26`，交叉检索 arXiv（`math.CO`, `cs.LO`, `math.OC`）、GitHub、Palomar Registry 及 `prove2.me` Formalpedia（关键词 `van der Waerden`, `Sherali-Adams`, `Lasserre`, `Farkas`, `SDP`）。局限：未检索未公开预印本或非英语内部技术报告。

**结论**：
- **数学优先权**：截至 `2026-12-26`，在所查公开来源中未发现针对混合范德瓦尔登数 $W(3,k)$ 的更早同范围 $\mathrm{SA}_2 + \text{Lasserre-1 PSD} + r_3(L)$ 闭式障碍定理（含充要填充条件 $(L-1)(N-k) \le (r-1)(k-1)(N-1)$）与 $\tau_3(L,k)$ 突破框架。
- **Lean 4 形式化优先权**：截至 `2026-12-26`，在所查公开来源中未发现更早的同范围 Lean 4 形式化证明（`BernoulliBarrier` + `SA2PSDBarrier` 共 32 条定理零 `sorry` 入核）。

---

## 3. 紧致 Dirichlet–Hitting 傅里叶谱隙定理（`T3`）

**原题与出处**：设有限集 $R \subset \mathbb{N}$ 击中 $[1,N]$（或 $[0,N-1]$）内全部 $k$-AP（$k \ge 1$），对任意 $q \ge 2$ 及 $q \nmid a$，定量约束指数和 $|\hat{\mathbf{1}}_R(a/q)| = \bigl|\sum_{x \in R} e^{-2\pi i a x/q}\bigr|$ 与平凡界 $|R|$ 之间的谱隙。  
**我方证明入口**：[`VdWTheory/DirichletHittingGap.lean`](VdWTheory/DirichletHittingGap.lean)（11 条定理，含 $[1,N]$ 与 $[0,N-1]$ 双版本、着色推论及 $N=12, k=3, q=2, a=1$ 精确等号紧性见证）、手稿 [§3](paper/main.pdf)。

| 公开时间及时区 | 来源与版本 | 已证明范围 | 与本项的关系 |
| --- | --- | --- | --- |
| 经典 / 民间知识 | 剩余类鸽巢计数 + 单位根正交消去 | 分别均为初等工具，用于渐近 Roth / 等差数列分析 | 未见将“$k$-AP 击中下界 $\lfloor N/(qk)\rfloor$”与非主频率单位根消去合成该精确有限定量不等式及紧性定理的专门归档 |
| `2026-12-26 05:25 UTC` *(公开发布于 `Helton091/mixed-vdw-w3k-lean4`)* | **本仓库 (`OurGoldbachProofs`)** · `DirichletHittingGap.lean` | 对全部 $k \ge 1, q \ge 2, q \nmid a$ 证明 $|\hat{\mathbf{1}}_R(a/q)| \le |R| - q\lfloor N/(qk)\rfloor$ 并给出精确取等见证 $4 = 8 - 2\cdot 2$；在 Tier II 中借 $\tau_3(L,k)$ 进一步强化为 `T3+` | **精确有限谱隙陈述、紧性证明及 Lean 4.36.0 完整形式化** |

**检索记录**：截至 `2026-12-26`，检索 arXiv、Mathlib4、`prove2.me` 及 Palomar Registry。局限：由于该不等式证明简短初等，不能排除相近推论以辅助引理形式隐含出现在更早文献的证明段落中。

**结论**：
- **数学优先权**：该定理使用初等剩余类分割与几何级数正交性（属标准组合傅里叶方法），本仓库将其作为有限 $W(3,k)$ 谱上界与 `T3+` 强化框架的独立精确基石并证明其紧性；未主张对初等单位根消去本身的优先权，截至 `2026-12-26` 在所查公开来源中未发现针对 $k$-AP 击中集的同形式精确界与紧性归档。
- **Lean 4 形式化优先权**：截至 `2026-12-26`，在所查公开来源中未发现更早的同陈述 Lean 4 形式化实现。

---

## 4. 普适扭曲纤维积无 3-AP 定理（`T4-2a`）与 `20/111` 完备封闭

**原题与出处**：研究如何从循环无 3-AP 模基 $A_0 \subseteq \mathbb{Z}/m\mathbb{Z}$（$3 \nmid m$，特别是 $m=37$ 的唯一 10 元极大轨道）系统构造 $\mathbb{Z}/(3m)\mathbb{Z}$ 中的循环无 3-AP 提升族，并判定在 $(N,k) \in \{(770,27),(827,28)\}$ 上是否能产生有效 $(3,k)$-染色。  
**我方证明入口**：[`VdWTheory/TwistedFiberProduct.lean`](VdWTheory/TwistedFiberProduct.lean)（`T4-2a`, 10 条定理，Tier I）；$17{,}478{,}504$ 实例完备封闭与 $78/146$ 超 $\bmod\,37$ 排除及素蕴含否定定理见手稿 [§4–§5](paper/main.pdf)（Tier II）。

| 公开时间及时区 | 来源与版本 | 已证明范围 | 与本项的关系 |
| --- | --- | --- | --- |
| 经典（Erdős–Turán / Behrend / 直积提升） | $A_0 \times \{0,1\} \subseteq \mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ | 常数纤维映射 $f \equiv 2$（直积构造）的循环无 3-AP 性广为人知 | 本项 `T4-2a` 推广至**任意逐点扭曲映射** $f \colon \mathbb{Z}/m\mathbb{Z} \to \mathbb{Z}/3\mathbb{Z}$（$3^{|A_0|}$ 个扭曲纤维积）并形式化 |
| `2014`–`2026-12` | AKS14、`PALOMAR-2026-12-15-000006` (MelQiao)、Roland (Dec 2026) | 多个记录见证落于 $\bmod\,37$ 轨道（如 MelQiao `W(3,29)` 位于 `20/111` + 1 离群点），但均未对 $(770,27)$ 与 $(827,28)$ 上的全 `20/111` 扭曲族作完备不可满足封闭 | 本项首次完成 $17{,}478{,}504$ 实例零漏洞封闭并得出纤维对称破缺必要条件 $\sum_{b=0}^{9} \mathbf{1}[m_3(b)=3] \ge 1$ |
| `2026-12-26 05:25 UTC` *(公开发布于 `Helton091/mixed-vdw-w3k-lean4`)* | **本仓库 (`OurGoldbachProofs`)** · `TwistedFiberProduct.lean` & 手稿 §4–§5 | `T4-2a` 完整 Lean 4.36.0 形式化（含 `m=37 -> 111` 显式特化）+ Tier II $17{,}478{,}504$ 实例封闭与素蕴含否定定理 | **扭曲纤维积 Lean 4 形式化 + $(770,27)/(827,28)$ 全局 `20/111` 完备排除** |

**检索记录**：截至 `2026-12-26`，已交叉检索 arXiv `math.CO`、GitHub、Palomar Registry 及 AKS14 / CCH23 / TaSSAT24 / Roland (2026) 原文。

**结论**：
- **数学优先权**：对直积构造本身的思想不主张优先权；对于 $(N,k) \in \{(770,27),(827,28)\}$ 上全部 $17{,}478{,}504$ 个扭曲 `20/111` 纤维积子支撑的完备排除（Tier II）及极大桶目录素蕴含否定定理（Tier II），截至 `2026-12-26` 在所查公开来源中未发现更早的同范围完整解答。
- **Lean 4 形式化优先权**：截至 `2026-12-26`，在所查公开来源中未发现更早的扭曲纤维积循环无 3-AP 提升定理（含 $m=37 \to 111$ 特化）Lean 4 形式化实现。
