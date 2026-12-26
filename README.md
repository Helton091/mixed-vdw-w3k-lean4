# 混合范德瓦尔登数 $W(3,k)$ 的凸松弛障碍、模结构与形式化认证下界 / Relaxation Barriers, Modular Structure, and Certified Lower Bounds for Mixed van der Waerden Numbers $W(3, k)$

本仓库收录关于二色非对角（混合）范德瓦尔登数 $W(3, k) \coloneqq w(2; 3, k)$（OEIS [A007783](https://oeis.org/A007783)，Ben Green 公开问题 #14；**注意区别于三色对角数 $w(3;k,k,k)$**）的综合数学研究、英文学术手稿与完整 **Lean 4.36.0** 形式化证明包。核心成果包括：
1. **五个首次公开并经 Lean 4.36.0 内核形式化认证的世界纪录下界**（`decide +kernel`，零 `sorry`，零 `native_decide`，仅使用标准公理 `propext`、`Classical.choice`、`Quot.sound`）：$W(3,46) \ge 1684$、$W(3,47) \ge 1726$、$W(3,48) \ge 1762$、$W(3,49) \ge 1802$、$W(3,50) \ge 1844$，均通过 Mathlib 的 Hales–Jewett 定理桥接至 `FormalConjectures` / Palomar 标准的 `Green14.W 3 k > N` 定义；
2. **四组经独立翻译审计并入核的 Lean 4.36.0 结构与凸松弛障碍定理**（共 53 条公开定理）：一阶 Lasserre / Fourier-PSD 的 Bernoulli$(1/k)$ 障碍及其精确对角负 $\mathrm{SA}_2$ 违背 $(k-1)/k^2$（`T2`）；完整二阶 Sherali–Adams 及 $\mathrm{SA}_2 + \text{Lasserre-1 PSD} + r_3(L)$ 填充割的闭式障碍 $\min|R| \le \frac{N-1}{k-1}$（`T2-EXT`）；紧致的 Dirichlet–Hitting 傅里叶谱隙 $|\hat{\mathbf{1}}_R(a/q)| \le |R| - q\lfloor N/(qk)\rfloor$（`T3`）；以及 $\mathbb{Z}/m\mathbb{Z} \to \mathbb{Z}/(3m)\mathbb{Z}$（$3 \nmid m$）的普适扭曲纤维积无 3-AP 定理（`T4-2a`）；
3. **精确计算与组合分类成果（Tier II）**：完全封闭 $(N,k) \in \{(770,27),(827,28)\}$ 上全部 $17{,}478{,}504$ 个 `20/111` 扭曲纤维积子支撑（精确无解），给出 $W(3,3)=9$ 的 $\mathrm{SA}_3$ 精确有理 Farkas 无解证明、突破 $\mathrm{SA}_2+\mathrm{PSD}$ 障碍的归纳 $\tau_3(L,k)$ 全局红点数界（$35 \le |R| \le 248$ 于 $(770,27)$；$36 \le |R| \le 267$ 于 $(827,28)$）、$78/146$ 个超 $\bmod\,37$ 模流形的精确排除，以及桶目录素蕴含否定定理。

> **状态声明**：所有 Lean 4.36.0 定理、见证文件、LaTeX 手稿与 arXiv 源码包已完成完整核验并发布于本仓库（`Helton091/mixed-vdw-w3k-lean4`）；Palomar Registry 审核注册、Zenodo DOI、OEIS `A007783` 更新与 arXiv 投稿将按流程补录。关于 $W(3,27)=770$ 与 $W(3,28)=827$ 的大规模 GPU/SAT 启发式搜索未找到反例属于经验性证据（Tier III），**不构成**等式成立的数学证明。

This repository presents an integrated mathematical manuscript and a Palomar-compatible **Lean 4.36.0** formalization package for the two-color mixed (off-diagonal) van der Waerden numbers $W(3, k) \coloneqq w(2; 3, k)$ (OEIS [A007783](https://oeis.org/A007783), Ben Green's Open Problem #14; *not* the three-color diagonal number $w(3;k,k,k)$). Its main contributions are:
1. **Five first-ever lower bounds formally certified in the Lean 4.36.0 kernel** (`decide +kernel`, zero `sorry`, zero `native_decide`, standard axioms only): $W(3,46) \ge 1684$, $W(3,47) \ge 1726$, $W(3,48) \ge 1762$, $W(3,49) \ge 1802$, and $W(3,50) \ge 1844$, bridged via Mathlib's Hales–Jewett theorem to the canonical `Green14.W 3 k > N` statement matching `google-deepmind/formal-conjectures` and Palomar Registry;
2. **Four audited Lean 4.36.0 structural and convex-relaxation barrier theorems** (53 public theorems): the Level-1 Lasserre / Fourier-PSD Bernoulli$(1/k)$ barrier and its exact $(k-1)/k^2$ diagonal negative $\mathrm{SA}_2$ violation (`T2`); closed-form barriers for full $\mathrm{SA}_2$ and $\mathrm{SA}_2 + \text{Lasserre-1 PSD} + r_3(L)$ packing cuts capping $\min|R| \le \frac{N-1}{k-1}$ (`T2-EXT`); a sharp Dirichlet–Hitting Fourier spectral gap $|\hat{\mathbf{1}}_R(a/q)| \le |R| - q\lfloor N/(qk)\rfloor$ (`T3`); and a universal twisted fiber-product 3-AP-freeness lift from $\mathbb{Z}/m\mathbb{Z}$ ($3 \nmid m$) to $\mathbb{Z}/(3m)\mathbb{Z}$ (`T4-2a`);
3. **Exact computer-assisted classification and hierarchy results (Tier II)**: zero-gap exhaustion of all $17{,}478{,}504$ twisted `20/111` fiber-product sub-supports on $(N,k) \in \{(770,27),(827,28)\}$, an exact rational $\mathrm{SA}_3$ Farkas UNSAT certificate for $W(3,3)=9$, inductive $\tau_3(L,k)$ hitting cuts breaking the $\mathrm{SA}_2{+}\mathrm{PSD}$ ceiling on $W(3,7)=46$ and proving global bounds $35 \le |R| \le 248$ at $(770,27)$ and $36 \le |R| \le 267$ at $(827,28)$, $78/146$ exact beyond-$\bmod\,37$ manifold eliminations, and a prime-implicate negativity theorem for maximal 3-AP-free bucket catalogs.

> **Status notice**: All Lean 4.36.0 proofs, witnesses, PDF/LaTeX manuscript, and arXiv tarball are verified and published in this repository (`Helton091/mixed-vdw-w3k-lean4`); Palomar Registry review/registration, Zenodo DOI, OEIS `A007783` update, and arXiv submission IDs will be recorded upon completion. Heuristic search failures on $W(3,27)=770$ and $W(3,28)=827$ are explicitly classified as empirical evidence (Tier III), **not** proofs of equality.

[论文 PDF](paper/main.pdf) · [LaTeX 源码](paper/main.tex) · [arXiv 源码包](paper/arxiv.tar.gz) · [顶层定理入口](Results.lean) · [公理审计](Audit.lean) · [先例对照](PRIORITY.md) · [复现与核验](VERIFICATION.md)

---

## 主要结果 / Main results

本文严格区分三类证据等级：**Tier I**（Lean 4.36.0 内核形式化证明，零 `sorry`，仅标准公理）、**Tier II**（精确有理数 / MILP / SAT / CSP 计算机辅助证明，尚未在 Lean 内核重放）、**Tier III**（大规模经验搜索，明确不作为证明）。

| 结果 / Result | 精确范围、量词与假设 / Exact scope, quantifiers, and assumptions | 状态与证据 / Status and evidence |
| --- | --- | --- |
| **$W(3,46) \ge 1684$** (`> 1683`) | 存在 $[1,1683]$ 的二染色（$|R|=108$）不含红 3-AP 且不含蓝 46-AP | **Tier I** · [`Green14.W_3_46_gt_1683`](VdWLowerBounds/Cert_3_46_1683.lean) · [`WITNESS_46_1683.txt`](reproduce/WITNESS_46_1683.txt) · [§6](paper/main.pdf) |
| **$W(3,47) \ge 1726$** (`> 1725`) | 存在 $[1,1725]$ 的二染色（$|R|=112$）不含红 3-AP 且不含蓝 47-AP | **Tier I** · [`Green14.W_3_47_gt_1725`](VdWLowerBounds/Cert_3_47_1725.lean) · [`WITNESS_47_1725.txt`](reproduce/WITNESS_47_1725.txt) · [§6](paper/main.pdf) |
| **$W(3,48) \ge 1762$** (`> 1761`) | 存在 $[1,1761]$ 的二染色（$|R|=118$）不含红 3-AP 且不含蓝 48-AP | **Tier I** · [`Green14.W_3_48_gt_1761`](VdWLowerBounds/Cert_3_48_1761.lean) · [`WITNESS_48_1761.txt`](reproduce/WITNESS_48_1761.txt) · [§6](paper/main.pdf) |
| **$W(3,49) \ge 1802$** (`> 1801`) | 存在 $[1,1801]$ 的二染色（$|R|=120$）不含红 3-AP 且不含蓝 49-AP | **Tier I** · [`Green14.W_3_49_gt_1801`](VdWLowerBounds/Cert_3_49_1801.lean) · [`WITNESS_49_1801.txt`](reproduce/WITNESS_49_1801.txt) · [§6](paper/main.pdf) |
| **$W(3,50) \ge 1844$** (`> 1843`) | 存在 $[1,1843]$ 的二染色（$|R|=120$）不含红 3-AP 且不含蓝 50-AP | **Tier I** · [`Green14.W_3_50_gt_1843`](VdWLowerBounds/Cert_3_50_1843.lean) · [`WITNESS_50_1843.txt`](reproduce/WITNESS_50_1843.txt) · [§6](paper/main.pdf) |
| **`T2` Bernoulli$(1/k)$ 障碍与对角负 $\mathrm{SA}_2$ 精确违背** | $\forall k \ge 2$，点 $x_i = Y_{ii} = 1/k, Y_{ij}=1/k^2$（$i \neq j$）满足 $M_1 \succ 0$、Fourier-PSD、RLT、全部一/二阶 3-AP 割及非对角/正对角二阶 $k$-AP 割（目标 $N/k$），但在每条 $k$-AP $P$ 与 $j \in P$ 的有效对角负 $\mathrm{SA}_2$ 割 $(1-x_j)(\sum_{i \in P} x_i - 1) \ge 0$ 上精确取负值 $-(k-1)/k^2 < 0$ | **Tier I**（14 定理）· [`BernoulliBarrier.lean`](VdWTheory/BernoulliBarrier.lean) · [§2](paper/main.pdf) |
| **`T2-EXT` 完整 $\mathrm{SA}_2$ 与 $\mathrm{SA}_2 + \text{Lasserre-1 PSD}$ 闭式障碍** | (i) $\forall k \ge 3, N \ge k$，均匀点 $(p_k,q_k)=(\frac{k}{k^2-k+1},\frac{1}{k^2-k+1})$ 满足完整 $\mathrm{SA}_2$ 及满足 $L-1 \le k(r-1), L \le r(k-1)$ 的一/二阶 $(L,r)$-填充割，目标 $\frac{kN}{k^2-k+1}$；(ii) $\forall k \ge 3, N \ge k^2-k+1$，奇异点 $p=\frac{N-1}{(k-1)N}, q=\frac{N-k}{(k-1)^2 N}$ 满足 $M_1 \succeq 0$（$\lambda_{\mathbf{1}}=0$）、完整 $\mathrm{SA}_2$ 及满足 $Lp \le r$, $(L-1)(N-k) \le (r-1)(k-1)(N-1)$, $L \le r(k-1)$ 的一/二阶填充割，锁死 $\min|R| \le \frac{N-1}{k-1}$ | **Tier I**（18 定理）· [`SA2PSDBarrier.lean`](VdWTheory/SA2PSDBarrier.lean) · [§2](paper/main.pdf) |
| **`T3` Dirichlet–Hitting 傅里叶谱隙定理** | $\forall k \ge 1, q \ge 2, a \in \mathbb{Z}$ 且 $q \nmid a$，任意击中 $[1,N]$（或 $[0,N-1]$）内全部 $k$-AP 的有限集 $R \subset \mathbb{N}$ 满足 $\bigl|\sum_{x \in R} e^{-2\pi i a x/q}\bigr| \le |R| - q\lfloor N/(qk)\rfloor$；于 $N=12, k=3, q=2, a=1$ 取精确等号 $4 = 8 - 2 \cdot 2$ | **Tier I**（11 定理）· [`DirichletHittingGap.lean`](VdWTheory/DirichletHittingGap.lean) · [§3](paper/main.pdf) |
| **`T4-2a` 普适扭曲纤维积无 3-AP 定理** | $\forall m \ge 1$ 且 $3 \nmid m$，对任意循环无 3-AP 子集 $A_0 \subseteq \mathbb{Z}/m\mathbb{Z}$ 及任意映射 $f \colon \mathbb{Z}/m\mathbb{Z} \to \mathbb{Z}/3\mathbb{Z}$，$A_f = \{x \in \mathbb{Z}/(3m)\mathbb{Z} : x \bmod m \in A_0 \wedge x \bmod 3 \neq f(x \bmod m)\}$ 循环无 3-AP、精确基数 $|A_f| = 2|A_0|$，其周期提升在长度 $\le 6m$ 区间无非平凡 3-AP（含 $m=37 \to 111$ 显式特化） | **Tier I**（10 定理）· [`TwistedFiberProduct.lean`](VdWTheory/TwistedFiberProduct.lean) · [§4](paper/main.pdf) |
| **`20/111` 扭曲纤维积全局封闭** | 对 $(N,k)=(770,27)$ 与 $(827,28)$ 各全部 $4 \times 3^9 \times 111 = 8{,}739{,}252$ 个三元组 $(u,f,s)$（总计 $17{,}478{,}504$ 实例），**零**有效 $(3,k)$-染色存在；故任何纯 $\bmod\,37$ 有效染色必至少在一个剩余类中占满全部 3 条 $\bmod\,3$ 纤维 | **Tier II**（解析约化 + 完备 CDCL 不可满足）· [§4](paper/main.pdf) |
| **$\mathrm{SA}_3$ Farkas、归纳 $\tau_3(L,k)$ 全局界、超 $\bmod\,37$ 排除与素蕴含否定定理** | (i) $\mathrm{SA}_3$ 精确有理 Farkas 证明 $W(3,3)=9$（间隙 $1/28$）；(ii) 归纳 $\tau_3(L,k)$ 割突破 $W(3,7)=46$ 的 $\mathrm{SA}_2{+}\mathrm{PSD}$ 上界并给出精确全局界 $35 \le |R| \le 248$（$(770,27)$）与 $36 \le |R| \le 267$（$(827,28)$）；(iii) 排除 $78/146$ 个超 $\bmod\,37$ 模流形；(iv) 极大无 3-AP 桶目录 $\mathcal{M}(20),\mathcal{M}(21)$ 无长度 $\le 5$ 纯正素蕴含、无长度 $\le 3$ 非 3-AP 混合素蕴含 | **Tier II**（精确有理数 / Dantzig–Wolfe LP / Exact SAT）· [§2–§5](paper/main.pdf) |

---

## 研究背景与证明方法 / Context and proof method

- **原始问题与经典文献**：$W(3, k) = w(2; 3, k)$ 记为使 $\{1,\dots,N\}$ 的任意红蓝二染色必含红色 3-AP 或蓝色 $k$-AP 的最小正整数 $N$，收录于 OEIS [A007783](https://oeis.org/A007783)（重复项 A171081 已于 2026-12-21 并入 A007783）及 Ben Green 的 *100 Open Problems* Problem #14。已知精确值止于 $W(3,19)=349$（Ahmed–Kullmann–Snevily 2014）、$W(3,20)=389$（Kouril 2015）与 $W(3,21)=416$（Nahmias 2026）；下界在 2023–2026 年间先后由 Chowdhury–Codel–Heule（NFM 2023 / TACAS 2024）、Buehler（`PALOMAR-2026-12-06-000048`）、MelQiao（`PALOMAR-2026-12-15-000006`）与 Rodrigue Roland（`PALOMAR-2026-12-18-000041` 覆盖 $k=31..37$；Zenodo `25447538` 覆盖 $k=40..45$，至 $W(3,45) \ge 1650$）推进。**在 $k \ge 46$ 区间，截至 2026-12-26 在所查公开来源中未发现更早的下界记录**（详见 [PRIORITY.md](PRIORITY.md)）。
- **核心改进维度**：
  1. **下界前沿外推（$k=46..50$）**：在 Blackwell GPU（RTX 5090）L2 驻留局部搜索（`vdw_warp_v4`）发现 $\bmod\,37 + \mathrm{MIN}_4$ 边界离群点见证后，采用移位 `Nat` 位掩码引擎（`VdWLowerBounds/BitmaskEngine.lean`）配合 Lean 4.36.0 `decide +kernel` 完成零依赖与全 Mathlib（Hales–Jewett 非空性桥接 `Green14.W`）双重内核认证；
  2. **凸松弛与傅里叶障碍理论**：首次对有限 $W(3,k)$ 的 Lasserre-1 / Sherali–Adams 二阶松弛给出解析精确可行点与闭式上界（`T2`, `T2-EXT`），证明仅靠 $\mathrm{SA}_2 + \text{Lasserre-1 PSD} + r_3$ 填充割无法突破 $\frac{N-1}{k-1}$，并结合 `T3` 傅里叶谱隙与归纳 $\tau_3(L,k)$ 割刻画了有效突破路径；
  3. **模结构精确排除与求解器工程**：以 `T4-2a` 刻画 $\bmod\,37 \to \bmod\,111$ 的扭曲纤维积族并完成 $17.48\text{M}$ 实例的零漏洞精确封闭，配合 IPASIR-UP Bucket-GAC 与高阶 Bucket-CSP 揭示 $\bmod\,37$ 吸引盆的组合机制。
- **共享工具与适配声明**：[`Challenge.lean`](Challenge.lean) 中的 `Set.IsAPOfLengthWith`、`Set.IsAPOfLength`、`Green14.mixedMonoAPGuaranteeSet`、`Green14.W` 精确对齐 `google-deepmind/formal-conjectures`（`FormalConjectures/GreensOpenProblems/14.lean`，Apache-2.0）；Hales–Jewett 非空性与移位位掩码桥接范式参考并适配自 Dominic Dabish（`@Deldor14`）、Kevin Buehler（`PALOMAR-2026-12-06-000048`）及 Rodrigue Roland（`PALOMAR-2026-12-18-000041`）。全部复现步骤、工具链锁文件、模块编译数据、文件 SHA-256 与 74 条定理的 `#print axioms` 审计日志统一记录于 [VERIFICATION.md](VERIFICATION.md)。

---

## 提交与贡献 / Contributions and milestones

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 文献与社区先例盘点、Palomar / Zenodo / OEIS / Formal Conjectures 规范核查 | `OurGoldbachProofs` / `Helton091` · [`PRIORITY.md`](PRIORITY.md) | `2026-12-26 05:13 UTC`（完成先例与规范审核） |
| 五项 $W(3,46..50)$ 首次认证见证发现与 Lean 4.36.0 Palomar 证明包构建（18 模块、`74/74` 公理审计、`StandaloneKernelCerts.lean`） | `OurGoldbachProofs`（Team 4 GPU 搜索、Team 6 理论形式化 & Pub-Team B 打包）· [`Results.lean`](Results.lean) · [`BUILD_AUDIT.md`](BUILD_AUDIT.md) | `2026-12-26 05:25 UTC`（本地完成全量编译与公理审计） |
| 22 页英文数学论文撰写、排版与独立 `arxiv.tar.gz` 打包复编 | `OurGoldbachProofs`（Pub-Team C）· [`paper/main.pdf`](paper/main.pdf) | `2026-12-26 05:25 UTC`（本地完成零警告编译与解包复核） |
| `math-repository-standard` 顶层成果文档归档（`README.md`、`PRIORITY.md`、`VERIFICATION.md`、`AGENTS.md`） | `OurGoldbachProofs`（Pub-Team A 总装）· [`PRIORITY.md`](PRIORITY.md) · [`VERIFICATION.md`](VERIFICATION.md) | `2026-12-26 05:30 UTC`（完成归档并整理发布仓） |

---

## 仓库目录 / Repository layout

- [`paper/`](paper/) — 22 页英文论文 [`main.pdf`](paper/main.pdf)、LaTeX 源码 [`main.tex`](paper/main.tex)、参考文献 [`references.bib`](paper/references.bib)、预编译 [`main.bbl`](paper/main.bbl)、独立 arXiv 源码包 [`arxiv.tar.gz`](paper/arxiv.tar.gz)
- **仓库根目录（Lean 4.36.0 工程）** — Palomar Registry 就绪的完整 Lean 4.36.0 工程（[`Results.lean`](Results.lean)、[`Audit.lean`](Audit.lean)、[`Challenge.lean`](Challenge.lean)、[`Solution.lean`](Solution.lean)、[`VdWLowerBounds/`](VdWLowerBounds/)、[`VdWTheory/`](VdWTheory/)、[`formalization.yaml`](formalization.yaml)、[`comparator.json`](comparator.json)、[`.zenodo.json`](.zenodo.json)、[`BUILD_AUDIT.md`](BUILD_AUDIT.md)）
- [`reproduce/`](reproduce/) — 5 份原始 0/1 见证文件（`WITNESS_46_1683.txt`–`WITNESS_50_1843.txt`）、[`SHA256SUMS.txt`](reproduce/SHA256SUMS.txt) 与零依赖 Python 3 独立验证脚本 [`verify_witnesses.py`](reproduce/verify_witnesses.py)

---

## 仓库元数据 / Repository metadata

- **Repository**: `Helton091/mixed-vdw-w3k-lean4`
- **Topics**: `van-der-waerden`, `ramsey-theory`, `additive-combinatorics`, `combinatorics`, `lean4`, `mathlib`, `formal-verification`, `sat-solving`

---

## 论文、引用与许可证 / Paper, citation, and license

- **论文作者署名**：`OurGoldbachProofs`（见 [`paper/main.tex`](paper/main.tex)，遵循 [OurGoldbachProofs/math-repository-standard](https://github.com/OurGoldbachProofs/math-repository-standard)；个人对外投稿时按 `formalization.yaml` 与 `main.tex` 注释栏填写人类署名）。
- **预印本与 DOI 状态**：手稿 [`paper/main.pdf`](paper/main.pdf) 与源码包 [`paper/arxiv.tar.gz`](paper/arxiv.tar.gz) 均已在本地通过独立复编，**尚未**上传 arXiv、尚未铸造 Zenodo 版本 DOI，Palomar Registry 审核注册正在推进中。
- **推荐引用 / BibTeX**：

```bibtex
@misc{ourgoldbachproofs2026mixedvdw,
  author       = {{OurGoldbachProofs}},
  title        = {Relaxation Barriers, Modular Structure, and Certified Lower Bounds for Mixed van der Waerden Numbers W(3, k)},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/Helton091/mixed-vdw-w3k-lean4}},
  note         = {Lean 4.36.0 formalization package and preprint (Palomar Registry, Zenodo DOI, and arXiv IDs pending)}
}
```

- **许可证**：本仓库代码与 Lean 4 证明包采用 **Apache License 2.0**（完整文本见 [`LICENSE`](LICENSE)）。第三方引用定义（`google-deepmind/formal-conjectures`、`Dominic Dabish / @Deldor14`、`Mathlib4`）保留各自原始 Apache-2.0 许可与署名。
- **AI 协作披露**：本研究的文献检索、GPU/SAT 算法工程、理论探索与 Lean 4 形式化过程均在人类主导下借助多智能体 AI 系统协作完成；全部 Tier I 结论均独立通过 Lean 4.36.0 内核无条件验证（零 `sorry`，仅标准公理）。
