# 复现与核验 / Reproduction and verification

> **核验日期**：`2026-12-26`（UTC）  
> **核验范围**：本文件汇总本仓库（`Helton091/mixed-vdw-w3k-lean4`）的全部可复现命令、锁定工具链与依赖版本、18 模块 Lean 4.36.0 编译记录、74 条定理 `#print axioms` 公理审计、独立 Python 3 见证交叉校验，以及 22 页 LaTeX 手稿与 `paper/arxiv.tar.gz` 的零警告复编结果。详尽原始日志归档于 [`BUILD_AUDIT.md`](BUILD_AUDIT.md)。

---

## 1. 证据来源与锁定环境

| 项目 | 锁定值 / 位置 | 说明 |
| --- | --- | --- |
| **发布仓库** | `Helton091/mixed-vdw-w3k-lean4` | 根目录扁平化 Lean 4.36.0 Palomar 工程 |
| **Lean 工具链** | `leanprover/lean4:v4.36.0` ([`lean-toolchain`](lean-toolchain)) | 与 `PALOMAR-2026-12-15-000006` 精确一致 |
| **Mathlib 锁定提交** | `leanprover-community/mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`) | 完整 9 包锁定见 [`lake-manifest.json`](lake-manifest.json) |
| **Palomar 机械核验基准** | `PalomarRegistry/PalomarSubmission @ e6254aed82dfc3bace3b4a7109c2c29a1cca56e8` (`2026-12-25`) | `palomar-standard-v1`（`comparator.json` + `formalization.yaml`） |
| **LaTeX 编译器** | `pdfTeX 3.141592653-2.6-1.40.29 (TeX Live 2026)` + `BibTeX 0.99e` | Windows 本地编译与 `arxiv.tar.gz` 隔离解包复编 |
| **许可证** | `Apache-2.0`（完整标准文本见 [`LICENSE`](LICENSE)） | 匹配 [`formalization.yaml`](formalization.yaml) 与 [`.zenodo.json`](.zenodo.json) |
| **外部发布与 CI 状态** | **GitHub 公开仓已发布；Palomar 预检与审核进行中** | Zenodo DOI、Palomar Registry 最终注册 ID、OEIS `A007783` 与 arXiv 编号将在审阅完成后补录 |

### 9 包锁定清单（`lake-manifest.json`）

- `mathlib`: `leanprover-community/mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`)
- `batteries`: `leanprover-community/batteries @ b4b25a3886a16daacaf6615c2eea7170a6e8f458`
- `aesop`: `leanprover-community/aesop @ 66ff77cf0c4c898799e4b94d14db55f7a02d0c5a`
- `Qq`: `leanprover-community/quote4 @ ff055a2fcc835935e0ae607339b455a5f5896b4b`
- `proofwidgets`: `leanprover-community/ProofWidgets4 @ 2f0f3520daeac2d9310ff25b7a877a0e5cdaa203`
- `importGraph`: `leanprover-community/import-graph @ 8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0`
- `LeanSearchClient`: `leanprover-community/LeanSearchClient @ 4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9`
- `plausible`: `leanprover-community/plausible @ 054b228ce0ac61d767c6e71ba73a24728f191b72`
- `Cli`: `leanprover/lean4-cli @ 50810f72af7618bee62fe9800dc26e806c188703` (`v4.36.0`)

---

## 2. 可复制复现步骤 / Reproducible commands

### 2.1 零依赖独立 Python 3 见证与 Lean 位掩码交叉验证（~0.15 秒）

```powershell
python3 reproduce/verify_witnesses.py
```

检验所有 5 份原始见证（`reproduce/WITNESS_46_1683.txt`–`WITNESS_50_1843.txt`）的无红 3-AP 与无蓝 $k$-AP 性质、核对 `reproduce/SHA256SUMS.txt`，并与 `VdWLowerBounds/Cert_3_*_*.lean` 内的十六进制位掩码逐比特交叉比对。

### 2.2 零 Mathlib 纯 Lean 4.36.0 内核验证（~4 秒，无需下载 Mathlib）

```bash
lean VdWLowerBounds/StandaloneKernelCerts.lean
```

直接在 Lean 4.36.0 内核中以 `decide +kernel` 一次性验证全部 5 条世界纪录下界证书（`N = 1683, 1725, 1761, 1801, 1843`）。

### 2.3 完整 18 模块 Lean 4.36.0 + Mathlib 编译与 74 定理公理审计

- **在独立检出（含标准 `lake` 缓存）中**：

```bash
lake exe cache get
lake build
lake env lean Audit.lean
```

*(源码重编与缓存说明：全部 18 个自有 `.lean` 模块均从源码逐一编译，仅复用锁定提交 `fc4f59e5` 的标准 Mathlib `.olean` 缓存。)*

### 2.4 论文 PDF 与 `arxiv.tar.gz` 独立解包复编

```bash
# 完整源码编译（含 BibTeX）
cd paper
pdflatex -interaction=nonstopmode -halt-on-error main.tex
bibtex main
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex

# 模拟 arXiv AutoTeX：仅从 arxiv.tar.gz 解包至空白临时目录编译（不跑 bibtex）
mkdir -p /tmp/vdw_arxiv_check
tar -xzf paper/arxiv.tar.gz -C /tmp/vdw_arxiv_check
cd /tmp/vdw_arxiv_check
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

---

## 3. 核验记录总表 / Verification summary

| 对象 | 命令或证据 | 实际结果与限制 |
| --- | --- | --- |
| **Lean 4.36.0 全量编译** | `lake build` + `lake env lean Audit.lean`（详见 [`BUILD_AUDIT.md`](BUILD_AUDIT.md)） | **`18/18` 模块全部 `exit 0`**，顺序总耗时 **`174.94s`**；非 `Challenge.lean` 模块 **`0` `sorry`、`0` 警告**；`Challenge.lean` 仅含 5 条刻意保留的 Palomar 待证目标 `sorry` |
| **零 Mathlib 裸内核证书** | `lake env lean VdWLowerBounds/StandaloneKernelCerts.lean` | **`exit 0`**，耗时 **`3.97s`**（5 项世界纪录均约 `0.79s`/项），`0` 警告，`0` Mathlib 依赖 |
| **公理与静态安全审计** | `lake env lean Audit.lean` + 静态扫描（[`Audit.lean`](Audit.lean)） | **`74/74` 顶层定理**（`Green14` 5 条 + `MixedVdWResults` 1 条 + 桥接与回避 15 条 + `T3` 11 条 + `T4-2a` 10 条 + `T2` 14 条 + `T2-EXT` 18 条）全部严格落于 `[propext, Classical.choice, Quot.sound]`；**零 `sorryAx`、零 `Lean.ofReduceBool`（零 `native_decide`）、零 `bv_decide`、零自定义 `axiom`** |
| **Palomar 合约本地预检** | Palomar 源码与合约静态预检 | `18/18` `.lean` 文件均以 `module` 开头且 $\le 825$ 行（上限 10,000）；`Challenge.lean` 仅 73 行且仅导入 5 个 Mathlib 模块；`Green14.W` 与 `Challenge.lean` 逐字节一致；`comparator.json` 中 `definition_names: []` 且无 `external_kernels`；**限制**：远端 `PalomarSubmission`（`con-ron` + `nanoda` + `codex:gpt-6.2-sol`）待公开推送后运行 |
| **独立 Python 3 见证复核** | `python reproduce/verify_witnesses.py` | **`exit 0`**，耗时 **`0.148s`**，`0` 违背（`red3AP=0, blueKAP=0`），`SHA256SUMS.txt` 全匹配，与 5 个 Lean 证书十六进制位掩码逐位一致 |
| **论文 PDF 与 arXiv 源码包** | `pdflatex` + `bibtex` 及 `paper/arxiv.tar.gz` 隔离解包 3 遍编译 | **`main.pdf` 22 页（`597,719` 字节）**，`0` LaTeX/BibTeX/`hyperref`/overfull `\hbox` 警告，30 条参考文献完整解析；`arxiv.tar.gz` 仅含 `['main.tex', 'main.bbl', 'references.bib']`，隔离解包复编第 3 遍 `0` 警告且输出字节数与 `main.pdf` 完全一致；作者栏 `\author{OurGoldbachProofs}`；全 22 页渲染图人工目检通过 |
| **Tier II / Tier III 边界** | 见论文 §1.2 与各节显式标签 | Tier II（`17,478,504` `20/111` 封闭、$\mathrm{SA}_3$ Farkas、$\tau_3(L,k)$ 全局界、$78/146$ 超 $\bmod\,37$ 排除、素蕴含否定定理）由精确 Python/SAT/MILP 证毕，**尚未**在 Lean 4 内核重放；Tier III（`>255B` GPU 翻转等）明确声明**不构成** $W(3,27)=770$ 或 $W(3,28)=827$ 的证明 |

---

## 4. 关键产物精确度量与 SHA-256 摘要（摘录自审计单）

### 4.1 五项世界纪录下界证书与见证（`BUILD_AUDIT.md`）

| 下界 | Palomar 定理名 | `N` | `\|R\|` | Mathlib 编译耗时 | 见证文件 SHA-256 (`reproduce/WITNESS_*.txt`) | Lean 证书 SHA-256 (`VdWLowerBounds/Cert_*.lean`) |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `W(3, 46) >= 1684` | `Green14.W_3_46_gt_1683` | `1683` | `108` | `8.52s` | `3a4de6ca76010b9b4f203275df78406ba94361eb25ee8f43673fee56a12b081d` | `e68945975b92b4ee2f4bad6065c78ee45dba349902a7658b895bd19e55ce9219` |
| `W(3, 47) >= 1726` | `Green14.W_3_47_gt_1725` | `1725` | `112` | `9.05s` | `e1066758760c1b75530aee4592cddac3718b68b988d2f27bd10ca52c1aa27626` | `fd9f3475e4a1f33b11d0c040946eb470f378e0668b4db999650b795be87f35a6` |
| `W(3, 48) >= 1762` | `Green14.W_3_48_gt_1761` | `1761` | `118` | `7.35s` | `9e5277cefa8f3b8504f6e5b587ca02f032c3725b1530187ff1da6b15f978e97d` | `d0dd509af87bc68494ffb8307d8a6c4f2e1ae904d902e1c338db7ef0ce9689a7` |
| `W(3, 49) >= 1802` | `Green14.W_3_49_gt_1801` | `1801` | `120` | `7.41s` | `cddc3c0482c2685f52aac6bde59c4b8d75905b445d78ef0d5bab3877169b2fb0` | `20492e92661a68252d2309e93c770a6893339ae0b8594431c8e1a5c319a7676f` |
| `W(3, 50) >= 1844` | `Green14.W_3_50_gt_1843` | `1843` | `120` | `7.23s` | `0350da92f3d1b0e459cd5c886b360281b75ddb9a00ce645a119208b38ea9cfae` | `332aecffe7d9f66c1155b7f736d80b2593bd2f6d8186738bb7600bfb802e6517` |

### 4.2 四组结构与障碍理论模块（`VdWTheory/`）

| 模块 | 定理编号 | 公开定理数 | 行数 | 编译耗时 | 文件 SHA-256 (LF UTF-8) |
| --- | --- | ---: | ---: | ---: | --- |
| `VdWTheory/DirichletHittingGap.lean` | **T3** | 11 | 465 | `14.11s` | `c6b1eef8b318f0a31285a38c6c4a73be37309251a4febce813f310a85e661ce8` |
| `VdWTheory/TwistedFiberProduct.lean` | **T4-2a** | 10 | 247 | `12.82s` | `84f08222f98e0b21a1c97815373121071e418c365922a05ffb9e7cca0a2de02b` |
| `VdWTheory/BernoulliBarrier.lean` | **T2** | 14 | 358 | `13.37s` | `27155a954a5d4577f586ef51dc8d800eb6bceaced5f9597844f4d655bd316de4` |
| `VdWTheory/SA2PSDBarrier.lean` | **T2-EXT** | 18 | 825 | `13.70s` | `c0b474b67ad39d28ade65cbab62a8587ff07ad378dc94c6133316553af135d09` |

### 4.3 核心入口、配置文件与论文归档 SHA-256

| 文件 | 字节数 | SHA-256 |
| --- | ---: | --- |
| `Challenge.lean` | `3,020` *(73 行)* | `9d7bc0d7fc34fbe8a9d3c177efa18e1262c21e89c7bd682378f5b07bc56debad` |
| `Solution.lean` | `781` *(21 行)* | `ae09d68b6eb7ff3f93e6753d72d424d47bcbbfde29924a28bcbf02072901dfc1` |
| `Results.lean` | `1,895` *(50 行)* | `baa44c9bffd43ddb8ea678cb18b805f0e00b01a1109d1edda4b450abea5b3caa` |
| `Audit.lean` | `9,144` *(188 行)* | `3641151e9a3ca669519b116ac7dbd31c838619ae8989514392df6c5a50516397` |
| `VdWLowerBounds/StandaloneKernelCerts.lean` | `5,020` *(89 行)* | `c692814fbfab8f0401e2447dc6b79b4eead1155d4ff0a68b35a4b73646a45a6c` |
| `lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | `487` | `fcde425da7357e483d03109ec08e415cd3263361ecf7c723bccbd30d140e6b18` |
| `lake-manifest.json` | `3,147` | `f96e05a2c9da14d5e05e7d1eb198f6764e8d8c2f199da710a77c875355e0a9ff` |
| `comparator.json` | `357` | `d1bea5f3e7a2eaaf3bce7d63953e7c856b3b5a10b0113a1accc4f4016a1bae94` |
| `formalization.yaml` | `8,995` | `5a77cdc63c2ac6c79f6873a7fc8545029ffa9fd06129b974a3aecac36ec2d2bc` |
| `.zenodo.json` | `1,805` | `3eb7e921930a8e3f74d48e2e380876c33b13d33285c177c69b6d9af6c6a2c28e` |
| `LICENSE` | `11,357` | `b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1` |
| `reproduce/verify_witnesses.py` | `7,652` | `930973511367c5aad04fd4a12762ca87181161e7c5b04c98a19245855a2d8eee` |
| `reproduce/SHA256SUMS.txt` | `430` | `fcc0c112e5c7d2f6e03da81d61007853c65459b110400898e684555c3f8dbb35` |
| `paper/main.tex` | `110,311` | `a2c0cd272b08c61d262fec69f1bdf428bdbe1bbe394687e179416d9e942468e0` |
| `paper/references.bib` | `8,046` | `16a7cbd5adf1d5ed84f70ce5a0d3f145ffb903099e1cc93e7a2c3cc382b1a41a` |
| `paper/main.bbl` | `6,103` | `7789756b10c353fbdfffd81dc8d5c89029384223da447b2910a043cc20eb8f6a` |
| `paper/main.pdf` | `597,719` *(22 页)* | `77d6a63f65346846cbe131acdf76aea887840b3bb7fa4be9af43ad8bdc26002d` |
| `paper/arxiv.tar.gz` | `42,924` | `0c8d86819f385ed5fa822a8432fa64694ffde9adcc13ad9e56cbcace204eb37c` |

*(注：全部 18 个 Lean 模块的完整逐文件 SHA-256 与 74 条定理的逐行 `#print axioms` 原文输出见 [`BUILD_AUDIT.md`](BUILD_AUDIT.md)。)*

---

## 5. 外部核验与归档进度 / External verification status

1. [`formalization.yaml`](formalization.yaml) 与 [`.zenodo.json`](.zenodo.json) 已由人类维护者 `Helton091` 署名完成。
2. 公开仓库 `Helton091/mixed-vdw-w3k-lean4` 已完成本地源码与合约校验并推送至 GitHub。
3. Palomar Registry 审核注册（`con-ron` + `nanoda` + `codex:gpt-6.2-sol`）、Zenodo Release DOI、OEIS `A007783` 更新与 arXiv `math.CO` 投稿完成后，将在本文件补录对应的永久编号与 CI 链接。
