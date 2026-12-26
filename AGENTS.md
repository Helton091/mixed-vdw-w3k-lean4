# Repository Maintenance Guide (`mixed-vdw-w3k`)

本仓库归档混合范德瓦尔登数 $W(3,k) = w(2;3,k)$ 的 Lean 4.36.0 形式化证明、原始见证与英文论文，遵循 **[OurGoldbachProofs 数学成果仓库规范](https://github.com/OurGoldbachProofs/math-repository-standard)**。后续维护、扩充新纪录或发布前，请遵守下列约定：

## 1. 形式化与内核硬约束
- **声明不可篡改**：[`Challenge.lean`](Challenge.lean) 与 [`VdWLowerBounds/Definitions.lean`](VdWLowerBounds/Definitions.lean) 中的 `Green14.W` 相关定义必须与 `google-deepmind/formal-conjectures`（`14.lean`）保持逐字节一致。
- **Palomar 源码规范**：仓库内**每一个** `.lean` 文件（不含 `lakefile.lean`）都必须以 `module` 关键字开头（`/-!` 模块文档须置于 `module` 之后）且不超过 10,000 行；`Challenge.lean` 须仅依赖标准 Mathlib（不超过 300 行推荐线）。
- **零禁令构造**：除 `Challenge.lean` 刻意保留的待证目标 `sorry` 外，全部模块须零 `sorry`、零 `native_decide` / `bv_decide`、零自定义 `axiom`；所有顶层定理须通过 [`Audit.lean`](Audit.lean) 的 `#print axioms` 审计（严格落于 `[propext, Classical.choice, Quot.sound]`）。
- **工具链锁定**：保持 [`lean-toolchain`](lean-toolchain)（`leanprover/lean4:v4.36.0`）与 [`lake-manifest.json`](lake-manifest.json)（`mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）同步；严禁提交 `.lake/` 或编译产物（`.olean`/`.ilean`/`.o`/`.trace`）。

## 2. 文档分工与证据纪律
- **三层证据边界**：严格区分 **Tier I**（Lean 4.36.0 内核证明）、**Tier II**（精确有理数 / MILP / SAT / CSP 计算机辅助结论）与 **Tier III**（经验搜索，永不表述为证明）。
- **首页不放编译报告**：[`README.md`](README.md) 仅呈现双语数学结论、范围、方法与入口；构建命令、版本锁定、SHA-256 校验与 `#print axioms` 日志统一维护在 [`VERIFICATION.md`](VERIFICATION.md)；先例与优先权检索统一维护在 [`PRIORITY.md`](PRIORITY.md)。
- **论文署名与同步**：[`paper/main.tex`](paper/main.tex) 遵循组织规范使用 `\author{OurGoldbachProofs}`；修改正文后须重编 [`paper/main.pdf`](paper/main.pdf) 并重新生成与隔离复编 [`paper/arxiv.tar.gz`](paper/arxiv.tar.gz)。

## 3. 对外发布与署名红线
- **人类署名硬约束**：[`formalization.yaml`](formalization.yaml) 的 `project.authors` / `project.responsible_maintainers` 与 [`.zenodo.json`](.zenodo.json) 的 `creators` 严禁填入 AI 模型或智能体名称（AI 协作须如实披露于 `automation.methods` 与致谢）。
- **对外动作需人工授权**：任何公开 GitHub 推送、Release 打标、Zenodo DOI 铸造、Palomar 注册、OEIS 编辑、PR 或 arXiv 上传前，均须获得明确人工批准。
