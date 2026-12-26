# Build & Kernel Verification Audit (Root-Flattened Lean 4.36.0 Package)

- **Date**: 2026-12-26
- **Builder**: Pub-Team B (Palomar-Grade Lean 4.36.0 Certificate & Repository Builder)
- **Lean Toolchain**: `leanprover/lean4:v4.36.0` (exact match with `PALOMAR-2026-12-15-000006` and `upstream/lean`)
- **Pinned Mathlib**: `leanprover-community/mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`)
- **Build Mode**: Strictly sequential single-process compilation (`1` `lake env lean` process at a time), reusing cached Mathlib `.olean`s from pinned Mathlib `v4.36.0` via `LEAN_PATH` and emitting package `.olean`s strictly under `.lake/build/lib/lean/`.
- **Overall Result**: **18/18 Lean modules compiled (`exit 0`, `0` unexpected warnings, `174.94s` total sequential time)**; **`74/74` top-level theorems audited by `#check` + `#print axioms` (`100%` subset of `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `Lean.ofReduceBool`)**; bare zero-Mathlib `StandaloneKernelCerts.lean` passed in **`3.97s`**; independent zero-dependency Python 3 verifier `reproduce/verify_witnesses.py` passed (`exit 0`, `0` violations).

---

## 1. World-Record Lower-Bound Certificates (`W(3, 46..50)`)

All five brand-new first-ever lower bounds for off-diagonal van der Waerden numbers $W(3, k) = w(2; 3, k)$ (OEIS `A007783`; `A171081` merged as duplicate on 2026-12-21) are certified purely inside the Lean 4.36.0 kernel via `decide +kernel` using our shifted-`Nat` bitmask engine (`VdWLowerBounds/BitmaskEngine.lean`) and bridged to:
1. Canonical `FormalConjectures` / Palomar `Green14.W 3 k > N` (via Mathlib's Hales–Jewett theorem `Combinatorics.Line.exists_mono_in_high_dimension`),
2. Zero-loophole avoiding colouring `VdWLowerBounds.ExistsAvoidColoring N k`,
3. Exact benchmark predicate refutation `¬ VdWLowerBounds.good N k`, and
4. Textbook forcing refutation `¬ VdWLowerBounds.IsVanDerWaerdenForcing N 3 k`.

*(Pub-Team D's time-boxed GPU+SAT sniper run on `W(3, 38) N=1380`, `W(3, 39) N=1419`, and `W(3, 45) N=1650` completed with 0 new 0-violation witnesses; the release is frozen cleanly on `W(3, 46..50)`.)*

| World Record | Palomar Theorem (`Challenge`/`Solution`) | `N` | `|R|` | Lean 4.36.0 Compile (w/ Mathlib) | Witness File SHA-256 (`WITNESS_k_N.txt`) | Lean Cert File SHA-256 (`Cert_3_k_N.lean`) |
|---|---|---:|---:|---:|---|---|
| `W(3, 46) >= 1684` (`> 1683`) | `Green14.W_3_46_gt_1683` | `1683` | `108` | `8.52s` | `3a4de6ca76010b9b4f203275df78406ba94361eb25ee8f43673fee56a12b081d` | `e68945975b92b4ee2f4bad6065c78ee45dba349902a7658b895bd19e55ce9219` |
| `W(3, 47) >= 1726` (`> 1725`) | `Green14.W_3_47_gt_1725` | `1725` | `112` | `9.05s` | `e1066758760c1b75530aee4592cddac3718b68b988d2f27bd10ca52c1aa27626` | `fd9f3475e4a1f33b11d0c040946eb470f378e0668b4db999650b795be87f35a6` |
| `W(3, 48) >= 1762` (`> 1761`) | `Green14.W_3_48_gt_1761` | `1761` | `118` | `7.35s` | `9e5277cefa8f3b8504f6e5b587ca02f032c3725b1530187ff1da6b15f978e97d` | `d0dd509af87bc68494ffb8307d8a6c4f2e1ae904d902e1c338db7ef0ce9689a7` |
| `W(3, 49) >= 1802` (`> 1801`) | `Green14.W_3_49_gt_1801` | `1801` | `120` | `7.41s` | `cddc3c0482c2685f52aac6bde59c4b8d75905b445d78ef0d5bab3877169b2fb0` | `20492e92661a68252d2309e93c770a6893339ae0b8594431c8e1a5c319a7676f` |
| `W(3, 50) >= 1844` (`> 1843`) | `Green14.W_3_50_gt_1843` | `1843` | `120` | `7.23s` | `0350da92f3d1b0e459cd5c886b360281b75ddb9a00ce645a119208b38ea9cfae` | `332aecffe7d9f66c1155b7f736d80b2593bd2f6d8186738bb7600bfb802e6517` |

- **Combined Zero-Mathlib Pure-Kernel Check (`VdWLowerBounds/StandaloneKernelCerts.lean`)**: All five witnesses (`N = 1683..1843`) verified together via bare `lake env lean VdWLowerBounds/StandaloneKernelCerts.lean` (`decide +kernel`, zero Mathlib imports) in **`3.97s`** (`exit 0`, `0` warnings, ~`0.79s` average per certificate).

---

## 2. Complete Sequential Lean 4.36.0 Build Table (18 Modules)

Reproducible commands (standalone checkout):
```bash
lake exe cache get
lake build
lake env lean Audit.lean
lean VdWLowerBounds/StandaloneKernelCerts.lean
```

| Module | Lines | Exit | Wall Time | Warnings / `sorry` | File SHA-256 (LF UTF-8) |
|---|---:|---|---:|---|---|
| `VdWLowerBounds/Definitions.lean` | 325 | `exit 0` | `9.41s` | 0 `sorry`, 0 warnings | `3c7a8586df4d891a251d27a880d513beee6ddf2ec423e3dd08ff51ae611f46f2` |
| `VdWLowerBounds/BitmaskEngine.lean` | 229 | `exit 0` | `7.70s` | 0 `sorry`, 0 warnings | `99d3bbc596cd6ed8e817240f9675cb5761f1182187cfb6546255622dd6c45991` |
| `VdWLowerBounds/Cert_3_46_1683.lean` | 51 | `exit 0` | `8.52s` | 0 `sorry`, 0 warnings | `e68945975b92b4ee2f4bad6065c78ee45dba349902a7658b895bd19e55ce9219` |
| `VdWLowerBounds/Cert_3_47_1725.lean` | 51 | `exit 0` | `9.05s` | 0 `sorry`, 0 warnings | `fd9f3475e4a1f33b11d0c040946eb470f378e0668b4db999650b795be87f35a6` |
| `VdWLowerBounds/Cert_3_48_1761.lean` | 51 | `exit 0` | `7.35s` | 0 `sorry`, 0 warnings | `d0dd509af87bc68494ffb8307d8a6c4f2e1ae904d902e1c338db7ef0ce9689a7` |
| `VdWLowerBounds/Cert_3_49_1801.lean` | 51 | `exit 0` | `7.41s` | 0 `sorry`, 0 warnings | `20492e92661a68252d2309e93c770a6893339ae0b8594431c8e1a5c319a7676f` |
| `VdWLowerBounds/Cert_3_50_1843.lean` | 51 | `exit 0` | `7.23s` | 0 `sorry`, 0 warnings | `332aecffe7d9f66c1155b7f736d80b2593bd2f6d8186738bb7600bfb802e6517` |
| `VdWLowerBounds/StandaloneKernelCerts.lean` | 89 | `exit 0` | `3.55s` | 0 `sorry`, 0 warnings | `c692814fbfab8f0401e2447dc6b79b4eead1155d4ff0a68b35a4b73646a45a6c` |
| `VdWLowerBounds.lean` | 17 | `exit 0` | `7.12s` | 0 `sorry`, 0 warnings | `c601935bea7bcf7e11564a66b01d317e65a9c889801f5600068a3b6390852a56` |
| `Challenge.lean` | 73 | `exit 0` | `7.63s` | 5 deliberate Palomar `sorry` statements | `9d7bc0d7fc34fbe8a9d3c177efa18e1262c21e89c7bd682378f5b07bc56debad` |
| `Solution.lean` | 21 | `exit 0` | `9.27s` | 0 `sorry`, 0 warnings | `ae09d68b6eb7ff3f93e6753d72d424d47bcbbfde29924a28bcbf02072901dfc1` |
| `VdWTheory/DirichletHittingGap.lean` | 465 | `exit 0` | `14.11s` | 0 `sorry`, 0 warnings | `c6b1eef8b318f0a31285a38c6c4a73be37309251a4febce813f310a85e661ce8` |
| `VdWTheory/TwistedFiberProduct.lean` | 247 | `exit 0` | `12.82s` | 0 `sorry`, 0 warnings | `84f08222f98e0b21a1c97815373121071e418c365922a05ffb9e7cca0a2de02b` |
| `VdWTheory/BernoulliBarrier.lean` | 358 | `exit 0` | `13.37s` | 0 `sorry`, 0 warnings | `27155a954a5d4577f586ef51dc8d800eb6bceaced5f9597844f4d655bd316de4` |
| `VdWTheory/SA2PSDBarrier.lean` | 825 | `exit 0` | `13.70s` | 0 `sorry`, 0 warnings | `c0b474b67ad39d28ade65cbab62a8587ff07ad378dc94c6133316553af135d09` |
| `VdWTheory.lean` | 20 | `exit 0` | `11.03s` | 0 `sorry`, 0 warnings | `eb31cfc0df24dce932a8a95aa9f702a474e0f978bc4d71d0135d77aa88c237f1` |
| `Results.lean` | 50 | `exit 0` | `12.66s` | 0 `sorry`, 0 warnings | `baa44c9bffd43ddb8ea678cb18b805f0e00b01a1109d1edda4b450abea5b3caa` |
| `Audit.lean` | 188 | `exit 0` | `13.01s` | 0 `sorry`, 0 warnings | `3641151e9a3ca669519b116ac7dbd31c838619ae8989514392df6c5a50516397` |

### Stage-2 Audited `VdWTheory` Provenance Mapping

The four theory modules in `VdWTheory/` preserve **100% of every mathematical definition, theorem statement, and proof** from the Stage-2 independently translation-audited originals, with ONLY the minimal Lean 4.36 `module` / `public import` / `@[expose] public section` header required by Palomar Registry's `submission_contract.py` (plus a 1-line proof tactic adjustment `by rw [Nat.cast_sub hk]; simp` at `BernoulliBarrier.lean:302` for opaque `Real` in `module` mode; theorem statement untouched):

| Theory Module | Theorem ID | Public Theorems | Stage-2 Pre-Packaging SHA-256 | Packaged `module` SHA-256 (`VdWTheory/`) |
|---|---|---:|---|---|
| `VdWTheory/DirichletHittingGap.lean` | **T3** (Dirichlet–Hitting Spectral Gap) | 11 | `60ce143c11770abef700a56903f4d2bac1e0862f7b703ec701cecdae20ed9dac` | `c6b1eef8b318f0a31285a38c6c4a73be37309251a4febce813f310a85e661ce8` |
| `VdWTheory/TwistedFiberProduct.lean` | **T4-2a** (Twisted Fiber-Product 3-AP-Freeness) | 10 | `dda0e2ea7c579467b7a9dc14791c100e49e06ec6251bfaf6ff08bae49b4d14d0` | `84f08222f98e0b21a1c97815373121071e418c365922a05ffb9e7cca0a2de02b` |
| `VdWTheory/BernoulliBarrier.lean` | **T2** (Bernoulli PSD Barrier & Exact SA2 Violation) | 14 | `2423af68b8e543763ee02b13637ce7448f43ff1555f25c3be89ea96156ae7d93` | `27155a954a5d4577f586ef51dc8d800eb6bceaced5f9597844f4d655bd316de4` |
| `VdWTheory/SA2PSDBarrier.lean` | **T2-EXT** (TRUE SA2 & TRUE SA2 + Lasserre-1 PSD Barrier) | 18 | `db0e89365a13d29a76f3391eca960a066caca4dfb1a458c25de09dba84fcf2b7` | `c0b474b67ad39d28ade65cbab62a8587ff07ad378dc94c6133316553af135d09` |

---

## 3. Palomar Registry & Zenodo Contract Verification

All hard mechanical checks enforced by `PalomarRegistry/PalomarSubmission` (`e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`) were verified locally:

- **Universal `module` Header**: 18/18 `.lean` files start with `module` (zero `/-!` docstrings before `module`), all ≤ 825 lines (far below the 10,000-line cap), pure LF (`\n`) UTF-8.
- **`Challenge.lean` Trust Surface**: 73 lines (≤ 300-line warning threshold), imports ONLY 5 canonical Mathlib modules (`Mathlib.Algebra.Module.NatInt`, `Mathlib.Data.ENat.Lattice`, `Mathlib.Data.Set.Card`, `Mathlib.Order.ConditionallyCompleteLattice.Basic`, `Mathlib.Order.Lattice.Nat`); zero local imports.
- **Definition & Signature Parity (`comparator.json`)**: `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Green14.mixedMonoAPGuaranteeSet`, and `Green14.W` are **byte-identical** between `Challenge.lean` and `VdWLowerBounds/Definitions.lean` (with identical ambient scope); `definition_names: []`, no `external_kernels`, `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`.
- **Zero Forbidden Constructs**: Static scan confirmed zero occurrences of `sorry` (outside `Challenge.lean`), `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `implemented_by`, `@[extern]`, or `partial def`.
- **Repo Hygiene**: Zero `.olean`/`.ilean`/`.o`/`.trace` files outside `.lake/`; exact verbatim Apache-2.0 `LICENSE`; valid JSON in `comparator.json`, `.zenodo.json`, `lake-manifest.json`; verified against `PalomarSubmission@e6254aed82dfc3bace3b4a7109c2c29a1cca56e8` rules.
- **Human Attribution**: `formalization.yaml` (`project.authors`, `project.responsible_maintainers`, `sources[0].authors`) and `.zenodo.json` (`creators`) are populated with human maintainer `Helton091` (zero AI entries in author/maintainer fields).

### Packaging & Reproducibility File Manifest

| File | Bytes | SHA-256 (LF UTF-8) |
|---|---:|---|
| `lean-toolchain` | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | 487 | `fcde425da7357e483d03109ec08e415cd3263361ecf7c723bccbd30d140e6b18` |
| `lake-manifest.json` | 3147 | `f96e05a2c9da14d5e05e7d1eb198f6764e8d8c2f199da710a77c875355e0a9ff` |
| `formalization.yaml` | 8995 | `5a77cdc63c2ac6c79f6873a7fc8545029ffa9fd06129b974a3aecac36ec2d2bc` |
| `comparator.json` | 357 | `d1bea5f3e7a2eaaf3bce7d63953e7c856b3b5a10b0113a1accc4f4016a1bae94` |
| `.zenodo.json` | 1805 | `3eb7e921930a8e3f74d48e2e380876c33b13d33285c177c69b6d9af6c6a2c28e` |
| `LICENSE` | 11357 | `b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1` |
| `.gitignore` | 98 | `43df06886f151135223b73a2337f4205fd2adfec240779628cd09d98e5c4f6bb` |
| `reproduce/verify_witnesses.py` | 7652 | `930973511367c5aad04fd4a12762ca87181161e7c5b04c98a19245855a2d8eee` |
| `reproduce/SHA256SUMS.txt` | 430 | `fcc0c112e5c7d2f6e03da81d61007853c65459b110400898e684555c3f8dbb35` |

---

## 4. Verbatim `#print axioms` Log (`Audit.lean`, `exit 0`, 74/74 Theorems)

Every single audited declaration depends exclusively on a subset of `[propext, Classical.choice, Quot.sound]`:

```text
'Green14.W_3_46_gt_1683' depends on axioms: [propext, Classical.choice, Quot.sound]
'Green14.W_3_47_gt_1725' depends on axioms: [propext, Classical.choice, Quot.sound]
'Green14.W_3_48_gt_1761' depends on axioms: [propext, Classical.choice, Quot.sound]
'Green14.W_3_49_gt_1801' depends on axioms: [propext, Classical.choice, Quot.sound]
'Green14.W_3_50_gt_1843' depends on axioms: [propext, Classical.choice, Quot.sound]
'MixedVdWResults.world_records_W_3_46_to_50' depends on axioms: [propext, Classical.choice, Quot.sound]
'VdWLowerBounds.good_iff_isVanDerWaerdenForcing' depends on axioms: [propext, Classical.choice, Quot.sound]
'VdWLowerBounds.not_isVanDerWaerdenForcing_iff_existsAvoidColoring' depends on axioms: [propext, Classical.choice, Quot.sound]
'VdWLowerBounds.mem_mixedMonoAPGuaranteeSet_iff_isVanDerWaerdenForcing' depends on axioms: [propext, Classical.choice, Quot.sound]
'VdWLowerBounds.mixedMonoAPGuaranteeSet_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'VdWLowerBounds.W_gt_of_bitmask' depends on axioms: [propext, Classical.choice, Quot.sound]
'VdWLowerBounds.existsAvoidColoring_3_46_1683' depends on axioms: [propext, Classical.choice, Quot.sound]
'VdWLowerBounds.existsAvoidColoring_3_47_1725' depends on axioms: [propext, Classical.choice, Quot.sound]
'VdWLowerBounds.existsAvoidColoring_3_48_1761' depends on axioms: [propext, Classical.choice, Quot.sound]
'VdWLowerBounds.existsAvoidColoring_3_49_1801' depends on axioms: [propext, Classical.choice, Quot.sound]
'VdWLowerBounds.existsAvoidColoring_3_50_1843' depends on axioms: [propext, Classical.choice, Quot.sound]
'VdWLowerBounds.not_good_3_46_1683' depends on axioms: [propext, Classical.choice, Quot.sound]
'VdWLowerBounds.not_good_3_47_1725' depends on axioms: [propext, Classical.choice, Quot.sound]
'VdWLowerBounds.not_good_3_48_1761' depends on axioms: [propext, Classical.choice, Quot.sound]
'VdWLowerBounds.not_good_3_49_1801' depends on axioms: [propext, Classical.choice, Quot.sound]
'VdWLowerBounds.not_good_3_50_1843' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirichletHittingGap.fourierSum_eq_real_freq' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirichletHittingGap.residue_count_ge_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirichletHittingGap.residue_count_ge_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirichletHittingGap.geom_orthogonality' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirichletHittingGap.fourierSum_norm_le_of_residue_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirichletHittingGap.card_ge_mul_div_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirichletHittingGap.card_ge_mul_div_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirichletHittingGap.dirichlet_hitting_spectral_gap_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirichletHittingGap.dirichlet_hitting_spectral_gap_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirichletHittingGap.dirichlet_hitting_spectral_gap_of_no_blue_AP' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirichletHittingGap.dirichlet_hitting_spectral_gap_sharp_example' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedFiberProduct.coprime_three_iff_not_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedFiberProduct.zmod3_avoid_one_ap3_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedFiberProduct.twistedFiberProduct_cyclicAP3Free' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedFiberProduct.twistedFiberProduct_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedFiberProduct.cyclicAP3Free_iff_periodic_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedFiberProduct.twistedFiberProduct_periodic_lift_no_ap3' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedFiberProduct.twistedFiberProduct_periodic_lift_no_ap3_in_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedFiberProduct.A0_mod37_card' depends on axioms: [propext, Quot.sound]
'TwistedFiberProduct.A0_mod37_cyclicAP3Free' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedFiberProduct.mod37_twistedFiberProduct_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'BernoulliBarrier.bernoulliMomentMatrix_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
'BernoulliBarrier.bernoulli_quadForm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'BernoulliBarrier.bernoulliMomentMatrix_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
'BernoulliBarrier.bernoulliX_sum_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'BernoulliBarrier.bernoulliX_hitting_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'BernoulliBarrier.bernoulliX_ap3_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'BernoulliBarrier.bernoulli_rlt_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'BernoulliBarrier.bernoulli_sa2_ap3_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'BernoulliBarrier.sa2_offDiag_pos_bernoulli' depends on axioms: [propext, Classical.choice, Quot.sound]
'BernoulliBarrier.sa2_offDiag_neg_bernoulli' depends on axioms: [propext, Classical.choice, Quot.sound]
'BernoulliBarrier.sa2_diag_pos_bernoulli' depends on axioms: [propext, Classical.choice, Quot.sound]
'BernoulliBarrier.sa2DiagNegCut_nonneg_of_binary' depends on axioms: [propext, Classical.choice, Quot.sound]
'BernoulliBarrier.sa2DiagNegCut_bernoulli' depends on axioms: [propext, Classical.choice, Quot.sound]
'BernoulliBarrier.sa2DiagNegCut_bernoulli_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2PSDBarrier.uniformMomentMatrix_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2PSDBarrier.uniform_quadForm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2PSDBarrier.sa2_objective_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2PSDBarrier.sa2_rlt_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2PSDBarrier.sa2_kAP_all_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2PSDBarrier.sa2_ap3_all_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2PSDBarrier.sa2_packing_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2PSDBarrier.sa2psd_objective_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2PSDBarrier.sa2psd_p_sub_q' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2PSDBarrier.sa2psd_schur_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2PSDBarrier.sa2psd_one_sub_p' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2PSDBarrier.sa2psd_quadForm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2PSDBarrier.sa2psd_momentMatrix_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2PSDBarrier.sa2psd_momentMatrix_nullvec' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2PSDBarrier.sa2psd_rlt_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2PSDBarrier.sa2psd_kAP_all_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2PSDBarrier.sa2psd_ap3_all_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA2PSDBarrier.sa2psd_packing_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Verbatim Independent Python 3 Witness Verification (`reproduce/verify_witnesses.py`, `exit 0`)

Command:
```powershell
python3 reproduce/verify_witnesses.py
```

```text
========================================================================================
Independent Mixed van der Waerden Lower-Bound Witness Verifier (Zero-Dependency Python 3)
========================================================================================
[PASS] W(3, 46) >= 1684 (N=1683, |R|=108, |B|=1575, red3AP=0, blue46AP=0)
       file=WITNESS_46_1683.txt  sha256=3a4de6ca76010b9b4f203275df78406ba94361eb25ee8f43673fee56a12b081d
       lean=MATCHED Cert_3_46_1683.lean (red_46_1683, 421 chars)
[PASS] W(3, 47) >= 1726 (N=1725, |R|=112, |B|=1613, red3AP=0, blue47AP=0)
       file=WITNESS_47_1725.txt  sha256=e1066758760c1b75530aee4592cddac3718b68b988d2f27bd10ca52c1aa27626
       lean=MATCHED Cert_3_47_1725.lean (red_47_1725, 434 chars)
[PASS] W(3, 48) >= 1762 (N=1761, |R|=118, |B|=1643, red3AP=0, blue48AP=0)
       file=WITNESS_48_1761.txt  sha256=9e5277cefa8f3b8504f6e5b587ca02f032c3725b1530187ff1da6b15f978e97d
       lean=MATCHED Cert_3_48_1761.lean (red_48_1761, 439 chars)
[PASS] W(3, 49) >= 1802 (N=1801, |R|=120, |B|=1681, red3AP=0, blue49AP=0)
       file=WITNESS_49_1801.txt  sha256=cddc3c0482c2685f52aac6bde59c4b8d75905b445d78ef0d5bab3877169b2fb0
       lean=MATCHED Cert_3_49_1801.lean (red_49_1801, 452 chars)
[PASS] W(3, 50) >= 1844 (N=1843, |R|=120, |B|=1723, red3AP=0, blue50AP=0)
       file=WITNESS_50_1843.txt  sha256=0350da92f3d1b0e459cd5c886b360281b75ddb9a00ce645a119208b38ea9cfae
       lean=MATCHED Cert_3_50_1843.lean (red_50_1843, 461 chars)
[PASS] SHA256SUMS.txt matches all 5 witness digests verbatim.
----------------------------------------------------------------------------------------
SUMMARY: ALL CHECKS PASSED (0 VIOLATIONS) in 0.148s
========================================================================================
```
