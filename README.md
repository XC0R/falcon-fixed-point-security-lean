# FalconPrecision

Kernel-checked security of fixed-point Falcon signing, with explicit constants.

A Lean 4 formalisation of the security argument of

> Daniel De Almeida Braga, Pierre-Alain Fouque, Bachir Lachguel, Thomas Prest,
> *Toward a Secure Fixed-Point Implementation of the Falcon Signature Scheme*, IACR ePrint 2026/1531
> (extended version of the CRYPTO 2026 paper, Advances in Cryptology – CRYPTO 2026, Lecture Notes in Computer
> Science, Springer, pp. 166–197, doi:10.1007/978-3-032-35377-1_6; lemma and theorem numbers below are the ePrint's).

The paper proves that fixed-point Falcon loses at most 2 bits of UF-CMA security, conditionally on error bounds for the
leaves `σ̄ᵢ` and the sampler centers `t̄` of the fixed-point signer, through Rényi-divergence lemmas whose error terms
are stated as `O(ϵ)`. This repository proves those lemmas and both main theorems in Lean for Falcon's leaf range, with
every `O(·)` replaced by an explicit constant and the main theorems in the form of a success-probability transfer for
one experiment ([Form of the security statements](#form-of-the-security-statements)), and instantiates them at the
Falcon-512 and Falcon-1024 parameters of the Falcon round-3 specification (v1.2). Falcon is being standardised by NIST
as FN-DSA (FIPS 206); as of 2026-12-05 no draft of FIPS 206 had been published, and NIST plans fixed-point signing
(64.64) and key generation (pqc-forum, 2026-09-28). Statements below about "the FIPS 206 draft" refer to the draft as
previewed by NIST in its FIPS 206 status talk (Perlner, 2025). The parameters used are those of the round-3
specification.

Release 0.2.0 (stage S7) adds, for Falcon-512, the fixed-point errors of the FFT and of the ffSampling centers, proved
from per-operation rounding bounds, and an execution model of signing in which the execution-level hypotheses `hN`
(SamplerZ calls) and `hS₂` (center errors summed along each execution) of Theorem 2 are proved
(`Falcon.falcon512_model`). Its reference world is exact signing on the stored tree, not exact Falcon; see [S7](#s7)
under Assumptions and limits.

Release 0.3.0 (stage S8) adds, for Falcon-512, the same model for the non-split scale-first Type 1 chain of ePrint
2026/2431 §3.1 at 64 fractional bits, and bounds the abort gap of that model: signing with the model's range checks
(F), and fixed-point signing without them (F′), are related to abort-free exact signing on the stored tree (X), with
an explicit `2⁻¹⁴⁰` per side. See [S8 results](#s8-results-falcon-512) and [S8](#s8) under Assumptions and limits.

Release 0.4.0 (hop B) adds, for Falcon-512, the step from the stored tree to the true tree: abort-free exact signing
on the stored tree (X) is related to exact Falcon signing (Y), ffSampling on the exact ffLDL⋆ tree of the basis
`B = [[g, −f], [G, −F]]`, and, composed with S8, check-free fixed-point signing (F′) is related to Y. The relation
between the two trees is a hypothesis on every key (`Close δ`); hop B formalises no model of key expansion (the
executable track below adds one, with a per-key check that implies `Close δ`). See
[Hop B results](#hop-b-results-falcon-512) and [Hop B](#hop-b) under Assumptions and limits.

Release 0.5.0 (executable track) adds, for Falcon-512, executable Lean definitions of fixed-point arithmetic at 64
fraction bits, key expansion with a per-key check, the signer, SamplerZ, encodings, HashToPoint and verification, each
parametric in the unpinned choices of the FN-DSA design space that it models, theorems relating them to the S8 model
and hop B, to the Falcon round-3 specification and to each other, and certified interval reference vectors for
signing attempts. Facts about concrete keys, KAT entries and inputs are computed by `#eval` and enter the theorems as
`Bool` premises; the code, scripts and recorded outputs to re-run them are in [evidence/](evidence/README.md) and
`scripts/`. See [Executable track](#executable-track-falcon-512-and-falcon-1024) and [LIMITS.md](LIMITS.md).

Release 0.6.0 adds Falcon-1024 (`n = 1024`): S8 and hop B at tree depth 10, and the executable track at Falcon-1024
(the per-key check, the signer with its integer ranges and words, SamplerZ at Falcon-1024's `σmin`, encodings and
verification against the round-3 Falcon-1024 KAT file, design-space equivalences and witnesses, and certified
interval reference vectors). The executable signer with the executable SamplerZ is composed with hop B at the 128-bit
type and at the λ = 256 level for at most `2²⁹` signing attempts (signing-oracle calls, restarts included), also on
keys passing the per-key check; the λ = 256 statement is meaningful only with SamplerZ shift rejection. See
[S8 at Falcon-1024](#s8-at-falcon-1024-tree-depth-10), [Hop B at Falcon-1024](#hop-b-at-falcon-1024-tree-depth-10)
and [LIMITS.md](LIMITS.md).

Release 0.7.0 adds, at Falcon-1024 and at Falcon-512, the executable signer with the executable SamplerZ (with shift
rejection) against exact Falcon signing for at most `K ≤ 2⁶⁴` signing attempts along every execution, at `λ″ = 256`
(`Q64.q64Final1024`) and `λ″ = 128` (`Q64.q64Final512`), for keys passing the per-key check of the executable track
(`Exec.check1024`, resp. `Exec.check`) and an extended per-key check (`Exec.check64`, `Exec.check64_512`) whose
soundness is proved. The statement (below) quantifies over the choices in the scope of 0.6.0's composed theorems with
shift rejection and `xn = 32` (`Q64.Scope1024`, resp. `Q64.Scope512`; their field `AdmN 10 C`, resp. `Adm C`, holds for
the evaluated choices by `#eval`, and from 0.7.1 for one concrete choice by kernel evaluation), 0.6.0's ideal worlds,
the key (`Q64.Key64`, resp. `Q64.Key64_512`), `1 ≤ T`, `K ≤ 2⁶⁴` signing attempts, a measurable event and the auxiliary
oracles; which keys pass the checks is shown only by running them on the round-3 KAT keys. The statements of 0.6.0 are
unchanged; their query bounds (at Falcon-1024 `2²⁹` for the composed theorems, `2³⁸` and `2⁵³` for hop B alone; at
Falcon-512 `2³⁰` to `2³⁹`) are those of their own theorems. See [Results at 2^64 signing
attempts](#results-at-264-signing-attempts-falcon-1024-and-falcon-512) and
[LIMITS.md](LIMITS.md#the-264-results-falcon-1024-and-falcon-512).

Release 0.7.1 changes no statement or proof of 0.7.0. It corrects wording found by a review of the public claims against
the Lean statements (README, LIMITS.md, docstrings in nine Lean files: the status of FIPS 206 after NIST's plan of
2026-09-28 for fixed-point signing, which keys the S7 and S8 models cover, attributions to ePrint 2026/2431 and
2026/1531, the scope of several rows, and the table condition of `Adm`/`AdmN`, now kernel-checked for ties to even) and
adds `test/ScopeKernel.lean`: one concrete choice in `Q64.Scope1024` and `Q64.Scope512` (`scope1024_cScope`,
`scope512_cScope`), its twiddle tables decided by kernel evaluation.

Release 0.8.0 changes no statement of 0.7.1 (in earlier modules it adds declarations and shortens two proofs; see
[Development](#development)). It adds, for the executable track, a theorem on the condition in NIST's FIPS 206 plan
(pqc-forum, 2026-09-28): "assuming we take the recommendations regarding key generation" of ePrint 2026/1531 (Table 5,
p. 42), "a 32.64 fixed-point format should yield equivalent KATs". Theorem B (`Exec.TheoremB`): at Falcon-512, and at
Falcon-1024 with γroot, a raw key whose exact quantities meet the "Yes" checks `‖F̂‖, ‖Ĝ‖ ≤ γF,G` (§8.4) and
`αhybrid ≤ γhybrid` (§8.5), Falcon's `αGPV ≤ 1.17` (spec v1.2 (3.28), stated over the FFT slots as in 2026/1531 eq. (6);
that the two agree, by Parseval, is not formalised) and `fG − gF = q` is signed bit-identically by the 32.64 and the
64.64 signer, for a scale-first signer whose key expansion runs at 64 fraction bits (`C.xn = 0`, NIST's format) with
ties-to-even or ties-away rounding (`C.x.rm`), every root and division mode, and tables passing `twOkN` and `twConjN`
(kernel-checked for ties to even). At Falcon-512 (`γhybrid = 4`, `γF,G = 3500`): `Exec.sign32_eq_sign64_B512` (the
signing attempt, sampler answers clamped to `⌊t̄⌋ ± 19`) and `Exec.signMsgZ_32_64_B512` (the signer with the executable
SamplerZ, on every message, salt source, hash and random-bit source). At Falcon-1024, at the thresholds of ePrint
2026/2431 §3.3 (`γhybrid² = 2¹⁹/q`, `γF,G = 7365`; ePrint 2026/1531 gives none for Falcon-1024), with the check
`‖g10/g00‖ ≤ γroot` (Suggested in 2026/1531 Table 5, §8.6) at 2026/2431's `γroot = 32`: `Exec.sign32_eq_sign64_BR1024`,
`Exec.signMsgZ_32_64_BR1024`; without it, only `(i + 64)`-bit words with `35 ≤ i ≤ 64` against 64.64
(`Exec.signX_word_eq_64_B1024`, `Exec.signMsgZ_word_eq_64_B1024`), which is not a proof that the 32.64 and 64.64 outputs
differ. No key is proved to satisfy the premises: key generation (its rejection sampling and its fixed-point computation
of the checks) is not modelled. The LTYZ25 sampler tweak, a "Yes" item of 2026/1531 Table 5 (§8.1), is not modelled: the
signer forms use round-3 SamplerZ. See [Signer](#signer), [Design-space pairs](#design-space-pairs) and
[LIMITS.md](LIMITS.md#theorem-b).
The other pieces of 0.8.0. At scale-first with the tables, `checkRange` at `W = 19` follows from the per-key check
(Falcon-512 every `i ≥ 29`, Falcon-1024 every `i ≥ 31`; `Exec.RangeOfCheck`, `Exec.RangeOfCheck1024`), so 32.64 = 64.64
and the composed security theorems on words (`Exec.WordHopOfCheck`) need no `checkRange` premise. Over general check
thresholds with `σlo ≥ 0` and `Λq ≥ 0` that satisfy explicit side conditions (`SideP`), 32.64 = 64.64 follows from the
check, the tables and scale-first (`Exec.SignRangeP`), and from the parts of the check that the proof uses
(`Exec.SignCore`). At the thresholds of ePrint 2026/1531's "Yes" checks (`Exec.RangeOfCheckYes`) it holds at Falcon-512,
and at Falcon-1024 with 2026/2431's `γroot = 32`; without `γroot`, Falcon-1024 is covered only for `(i + 64)`-bit words
with `35 ≤ i ≤ 64` against 64.64, which is not a proof that the 32.64 and 64.64 outputs differ. Lemma 8 of ePrint
2026/1531 ((16) at every non-root factor; (15) at the root and at the leaves, not as a statement at the inner diagonals)
and the leaf range from `αGPV` are proved on the exact tree of a raw key with `fG − gF = q` and `αhybrid ≤ α`, resp.
`αGPV ≤ α`, `0 < α` (`Errors.LDLHybrid`, `Exec.HybridTree`); at Falcon-512 the lower end of that range at `αGPV = 1.17`,
`σ512/(1.17·√q)`, is below `σmin` (`Exec.gpv512_sigmaMin_gap`). For a raw key with `fG − gF = q`, the "Yes" checks and a
root factor bound, and tables `twOkN`, the stored key tree at 64 fraction bits is within explicit bounds of the exact
tree (`Exec.ExpandErr`, `Exec.ExpandErrTree`). The stored tree is exactly conjugate-symmetric for ties-to-even and
ties-away rounding, given conjugate-symmetric tables (`twConjN`) and, in direct division, nonzero divisors
(`Exec.StoreReal`). The root factor bound of ePrint 2026/1531 eq. (40) is proved from `fG − gF = q` and the "Yes" checks
(`Exec.RootBound`).

Scope: the theorems are proved for leaf standard deviations in `[1.277, 2]` (both Falcon parameter sets have
`σmin ≥ 1.2778`, `σmax = 1.8205`), with explicit conditions in place of the paper's smoothing-parameter hypotheses
(`σmin ≥ √(1+3αΔσ)·ηϵ(Z)`, `αΔσ ≤ 1/8`); leaf errors enter as `|1/σ̄ᵢ² − 1/σᵢ²|` (the instances convert from the
relative error `|σ̄ᵢ/σᵢ − 1|`). Lemma 4 holds for every `σ` with `T(σ) < 1`; the constant of Lemma 5 is made
explicit on the Falcon leaf range.

The development is a library on top of [VCVio](https://github.com/Verified-zkEVM/VCVio) (oracle computations, measure
semantics, Rényi divergence, discrete Gaussians) and [Mathlib](https://github.com/leanprover-community/mathlib4).

## Main results

Names are relative to the root namespace `FalconPrecision`.

| Lean | Paper | Statement |
|---|---|---|
| `RenyiShift.renyiMGF_discreteGaussian_shift` | eq. (52), App. B.2 | exact Rényi MGF of two discrete Gaussians with shifted centers |
| `ThetaTail.discreteGaussianSum_eq_fourier`, `discreteGaussianSum_mem` | (replaces smoothing-parameter arguments) | Poisson summation; `ρσ(Z−u) ∈ σ√(2π)(1 ± T(σ))` with an explicit theta tail `T` |
| `Lemma4.renyiDiv_shift_le` | Lemma 4 | for `a > 1`, `T(σ) < 1`: `Rₐ(D_{σ,c+δ} ‖ D_{σ,c}) ≤ exp(aδ²/(2σ²) + a(a+1)δ²M(σ)/(2(a−1)))` |
| `NumTail.falcon_tail` | — | `σ ≥ 1.277 ⇒ T(σ) < 1, M(σ) ≤ 2⁻³⁰` |
| `RenyiScale.renyiMGF_discreteGaussian_scale` | eq. (55) | exact Rényi MGF of two discrete Gaussians of different widths |
| `Lemma5.renyiDiv_scale_le`, `NumK.renyiDiv_scale_le_falcon` | Lemma 5 | `Rₐ(D_{σ₂,c} ‖ D_{σ₁,c}) ≤ exp(a(a+1)(τ₂−τ₁)²K/(2(a−1)))`, `τ = 1/σ²`, `K` a bound on `ψ''`; `K = (1/2 + 2⁻¹⁹)/τlo²` on the Falcon leaf range |
| `RenyiHybrid.renyiMGF_simulateQ_le`, `RenyiPath.lemma14` | Lemma 14 ([HPRR20, Lemma 11]) | adaptive Rényi hybrid over the queries of an `OracleComp` (uniform per-query bound); per-query `R_{2λ−1} ≤ 1 + 1/(4n)` gives the 1-bit transfer |
| `RenyiPath.renyiMGF_simulateQ_le_path` | Lemma 16 | chain rule along executions (path-budget form) |
| `RenyiPath.lemma15` | Lemma 15 | probability preservation from a joint bound, with a parameter `T ≥ 1` |
| `FalconGame.theorem1` | Theorem 1 | worst-case errors: fixed-point Falcon loses at most 2 bits |
| `FalconGame.theorem2` | Theorem 2 | errors summed along each execution (the RMSE form) |
| `Falcon.falcon512`, `Falcon.falcon1024` | Theorem 1, sufficient budgets chosen here | every `3 ≤ λ ≤ 128` (resp. `256`), exact leaves in `[1.2778, 1.8205]`: per call `\|σ̄/σ − 1\| ≤ 2⁻⁴⁷` and `\|t̄ − t\| ≤ 2⁻⁴³` (resp. `2⁻⁴⁴`), at most `2⁷⁵` (resp. `2⁷⁶`) SamplerZ calls along every execution (`2n·Qs·(1+c)`, `Qs = 2⁶⁴`) |
| `Falcon.falcon512_rmse` | Theorem 2 at the paper's §5 operating point | every `3 ≤ λ ≤ 128`, exact leaves in `[1.2778, 1.8205]`: per call `\|σ̄/σ − 1\| ≤ 2⁻⁴⁷`, at most `2⁷¹` SamplerZ calls (`2n·Qs·(1+c)`, `Qs = 2⁶⁰`, `c < 1`), `Σ(t̄ − t)² ≤ 2⁻⁹` along every execution |
| `FalconWitness.worlds_exist`, `test/EndToEnd.lean` | — | the sampler hypotheses are satisfiable; `falcon512` applied to a concrete experiment with a SamplerZ call |

The budgets of `falcon512`/`falcon1024` are sufficient conditions, not properties of any implementation: the paper's
measured center RMSE (`2⁻³⁹·⁵`, §7.5) does not meet the worst-case `2⁻⁴³`. `2⁻⁹` in `falcon512_rmse` is the sum the
measured RMSE gives over `2n·Qs = 2⁷⁰` calls (no restarts).

### S7 results (Falcon-512)

`ρ : Arith` is a fixed-point arithmetic: one function per operation, each within its error bound at the output ulp
(`p = 63`, §7.1-7.2). F and E are the worlds of [Form of the S7 statement](#form-of-the-s7-statement).

| Lean | Paper | Statement |
|---|---|---|
| `Falcon.falcon512_model` | Theorem 2, λ = 128 | F ⇒ E for `K ≤ 2³⁸` `sign1` calls; `hN`, `hS₂` proved |
| `Falcon.falcon512_proved` | Theorem 2, λ = 128 | per call `\|σ̄/σ − 1\| ≤ 2⁻⁴²`; `hN` (`2⁵¹`), `hS₂` (`2⁻⁹`) assumed |
| `Falcon.centers_budget` | — | `2³⁸·(49·3.65·2⁻³² + 135700·2⁻⁴²)² ≤ 2⁻⁹` |
| `Errors.FFSamp.input_err` | §7.3, Table 4 | `(t̂0, t̂1) = (−FFT(c/q)⊙F̂, FFT(c/q)⊙f̂)`, `\|cᵢ\| < q`: ℓ2 error `≤ 3.65·2⁻³²` |
| `Errors.FFSamp.falcon512_centers` | Alg. 8, Table 4 | budgets (assumed) ⇒ `√Σ(t̄ − t)² ≤ 49·‖δt̂‖₂ + 135700·2⁻⁴²` |
| `Errors.FFSamp.ffs_pathS`, `ffs_pathN` | Alg. 8 | along every execution of the model `ffs` (budgets derived, not assumed): `Σ(t̄ − t)² ≤ (Ā_L·e + C̄_L)²` for input ℓ2 error `≤ e` when `L ≤ 9` and `Ā_L·e + C̄_L ≤ 2⁻¹⁰`; `≤ 2^(L+1)` SamplerZ calls |
| `Errors.FFSamp.Uses.pathS`, `Uses.pathN` | — | `K` calls of `sign1`: `K·(49·3.65·2⁻³² + 135700·2⁻⁴²)²`, `1024·K` |
| `Errors.LDL.falcon512_leaf` | Lemma 8, §7.3 item 3 | given `hroot`, `hstep`, `hs`: leaves `\|σ̄ᵢ/σᵢ − 1\| ≤ 2⁻⁴²` |
| `Errors.HopB.ffldl_child_hybrid` | 2026/1531 Lemma 8, interval form, p. 23 | `D` real with values in `[lo, hi]`, `0 < lo`: the child tree of `ffldl` built from the split of `D` has every factor `≤ (hi − lo)/(hi + lo)` and every leaf `σ/√d`, `d ∈ [lo, hi]` |
| `Errors.HopB.ffldl_child_mean` | towards 2026/1531 Lemma 6, proof, p. 18 (the mean induction is not in the paper) | `D` real with positive values: every leaf of that child tree is `σ/√d` with `d` between the harmonic and the arithmetic mean of `D` (`hmRe D ≤ d ≤ amRe D`) |
| `Errors.FFTRec.fft_rec_err` | §7.3 item 1 | recursive FFT error `E_{L+1} = (2 + δ)E_L + δ·2^L·A + r` |
| `RenyiPath.PathSum.bind`, `PathSumP.bind` | (Lemma 16 budgets) | path budgets add along `>>=` |
| `RenyiPath.BlockPath.pathSum` | (Lemma 16 budgets) | `K` blocks with path sum `≤ c` each give path sum `≤ K·c` |
| `Errors.Fixed.Rnd.arith` | §7.2 | rounding within `½` ulp at every operation is an `Arith` (`Arith` is inhabited) |

### S8 results (Falcon-512)

`ρ : Arith64 εq` is a Type 1 arithmetic at 64 fractional bits (every operation at ulp `2⁻⁶⁴`, twiddle tables within
`0.7072·2⁻⁶⁴`, the stored `1/q` within `εq`). `sign164 ρ k c` is the scale-first target `((−ĉ/q)⊙F̂, (ĉ/q)⊙f̂)`
with `ĉ = FFT(c)` from the integers `c`, then ffSampling with range checks `‖·‖ ≤ R64 − 1`, `R64 = 2²⁴`, on the
computed split inputs and odd merge inputs. `sign164G ρ (fun _ _ _ => True)` is the same computation with no checks.

| Lean | Statement |
|---|---|
| `Errors.FFSamp.input_err64`, `inp64_base`, `inp64_norm` | ℓ2 input error of ffSampling `≤ 3.3·2⁻³²` (`1/q` within `2⁻⁶⁵`), `≤ 0.54·2⁻³²` (`1/q` within `2⁻⁷⁸`) |
| `Falcon.falcon512_model64`, `falcon512_model64n` | F ⇒ E (E: exact stored-tree signing with the same aborts) for `K ≤ 2³⁸` (`εq = 2⁻⁶⁵`), `K ≤ 2³⁹` (`εq = 2⁻⁷⁸`) calls of `sign164`; `hN`, `hS₂` proved |
| `Errors.FFSamp.sign164_eq_margin` | while the checks pass, every checked computed value is within `1` of its exact value |
| `Errors.GaussTail.measure_abs_ge_le`, `kappa_falcon` | `P[\|z − c\| ≥ r] ≤ 2κ(σ)exp(−r²/(2σ²))` for `D_{Z,σ,c}` at any centre; `κ(σ) ≤ 1 + 2⁻³⁶` for `σ ≥ 1.277` |
| `Errors.AbortTV.etvDist_simulateQ_le_path` | total variation along executions `≤ c·S` for per-query bounds `c·w` and a path sum `≤ S` |
| `RenyiPath.etvDist_simulateQ_rewrite` | the same against a run whose answers are post-processed, the path sum taken along the post-processed run |
| `Errors.AbortExact.ffsG_clamp` | with every SamplerZ answer within `30` of its exact centre and a real stored tree, every checked exact value is `≤ 2²⁴ − 2`, so no check that passes there fires |
| `Errors.AbortExact.etvDist_E_X`, `eps_le` | `\|Pr_E[oa ∈ s] − Pr_X[ox ∈ s]\| ≤ 2·p(30)·1024K ≤ 2⁻¹⁴⁰` for `K ≤ 2³⁹` |
| `Errors.AbortExact.etvDist_F_F'`, `eps_leF` | `\|Pr_F[oa ∈ s] − Pr_F′[ox ∈ s]\| ≤ 2·p_F(29.9)·1024K ≤ 2⁻¹⁴⁰` for `K ≤ 2³⁹` with centre budget `K·(49e + 43700·2⁻⁴⁰)² ≤ 2⁻⁸` (both `εq` above) |
| `Falcon.falcon512_exact64`, `falcon512_exact64n` | `T·2⁻¹²⁶ < Pr_F[oa ∈ s] ⇒ T·2⁻¹²⁸ < Pr_X[ox ∈ s] + 2⁻¹⁴⁰` (`K ≤ 2³⁸`, resp. `2³⁹`) |
| `Falcon.falcon512_exact64'`, `falcon512_exact64n'` | `T·2⁻¹²⁶ + 2⁻¹⁴⁰ < Pr_F′[ox ∈ s] ⇒ T·2⁻¹²⁸ < Pr_X[ox ∈ s] + 2⁻¹⁴⁰` (`K ≤ 2³⁸`, resp. `2³⁹`) |
| `Errors.AbortExact.Swap.signLoopG` | a signing loop (spec Alg. 10 l. 4-11) and its abort-free version satisfy `Swap` |

`p(y) = 2(1 + 2⁻³⁶)exp(−y²/(2·1.825²))` and `p_F(y)` the same with `1.826`. The proved constant is `2⁻¹⁴⁰` on both
sides; the values, not proved, are about `2⁻¹⁴³·⁹` (E side) and `2⁻¹⁴²·⁴` (F side) at `K = 2³⁹`.

### Form of the S8 statements

- X runs `ox`, the experiment `oa` with each of its at most `K` calls of `sign164` replaced by
  `sign164G ρ (fun _ _ _ => True)` (`Swap`); its SamplerZ calls are answered by `D_{σ,t}`, so the computed centres
  they carry play no role. X, like every world, returns `⊥` for `c` with some `|c i| ≥ q`; HashToPoint outputs
  satisfy `|c i| < q`.
- F′ runs the same `ox`, answered by `D_{σ̄,t̄}`: fixed-point signing with no range checks.
- E side: clamping every SamplerZ answer of E to within `30` of its centre costs `p(30)` per query
  (`AbortTV.etvDist_implT_le`). Clamped answers keep every checked exact value in range (route B′: merges are `√2` times
  unitary, line 10 adds `ℓ̂⊙δ1`, deterministic part `≤ 512·3500`), so `sign164` and `sign164G ρ (fun _ _ _ => True)` are
  equal on clamped runs.
- F side: an answer of F is kept when it lies within `29.9` of the computed centre `t̄` and `(t̄ − t)² ≤ 2⁻⁸`, and is
  otherwise replaced by the rounded exact centre (`clampF`). Along every execution of `oa` the sum of `(t̄ − t)²` is
  `≤ 2⁻⁹` (`Uses64.pathS`), so no query with `(t̄ − t)² > 2⁻⁸` occurs, and the clamped answers lie within `30` of the
  exact centres.
- Hypotheses beyond those of `falcon512_model64(n)`: every stored tree is real (`FTreeP.Real`, carried by `Swap`);
  for `falcon512_exact64(n)'`, every auxiliary answer type is inhabited.

### S8 at Falcon-1024 (tree depth 10)

The ffSampling path budget, the check margins, the clamp lemma and the two total-variation bounds of S8 are stated for
any node bounds `Λ` and norm factors `N` satisfying `Errors.FFSamp.TreeBounds` and any depth (`Budget Λ Lr`); the
Falcon-512 theorems above are their instances, with the statements of 0.5.0. At Falcon-1024 (`n = 1024`, depth 10,
`σmin = 1.298280334`): stored trees `FTree1024` with `‖ℓ̂‖∞ ≤ 32.0001` at the root and `≤ 0.9990` below, keys `Key1024`
with `‖f̂‖∞ ≤ 256`, `‖F̂‖∞ ≤ 7365` (the thresholds `γroot = 32`, `γhybrid = √(2¹⁹/q) ≈ 6.53`, `γf,g = 256`,
`γF,G = 7365` of ePrint 2026/2431 §3.3, p. 8, tuple B, with `≤` where that paper uses `<`; the inner bound `0.9990` is
above `(γhybrid⁴ − 1)/(γhybrid⁴ + 1) = 0.99890…` at `γhybrid² = 2¹⁹/q`, the bound from Lemma 8 (16) of ePrint 2026/1531;
proved for the exact tree of a raw key with `fG − gF = q` and `αhybrid ≤ α`, `0 < α`, `α² ≤ 2¹⁹/q`
(`Exec.RawKey.trueTree_hybrid1024`: every non-root `‖ℓ̂‖ ≤ lam1024q j`; for the executable track's stored tree under
further premises, `Exec.storeC_ok1024`), not for `FTree1024`, which nothing ties to a key; no key is proved to satisfy
these premises), and range checks `‖·‖ ≤ R64_1024 − 1`, `R64_1024 = 2²⁷` (`sign164R R64_1024`).

| Lean | Statement |
|---|---|
| `Errors.FFSamp.ffs_pathSP`, `ffsU_eq_marginP`, `Errors.AbortExact.ffsG_clampP`, `etvDist_E_XP`, `etvDist_F_F'P` | the path budget, check margins, clamp lemma and the two total-variation bounds for any tree bounds, depth and clamp radius, and any pair of signing calls with the stated call counts and clamp equality |
| `Errors.FFSamp.ffs64_pathS1024`, `ffs64_pathN1024`, `coef64_1024` | one Type 1 ffSampling call at depth 10, input errors of ℓ2 norm `≤ e` with `76e + 1084900·2⁻⁴⁰ ≤ 2⁻¹⁰`: `Σ(t̄ − t)² ≤ (76e + 1084900·2⁻⁴⁰)²` along every execution, at most `2048` SamplerZ calls (`Ā₁₀ ≤ 76`, `C̄₁₀ ≤ 1084900·2⁻⁴⁰`) |
| `Errors.FFSamp.input_err64_1024`, `inp64_1024_base`, `inp64_1024_norm` | ℓ2 input error of ffSampling at Falcon-1024 `≤ 15.6·2⁻³²` (`1/q` within `2⁻⁶⁵`), `≤ 4.4·2⁻³²` (`1/q` within `2⁻⁷⁸`) |
| `Errors.FFSamp.Uses1024.pathS`, `Uses1024.pathN`, `centers_budget1024`, `centers_budget1024n` | `K` calls of `sign164R R64_1024`: `Σ(t̄ − t)² ≤ K·(76e + 1084900·2⁻⁴⁰)²` and `≤ 2048K` SamplerZ calls along every execution; `≤ 2⁻¹⁰` for `K ≤ 2²⁹` at either input bound |
| `Errors.AbortExact.sign1024_clamp`, `tables1024` | with every SamplerZ answer within `41` of its exact centre and a real stored tree, every checked exact value is `≤ 2²⁷ − 2`, so `sign164R R64_1024` equals its check-free version for an input bound `inp64_1024 εq ≤ e` with `76e + 1084900·2⁻⁴⁰ ≤ 2⁻¹⁰` |
| `Errors.AbortExact.etvDist_E_X1024`, `eps_le1024` | `\|Pr_E[oa ∈ s] − Pr_X[ox ∈ s]\| ≤ 2·p(y)·2048K` for every `K`, `1/2 ≤ y ≤ 41` and an input bound `inp64_1024 εq ≤ e` with `76e + 1084900·2⁻⁴⁰ ≤ 2⁻¹⁰`; `2·p(41)·2048K ≤ 2⁻²⁸⁰` for `K ≤ 2⁶⁴` |
| `Errors.AbortExact.etvDist_F_F'1024`, `eps_leF1024` | `\|Pr_F[oa ∈ s] − Pr_F′[ox ∈ s]\| ≤ 2·p_F(y)·2048K` for an input bound `inp64_1024 εq ≤ e` with `76e + 1084900·2⁻⁴⁰ ≤ 2⁻¹⁰`, `1/2 ≤ y ≤ 40.9` and `K·(76e + 1084900·2⁻⁴⁰)² ≤ 2⁻⁸` (`K ≤ 2³¹` at either input bound, a value); `2·p_F(40.9)·2048K ≤ 2⁻²⁸⁰` for `K ≤ 2⁶⁴` |

The clamp radii are `41` and `40.9` (Falcon-512: `30`, `29.9`): at `y = 30` the E term is about `2⁻¹⁵³` at
`K = 2²⁹` (a value, not proved), above `2⁻²⁵⁶`. At depth 10 the route B′ bounds on the checked exact values reach
about `9.04·10⁷` at `y = 41` (`6.80·10⁷` at `y = 30`; values, above `2²⁶`), so the range is `2²⁷`, not Falcon-512's
`2²⁴`; the twiddle term of the per-node budgets grows with the range, and the centre budget `2⁻¹⁰` holds for
`K ≤ 2²⁹` calls at either input bound (`2⁻⁹` would allow `2³⁰`, a value; Falcon-512: `2⁻⁹` for `K ≤ 2³⁸`, resp.
`2³⁹`). At Falcon-1024 Theorem 2 is instantiated at `λ = 128` (hop A, `falcon1024_exact64n'`) and `λ = 131` (hop
B, [Hop B at Falcon-1024](#hop-b-at-falcon-1024-tree-depth-10)), and at the `λ = 256` level at `λ = 256` (hop A,
`Errors.HopB.falcon1024_exact256'`) and `λ = 259` (hop B, `Errors.HopB.falcon1024_hopB259`), with `2⁶⁴` SamplerZ
calls and the centre budget `2⁻¹⁰`.

### Hop B results (Falcon-512)

The experiment `oe` makes auxiliary queries and signing-oracle queries on keys passing `KeyB.Good δ` (stored tree real,
`Close δ` to the true tree); `K` bounds its signing-oracle calls (one ffSampling call each, restarts included) along
every execution. X is abort-free exact signing on the stored tree (`runX` under `implE`, as in S8; `falcon512_hopB`
states X as `runB` under `implF`, the same distribution by `relabel_X`). Hop A is S8's step from F′ to X
(`falcon512_exact64n'`). Y is exact Falcon signing: ffSampling (Alg. 8) on `KeyB.trueTree`, the exact ffLDL⋆ (Alg. 5) of
`B·B⋆` with leaves `σ/√D` (`runT` under `implE`). F′ is check-free Type 1 signing on the stored tree (`runX` under
`implF`, as in S8). `Close δ`: `‖ℓ̂ − ℓ‖∞ ≤ δ L` at every node of depth `L + 1` (leaves at depth 0, the root at depth
9); at every leaf `|σ̄/σ − 1| ≤ 2⁻⁴²` and the true leaf in `[1.2778, 1.825]`. `s2B y δ` bounds the sum of squared centre
differences `(t̄ − t)²` of one signing call between the two trees when every SamplerZ answer lies within `y` of its true
centre. All four theorems take SamplerZ perfect in every world (`hE`, `hM`, `hF`) and every auxiliary answer type
countable; the last three take a Type 1 arithmetic `ρ : Arith64 (1/2⁷⁸)` and every auxiliary answer type inhabited (the
hypotheses of `falcon512_exact64n'`).

| Lean | Worlds | Statement | Tree error |
|---|---|---|---|
| `Errors.HopB.falcon512_hopB` | X ⇒ Y | `K ≤ 2³⁹`: `T·2⁻¹²⁹ + 2⁻¹⁴¹ < Pr_X[s] ⇒ T·2⁻¹³¹ < Pr_Y[s] + 2⁻¹⁴¹` | any `δ` with `K·s2B 30.5 δ ≤ 2⁻⁹` |
| `Errors.HopB.falcon512_fixed_vs_true` | F′ ⇒ Y (hop A, then hop B) | `K ≤ 2³⁹`: `T·2⁻¹²⁶ + 2⁻¹⁴⁰ < Pr_F′[s] ⇒ T·2⁻¹³¹ < Pr_Y[s] + 2⁻¹⁴¹` | any `δ` with `K·s2B 30.5 δ ≤ 2⁻⁹` |
| `Errors.HopB.falcon512_fixed_vs_true127` | F′ ⇒ Y | `K ≤ 2³⁹`: as `falcon512_fixed_vs_true` | assumed (`Close δ127`): `2⁻⁵⁸` at the root, `2⁻⁶³` below (`2³⁹·s2B 30.5 δ127 ≤ 2⁻⁹` proved) |
| `Errors.HopB.falcon512_fixed_vs_true63` | F′ ⇒ Y | `K ≤ 2³⁰`: as `falcon512_fixed_vs_true` | assumed (`Close δ63`): `0.8123·2⁻⁴⁰` at the root, `0.7072·2⁻⁴¹` below (`2³⁰·s2B 30.5 δ63 ≤ 2⁻⁹` proved) |

`Pr_W[s]` is the probability that `oe` run in world W lands in `s`; `T ≥ 1` is arbitrary. Hop B runs Theorem 2 at
`λ = 131` (at most `2⁴⁹` SamplerZ calls, `|1/σ̄² − 1/σ²| ≤ 2⁻⁴⁰` per call, squared centre differences `≤ 2⁻⁹`
along every execution) on a run whose SamplerZ answers are clamped to within `30.5` of the true centres; the clamp
costs `≤ 2⁻¹⁴¹` in X and in Y. Composed with hop A (`falcon512_exact64n'`), F′ against Y loses 5 bits (`2⁻¹²⁶` to
`2⁻¹³¹`). The values, not proved, are about `2⁻³⁶·⁵` (`2³⁹·s2B 30.5 δ127`) and `2⁻⁹·⁴⁹` (`2³⁰·s2B 30.5 δ63`).
The query bounds of this section are those of its theorems (model signers, every `KeyBP.Good` key, perfect
SamplerZ). For the executable signer in `Q64.Scope512` on `Q64.Key64_512` keys (passing `Exec.check` and
`Exec.check64_512`), `Q64.q64Final512` covers `K ≤ 2⁶⁴` signing attempts
([below](#results-at-264-signing-attempts-falcon-1024-and-falcon-512)).

`test/Axioms.lean` and `test/S7Axioms.lean` check with `#guard_msgs` that each theorem above
(`discreteGaussianSum_eq_fourier` through `discreteGaussianSum_mem`, which rewrites with it; the hop B theorems in
`test/S7Axioms.lean`) depends only on `propext`, `Classical.choice` and `Quot.sound`; `lake build Axioms` fails
otherwise.

### Hop B at Falcon-1024 (tree depth 10)

Hop B and the definitions it uses are stated at every size: keys `KeyBP` with the true tree `KeyBP.trueTree σ` at
the signing `σ`, the key condition `KeyBP.Good σ δ`, the worlds `runKP`, `runBP`, `runTP`, and the budgets
`gainAP Λ`, `devBP Λ`, `cBP Λ`, `s2BP Λ D` over node bounds `Λ` and depth `D`. The Falcon-512 theorems above keep
the statements of 0.5.0 and are proved from these; `gainA`, `devB`, `cB`, `s2B`, `GoodB`, `signB`, `signT`,
`signImpl` and `specS` are defined through them and equal those of 0.5.0 (`test/Compat050Defs.lean`), and
`KeyB.Good` is `KeyBP.Good σ512`, with the fields of 0.5.0. Theorem 2 on SamplerZ calls (`Errors.HopB.renyiP`) and
hop B (`Errors.HopB.hopBP`) are stated for every `3 ≤ λ ≤ 512` (the range of `Falcon.CallP.hleaf1023`, which is
stated for `2λ − 1 ≤ 1023`; `Falcon.CallP.hleaf`, for `2λ − 1 ≤ 511`, keeps its 0.5.0 statement), with the Rényi
certificates of `FalconGame.theorem2` as hypotheses. At Falcon-1024 (`σ = 168.388571447`, keys `KeyB1024`, the
stored trees and key bounds of [S8 at Falcon-1024](#s8-at-falcon-1024-tree-depth-10)) the theorems below use
Theorem 2 at `λ = 128` (hop A) and `λ = 131` (hop B) with the certificates of Falcon-512, and at the `λ = 256` level
`λ = 256` (hop A) and `λ = 259` (hop B) with `certs256`, `certs259` (`N = 2⁵¹`, `2⁶⁴` SamplerZ calls,
`S₂ = 2⁻¹⁰`); hop B clamps at `41.5` (Falcon-512: `30.5`).

| Lean | Worlds | Statement | Tree error |
|---|---|---|---|
| `Falcon.falcon1024_exact64n'` | F′ ⇒ X (hop A) | `K ≤ 2²⁹`: `T·2⁻¹²⁶ + 2⁻²⁸⁰ < Pr_F′[s] ⇒ T·2⁻¹²⁸ < Pr_X[s] + 2⁻²⁸⁰` | — |
| `Errors.HopB.falcon1024_hopB` | X ⇒ Y | `K ≤ 2³⁸`: `T·2⁻¹²⁹ + 2⁻²⁸¹ < Pr_X[s] ⇒ T·2⁻¹³¹ < Pr_Y[s] + 2⁻²⁸¹` | any `δ` with `K·s2B1024 41.5 δ ≤ 2⁻⁹` |
| `Errors.HopB.falcon1024_fixed_vs_true` | F′ ⇒ Y (hop A, then hop B) | `K ≤ 2²⁹`: `T·2⁻¹²⁶ + 2⁻²⁸⁰ < Pr_F′[s] ⇒ T·2⁻¹³¹ < Pr_Y[s] + 2⁻²⁸¹` | any `δ` with `K·s2B1024 41.5 δ ≤ 2⁻⁹` |
| `Errors.HopB.falcon1024_fixed_vs_true43` | F′ ⇒ Y | `K ≤ 2²⁹`: as `falcon1024_fixed_vs_true` | assumed (`Close δ43_1024`): `2⁻⁴³` at every node (`2²⁹·s2B1024 41.5 δ43_1024 ≤ 2⁻¹⁰` proved) |
| `Errors.HopB.falcon1024_fixed_vs_true127` | F′ ⇒ Y | `K ≤ 2²⁹`: as `falcon1024_fixed_vs_true` | assumed (`Close δ127_1024`): `2⁻⁵⁸` at the root, `2⁻⁶³` below (`2³⁸·s2B1024 41.5 δ127_1024 ≤ 2⁻¹⁰` proved) |
| `Errors.HopB.falcon1024_exact256'` | F′ ⇒ X (hop A, `λ = 256`) | `K ≤ 2²⁹`: `T·2⁻²⁵⁴ + 2⁻²⁸⁰ < Pr_F′[s] ⇒ T·2⁻²⁵⁶ < Pr_X[s] + 2⁻²⁸⁰` | — |
| `Errors.HopB.falcon1024_hopB259` | X ⇒ Y (`λ′ = 259`) | `K ≤ 2⁵³`: `T·2⁻²⁵⁷ + 2⁻²⁸¹ < Pr_X[s] ⇒ T·2⁻²⁵⁹ < Pr_Y[s] + 2⁻²⁸¹` | any `δ` with `K·s2B1024 41.5 δ ≤ 2⁻¹⁰` |
| `Errors.HopB.falcon1024_fixed_vs_true256` | F′ ⇒ Y (`λ = 256` level) | `K ≤ 2²⁹`: `T·2⁻²⁵⁴ + 2⁻²⁸⁰ < Pr_F′[s] ⇒ T·2⁻²⁵⁹ < Pr_Y[s] + 2⁻²⁸¹` | any `δ` with `K·s2B1024 41.5 δ ≤ 2⁻¹⁰` |
| `Errors.HopB.falcon1024_fixed_vs_true256_43` | F′ ⇒ Y | `K ≤ 2²⁹`: as `falcon1024_fixed_vs_true256` | as `falcon1024_fixed_vs_true43` |
| `Errors.HopB.falcon1024_fixed_vs_true256_127` | F′ ⇒ Y | `K ≤ 2²⁹`: as `falcon1024_fixed_vs_true256` | as `falcon1024_fixed_vs_true127` |

Hop A at Falcon-1024 composes `etvDist_F_F'1024` (`y = 40.9`), Theorem 2 at `λ = 128` (`Falcon.falcon512_proved_n64`, a
statement on SamplerZ calls only: `2048K ≤ 2⁶⁴` calls, the centre budget `2⁻¹⁰` of `centers_budget1024n`) and
`etvDist_E_X1024` (`y = 41`). `K ≤ 2²⁹` is hop A's cap (its centre budget); hop B alone allows `K ≤ 2³⁸` (`2048K ≤ 2⁴⁹`
SamplerZ calls of Theorem 2 at `λ = 131`). The clamp costs are `≤ 2⁻²⁸⁰` per side in hop A and `≤ 2⁻²⁸¹` in hop B
(`eps281`); F′ against Y loses 5 bits, as at Falcon-512. `s2B1024 41.5 δ` is bounded term by term (`gainA1024_le`,
`devB1024_le`, `s2B1024_le`) for a tree error `≤ 2⁻⁴⁰` below the root. For the uniform tree error `2⁻⁴³` the budget is
proved at `K = 2²⁹` (`s2B1024_43`); `2⁻⁴²` does not fit by the values, which are not proved: about `2⁻⁸·⁴⁵` for
`2²⁹·s2B1024 41.5` at a uniform `2⁻⁴²` (above `2⁻⁹`), `2⁻¹⁰·⁴⁵` for `2²⁹·s2B1024 41.5 δ43_1024` and `2⁻³²·⁸²` for
`2³⁸·s2B1024 41.5 δ127_1024`. The first five rows are statements of the type of Falcon-512's (`T·2⁻¹²⁶` in F′, `T·2⁻¹³¹`
in Y); the last five are at the `λ = 256` level (`T·2⁻²⁵⁴` in F′, `T·2⁻²⁵⁹` in Y, 5 bits as at Falcon-512), with both
hops at the centre budget `2⁻¹⁰` (at `2⁻⁹` the exponent of `h36` is `0.3048` at `λ = 256` and `0.3084` at `λ = 259`,
above `1/4`, so `h36` fails for every `N`; values). The composed theorems cover at most `2²⁹` signing attempts (Falcon's
`2⁶⁴`; hop B alone `2³⁸` at `λ = 131`, `2⁵³` at `λ = 259`); for the executable signer in `Q64.Scope1024` on `Q64.Key64`
keys (passing `Exec.check1024` and `Exec.check64`), `Q64.q64Final1024` covers `K ≤ 2⁶⁴` signing attempts
([below](#results-at-264-signing-attempts-falcon-1024-and-falcon-512)). `Close δ` is a hypothesis here; the executable
track's per-key check `Exec.check1024` is proved to give `KeyBP.Good σ1024 δ` for every key that passes it
(`Exec.check1024_sound`, [below](#arithmetic-and-key-expansion)), and no key is proved to pass it (the hop B theorems
quantify over keys in `GoodKey1024`, with `KeyBP.Good σ1024 δ`; if there were none, they would hold vacuously; that
round-3 KAT keys pass the check, which gives it, rests on the KAT runs, by `#eval`).

`test/ErrorsFalcon1024.lean` checks with `#guard_msgs` that each theorem of this section and the depth-generic
theorems it instantiates depend only on `propext`, `Classical.choice` and `Quot.sound`.

### Form of the security statements

The UF-CMA experiment is one computation `oa : OracleComp (spec aux Q) α`. Auxiliary oracles `aux` carry all
randomness other than the sampler (key generation, adversary coins, salts, hashing) and are answered identically in
the three worlds; each SamplerZ call carries the exact and fixed-point leaf and center computed by `oa` from its
history. The worlds answer SamplerZ by `D_{σ,t}` (exact), `D_{σ̄,t}` (intermediate) and `D_{σ̄,t̄}` (fixed point).
The conclusion, for every parameter `T ≥ 1`, is `T·2^{−(λ−2)} < Pr_fixed[win] ⇒ T·2^{−λ} < Pr_exact[win]`; read with
`T` the adversary's running time it is the bit-security statement `log₂(T/ε)`, but no cost model ties `T` to `oa`.

### Form of the S7 statement

`Falcon.falcon512_model` instantiates the experiment above with a model of standard signing at Falcon-512.
`sign1 ρ k c` computes `t̂ = (−FFT(c/q)⊙F̂, FFT(c/q)⊙f̂)` (spec Alg. 10 l. 3, with `c/q` before the FFT; tag 9 by §7.3
item 1) and runs ffSampling (`ffs`, Alg. 8) on the
stored tree of the key `k`, in exact and in fixed-point arithmetic side by side; each leaf issues SamplerZ calls that
carry the stored leaf `σ̄` and the exact and computed centers `t`, `t̄`. `Uses ρ K oa`: along every execution, `oa`
calls `sign1` at most `K` times (restarts included) and otherwise makes only auxiliary queries.

- World F: fixed-point signing with any arithmetic `ρ : Arith` meeting the per-operation bounds (complex product `√2·u`,
  halving `√2·u/2`, retag `u/2`, `c/q` at tag 0 within `2⁻⁶⁴`, twiddle tables within `0.7072·2⁻⁶³`). SamplerZ is called
  at the computed centers `t̄`, and signing returns `⊥` when a computed split input `t̄1`, `t̄0'` or odd merge input
  `ẑ1` leaves `‖·‖ ≤ 2²¹ − 1`. A signer is F when its operations form an `Arith`, follow `sign1`'s order of operations
  (`c/q` at tag 0, the FFTs of `c/q`, `F`, `f` by the merge recursion at tags 9, 12, 8, the products at tag 21, then
  `ffs`) with the same result for the same output ulp and operands at every call site, return `⊥` exactly on these
  checks, overflow no other register and obtain the integers `z` exactly. Like every world, F returns `⊥` for `c` with
  some `|cᵢ| ≥ q`; HashToPoint outputs satisfy `|cᵢ| < q`.
- World E: exact signing on the same stored tree, with the same aborts (the aborts are functions of the history,
  identical in the three worlds of Theorem 2).
- Result: `λ = 128`, `K ≤ 2³⁸` ffSampling calls (`sign1`, restarts included), every `T ≥ 1`:
  `T·2⁻¹²⁶ < Pr_F[s] ⇒ T·2⁻¹²⁸ < Pr_E[s]`. `hN` (`≤ 1024·K ≤ 2⁵¹` SamplerZ calls, `Uses.pathN`) and `hS₂`
  (`Σ(t̄ − t)² ≤ K·(49·3.65·2⁻³² + 135700·2⁻⁴²)² ≤ 2⁻⁹`, `Uses.pathS`, `centers_budget`) are proved from the model.
  The reference leaf is the stored leaf (`CallP.stored`), so the leaf error of Theorem 2 is `0`.
- Key: `Key` holds `f, F` with `‖FFT(f)‖∞ ≤ γf,g = 255` and `‖FFT(F)‖∞ ≤ γF,G = 3500` (exact FFTs), checks of the
  paper's modified NTRUGen (Alg. 2 l. 7, 13; §8.3-8.4). Keygen runs them in fixed point, so they hold up to
  keygen's rounding (not formalised).
- Tree: `FTree` holds every stored leaf in `[1.277833697, 1.8205]` (leaf range check, as in the FIPS 206 draft) and
  `‖ℓ̂‖∞ ≤ 24.0001` at the root, `≤ 0.9923` below. The `ℓ̂` check is added by the model; it is in neither Falcon round 3
  nor the FIPS 206 draft. The root bound corresponds to `γroot = 24` (Alg. 2 l. 14-15, Lemma 7 (12)), the inner one to
  `γhybrid = 4` (Alg. 2 l. 8) through Lemma 8 (16), proved on the exact tree of a raw key with `fG − gF = q` and
  `αhybrid ≤ 4` (`Exec.RawKey.trueTree_hybrid4`: every non-root `‖ℓ̂‖ ≤ lam512q j`; `Exec.hybrid4_le_lam512q`:
  `(4⁴ − 1)/(4⁴ + 1) = 255/257 ≤ 0.9923`); no key is proved to satisfy the premises. Nothing ties the tree to the key
  `f, F`.

### Explicit constants compared with the paper

- Lemma 4: main term `aδ²/(2σ²)` (paper: `a(a+1)δ²/(2(a−1)σ²)`), error `a(a+1)δ²M(σ)/(2(a−1))` with
  `M(σ) ≤ 2⁻³⁰` at Falcon's leaves (paper: `(1 + O(ϵ))`).
- Lemma 5: `ln Rₐ ≤ a(a+1)(τ₂−τ₁)²K/(2(a−1))` with `K ≈ 1/(2τlo²)`, `τlo` the smallest `τ` on the segment
  (paper: `3aδ²/(4(1−aδ)²)·(1 + O(ϵσ₁⁴))`). With one global `τlo = 0.3`, as in the instances, the relative-error
  form reaches about `4.2·aΔσ²` near `σmin`, above the paper's `3aΔσ²`.
- The smoothing parameter `ηϵ(Z)` is not used; the theta tails are bounded explicitly.

## Executable track (Falcon-512 and Falcon-1024)

Names are relative to `FalconPrecision`; the modules are `FalconPrecision/Exec/*.lean`, the tests `test/Exec*.lean`.
`Exec.Choices` lists the unpinned points that affect signing: key expansion (`x : XChoices`: the rounding `rm` of
every operation (`floor`, `halfEven`, `halfUp`, `halfAway`), the rounding `rc` of stored constants, `y/x` or `1/x·y`
(`dm`), the root by direct expansion or the NTRU identity (`root`); `xn` extra key-expansion fraction bits), the
target order (scale-first `((−ĉ/q)⊙F̂, (ĉ/q)⊙f̂)` or multiply-first, ePrint 2026/2431 §3.1), the stored `1/q` (77 or
64 fraction bits), the integer budget (`word`: unbounded `Int`, or every operation result reduced to an
`(i + 64)`-bit two's-complement word; 32.64 and 64.64 at `i = 32`, `64`), S8's range checks (`rchk`), salt per
attempt or reused, the restart cap, the norm bounds and the SamplerZ choices. `Exec.signX C samp T k c` is one
signing attempt (ffSampling on the stored tree `T` with SamplerZ `samp`, `⊥` unless `|c i| < q`); `Exec.signMsgX`
is the signer (restart loop, salt, norm check), which outputs `s` (Compress is not modelled).

The track does not model binary64 (floating-point) signers, operation orders other than those of `Choices`, the PRNG or
Falcon-1024 (apart from the encodings, verification, the per-key check `Exec.check1024`, the refinement of S8's model
signer by the attempt `signX` with its hop-B theorems, `Exec.signX_refines1024` and `Exec.falcon1024_exec_vs_true(256)`,
the integer ranges and words of the attempt, `Exec.signX_word1024`, `Exec.sign32_eq_sign64_1024` and
`Exec.leafX_im1024`, and the steps of the executable SamplerZ, `Exec.lawZ_close1024`, `Exec.samplerZ_mgf1024`,
`Exec.samplerZ_tv1024`, `Exec.sampler_hop1024`, `Exec.thresh_sampler1024` and `Exec.thresh_sampler1024_256`, and their
composition with the signer, `Exec.falcon1024_exec_sampler_vs_true(256)` and
`Exec.falcon1024_exec_word_sampler_vs_true(256)`, also on checked keys: the `_checked` versions,
`Exec.sampKey1024Equiv`; and the design-space equivalences and witnesses, `Exec.SignEquiv1024` and
`Exec.SignWitness1024`; and the reference vectors, `Exec.refVec_sound1024`, `Exec.refVec_word1024`,
`Exec.refVec_exact1024` and `Exec.signX_log1024`; and, from 0.7.0, the extended check `Exec.check64` and the `2⁶⁴`
results, [below](#results-at-264-signing-attempts-falcon-1024-and-falcon-512); and, from 0.8.0,
`Exec.checkRange_of_check1024` and its corollaries, the Falcon-1024 forms of `Exec.RangeOfCheckYes`,
`Exec.WordHopOfCheck`, `Exec.HybridTree`, `Exec.ExpandErrTree` and `Exec.RootBound`, and Theorem B, `Exec.TheoremB`),
and it is not a FIPS 206 implementation (FIPS 206 is unpublished as of 2026-12-05; the FN-DSA encoding instance is
provisional). Facts about concrete keys, KAT entries and inputs are computed by `#eval` (compiled code run by Lean's
interpreter) and are not checked by the kernel; the theorems take them as `Bool` premises (`check … = true`,
`checkRange … = true`, `entryOkB e = true`, `wit*B = true`, `wit*B1024 = true`, `refVecB … = some V`,
`refVecB1024 … = some V`, and `twOk rc = true`, `twOkN rc 10 = true` (directly or as fields of `Adm C`, `AdmN 10 C`);
from 0.7.1 the last two are also kernel-checked for ties to even, `test/ScopeKernel.lean`). At scale-first, `checkRange`
at `W = 19` follows from the check and the tables for `i ≥ 29` (Falcon-1024: `i ≥ 31`),
`Exec.checkRange_of_check(1024)`. Theorem B (`Exec.TheoremB`) takes no `#eval` result as a premise on the key: its key
premises are `ntruB k = true` (`fG − gF = q`) and statements on exact values; its table premises `twOkN`, `twConjN` are
kernel-checked for ties to even (`test/ScopeKernel.lean`, `test/ExecStoreReal.lean`). [LIMITS.md](LIMITS.md) lists what
each part does not prove and every `#eval` fact, with the command that re-runs it and its recorded output.

### Arithmetic and key expansion

`Exec.Fx f` is an integer `m` read as `m·2⁻ᶠ`, with no word size; fixed point at 64 fraction bits is `Fx 64`.
`e r = 1` for `floor`, `1/2` otherwise. `Exec.check P n δq k` runs key expansion in balls at `64 + n` fraction bits
on the raw key `k`, rounds every stored value once to 64 fraction bits (the centres are the stored tree `storeC`) and
decides: `‖FFT(f)‖∞ ≤ 255`, `‖FFT(F)‖∞ ≤ 3500`, the leaf and `ℓ̂` bounds of `FTree`, every stored `ℓ̂`
conjugate-symmetric, every stored factor ball of radius `≤ δq L`, every leaf ball inside `[1.2778, 1.825]` with
relative radius `≤ 2⁻⁴²`, and `fG − gF = q` in `ℤ[x]/(x⁵¹² + 1)`.

| Lean | Paper / spec | Statement |
|---|---|---|
| `Exec.RMode.rnd_err`, `Exec.Fx.mul_err`, `half_err`, `div_err`, `sqrt_err` | 2026/1531 §3.4 | `\|rnd r y − y\| ≤ e r`; the product, halving, quotient (divisor `≠ 0`) and square root, each rounded once, are within `e r/2ᶠ` of the exact value |
| `Exec.Fx.InRange.wrap` | 2026/1531 §3.4 | a value in `[−2^i, 2^i)` is unchanged by reduction to an `(i + 1 + f)`-bit two's-complement word |
| `Exec.RMode.arith64`, `arith64_mul`, `arith64_halve`, `arith64_divq` | — | for `r ≠ floor`, an `Arith64 (1/2⁷⁸)` (S8's Type 1 arithmetic, `1/q` at 77 fraction bits) whose product, halving and `·1/q` are the executable operations on values at 64 fraction bits |
| `Exec.check_sound` | — | `check P n δq k = true` ⇒ the key `toKeyB` built from `k`, with stored tree `storeC`, passes `KeyB.Good δ` (`δ L = δq L`): the stored tree is real and `Close δ` to the true tree `KeyB.trueTree` |
| `Exec.checkFast_eq` | — | `checkFast P n δq k = check P n δq k` (the array version used for the runs) |
| `Exec.falcon512_fixed_vs_true_checked` | — | `Errors.HopB.falcon512_fixed_vs_true` with `KeyB.Good δ` replaced by `check P n δq k = true` on every raw signing key (and its other hypotheses: `K ≤ 2³⁹` signing-oracle calls along every execution, `K·s2B 30.5 δ ≤ 2⁻⁹`, SamplerZ perfect in every world, auxiliary queries answered identically, `T ≥ 1`, `s` measurable): `T·2⁻¹²⁶ + 2⁻¹⁴⁰ < Pr_F′[s] ⇒ T·2⁻¹³¹ < Pr_Y[s] + 2⁻¹⁴¹` |
| `Exec.s2B_falcon45`, `Exec.falcon512_fixed_vs_true45_checked` | — | `2³⁹·s2B 30.5 δ45 ≤ 2⁻⁹` for `δ45 = 2⁻⁴⁵` at every level; the checked theorem at `δ45q` with that condition proved |
| `Exec.falcon512_fixed_vs_true127_checked` | — | the checked theorem at `δ127q` (`2⁻⁵⁸` at the root, `2⁻⁶³` below) |
| `Exec.check1024_sound` | — | `check1024 P n δq k = true` (`check` at `logn = 10` with the thresholds `256`, `7365`, stored leaves `≥ 1.298280334`, `lam1024`, leaf constant `σ1024`) ⇒ the key `toKeyB1024` built from `k`, with stored tree `storeC`, passes `KeyBP.Good σ1024 δ` (`δ L = δq L`); an instance of `Exec.check_soundP`, the same at every size `2^(L+1)` with the thresholds as parameters |
| `Exec.checkFast_eq1024` | — | `checkFast` at the `check1024` thresholds is `check1024` |
| `Exec.falcon1024_fixed_vs_true_checked`, `Exec.falcon1024_fixed_vs_true256_checked` | — | `Errors.HopB.falcon1024_fixed_vs_true` and `falcon1024_fixed_vs_true256` with `KeyBP.Good σ1024 δ` replaced by `check1024 P n δq k = true` on every raw signing key (their other hypotheses, among them `K ≤ 2²⁹` and `K·s2B1024 41.5 δ ≤ 2⁻⁹`, resp. `2⁻¹⁰`) |
| `Exec.falcon1024_fixed_vs_true43_checked`, `…127_checked`, `…256_43_checked`, `…256_127_checked` | — | the checked theorems at `δ43q_1024` and `δ127q_1024`, with the budget proved |
| `Exec.RawKey.hybridLe_iff`, `Exec.RawKey.d11_realIn` | 2026/1531 eq. (7); Lemma 8 (15) at the root | `ntruB`, `0 < α`: `HybridLe α` (αhybrid ≤ α per FFT slot) iff every `g00` is real in `[q/α², q·α²]`; then the root's `D11 = q²/g00` is too |
| `Exec.RawKey.trueTree_hybrid` | 2026/1531 Lemma 8 (15) at the leaves, (16), p. 23 | `ntruB`, `HybridLe α`, `0 < α`: below the root of the exact tree `k.trueTree σ` every `‖ℓ̂‖ ≤ (α⁴ − 1)/(α⁴ + 1)`, every leaf `σ/√d`, `d ∈ [q/α², q·α²]`; not the stored tree; no key is proved to satisfy the premises |
| `Exec.RawKey.trueTree_hybrid4`, `Exec.RawKey.trueTree_hybrid1024` | 2026/1531 Lemma 8 (16); Alg. 2 l. 8; 2026/2431 §3.3 | the same at `α = 4` (Falcon-512, every non-root `‖ℓ̂‖ ≤ lam512q j`) and at every `0 < α`, `α² ≤ 2¹⁹/q` (Falcon-1024, `≤ lam1024q j`) |
| `Exec.RawKey.trueTree_gpv`, `Exec.RawKey.trueTree_gpv_leafIn` | 2026/1531 eq. (6), Lemma 6, proof, p. 18 | `ntruB`, `GpvLe α` (αGPV ≤ α in the form of eq. (6) over the FFT slots), `0 < α`: below the root of the exact tree every leaf is `σ/√d`, `d ∈ [q/α², q·α²]`; so in `[a, b]` when `a²·α²·q ≤ σ²`, `α²·σ² ≤ b²·q` (`0 ≤ σ`, `0 ≤ b`) |
| `Exec.RawKey.trueTree_gpv1024`, `Exec.RawKey.trueTree_gpv512`, `Exec.RawKey.trueTree_gpv512_min` | spec Alg. 11 l. 2, Table 3.3 | `ntruB`, αGPV ≤ 1.17: the exact Falcon-1024 leaves lie in `[1.298280334, 1.8205]`, the exact Falcon-512 leaves in `[1.277833696, 1.8205]`, and in `[σmin, 1.8205]`, `σmin = 1.277833697`, when `α²·q·σmin² ≤ σ512²` |
| `Exec.gpv512_sigmaMin_gap`, `Exec.RawKey.trueTree_gpv512_gap`, `Exec.gpv512_gap_witness` | spec (2.13), Alg. 11 l. 2, Table 3.3 | `¬ (1.17²·q·σmin² ≤ σ512²)`; for a raw key with `ntruB` and `¬ GpvLe α` where `σ512² < α²·q·σmin²` (true at `α = 1.16999999993`), a first leaf of the exact Falcon-512 tree is `< σmin`; that such a key exists is not proved |
| `Exec.RawKey.root_le512`, `Exec.RawKey.root_le1024` | 2026/1531 eq. (40), §8.6, p. 43 | `ntruB`, `HybridLe 4` (resp. `α² ≤ 2¹⁹/q`, `HybridLe α`), `‖F̂‖, ‖Ĝ‖ ≤ 3500` (resp. `7365`): the root factor `‖g10/g00‖ ≤ 178.61` (resp. `613.71`); `Exec.RawKey.norm_g10_div_g00_le` at every `α > 0`, `BF` |
| `Exec.storeC_near512`, `Exec.storeC_near1024` | — | `ntruB`, `HybridLe 4` (resp. `α² ≤ 2¹⁹/q`, `HybridLe α`), `twOkN P.rc 9` (resp. `10`), `‖F̂‖, ‖Ĝ‖ ≤ 3500` (resp. `7365`), `‖g10/g00‖ ≤ 179` (resp. `614`), every rounding rule, division and root mode: the stored tree at 64 fraction bits (`storeC P 0 k`) has its root factor within `2·10⁻⁹` (resp. `2·10⁻⁸`), every other factor within `2·10⁻⁶` (resp. `7·10⁻⁵`) and every leaf within relative `2·10⁻⁶` (resp. `7·10⁻⁵`) of the exact tree; at every size under explicit error budgets: `Exec.expandC_near` |
| `Exec.storeC_ok512`, `Exec.storeC_ok1024` | — | the premises of `storeC_near512` (resp. `1024`) with a root bound `Λr ≤ 179` (resp. `614`) and `GpvLe (117/100)`: the stored tree satisfies the tree conditions `CTree.Ok σlo Λq` of the check at `σlo ≤ 1.2778·(1 − 2·10⁻⁶)` (resp. `1.2982·(1 − 7·10⁻⁵)`), below SamplerZ's `σmin`, and thresholds `Λq` above `255/257 + 2·10⁻⁶` (resp. `0.99898`) below the root and `Λr + 2·10⁻⁹` (resp. `Λr + 2·10⁻⁸`) at the root |
| `Exec.storeC_realB` | — | `P.rm` ties to even or ties away, tables `twConjN P.rc (64 + n) L`, and in direct division every divisor of the expansion nonzero (`expandDivB`): the stored tree `storeC P n k σq` is exactly conjugate-symmetric (`realB`), for every size, `n`, `σq` and raw key `k`; `Exec.expandDivB512`, `Exec.expandDivB1024` give `expandDivB` at `n = 0` under the premises of `storeC_near512` (resp. `1024`) |

By `#eval`, with `rm = rc` ties to even or ties up, `dm = direct`, `root = plain`: `checkFast` at `δ45q` with
`xn = 0` (fixed point at 64 fraction bits) is `true` for 92 of the 100 round-3 Falcon-512 KAT keys, the other 8
failing only `‖FFT(f)‖∞ ≤ 255`; at `δ127q` it is `true` for none at `xn = 0` and `xn = 16`, and for the same 92 at
`xn = 32`.

At Falcon-1024, with the same choices, `checkFast` at the `check1024` thresholds is `true` for 77 of the 100 round-3
Falcon-1024 KAT keys at `δ43q_1024` with `xn = 0` and at `δ127q_1024` with `xn = 32`; of the other 23, 22 fail only
`‖FFT(f)‖∞ ≤ 256` and key 60 only the stored-tree bounds (`okB`).

### Signer

`Exec.Adm C`: `rm ≠ floor`, `twOk rc` (the computed twiddle tables within `0.7072·2⁻⁶⁴`, decided), the scale-first
target, unbounded words, and range checks, if any, at `R ≥ 1`; every other field is free. `Exec.AdmN N C` is the same
with the tables decided at levels `< N` (`twOkN rc N`); `Adm C` gives `AdmN 9 C` (`Exec.Adm.toN`).
`Exec.arithXN N C h` takes the executable tables at levels `< N` and the exact `ζ`, `ζ̄/2` at levels `≥ N`;
`arithX C h = arithXN 9 C h.toN`. Falcon-1024 (depth 10) uses `N = 10`. `Exec.checkRange C i W k` is a computable
bound on every operation result of the attempt on `k` at budget `i`, for sampler answers within `W` of `⌊t̄⌋`. At
Falcon-1024 it is `checkRange C i W k σ1024q` (tables `twOkN rc 10`, stored tree `storeC … σ1024q`).

| Lean | Paper / spec | Statement |
|---|---|---|
| `Exec.signX_refines` | — | `Adm C`, `check C.x C.xn δq k = true`, a lawful monad, a world `impl` whose SamplerZ answer on `(σ̄, t̄)` is `samp σ̄ t̄`, every `c`: `simulateQ impl (sign164G (arithX C h) (chkOf C.rchk) (toKeyB … k hk).toKey c) = signX C samp (storeC C.x C.xn k) k c` |
| `Exec.falcon512_exec_vs_true` | — | `falcon512_fixed_vs_true_checked` with F′ replaced by the executable signer's world (`execImpl`), for `Adm C`, `C.rchk = none`, `1/q` at 77 fraction bits, and a sampler `samp` agreeing on grid values with a world distributed as `D_{σ̄,t̄}`; same hypotheses and thresholds |
| `Exec.signX_refines1024` | — | `AdmN 10 C`, `check1024 C.x C.xn δq k = true`, a lawful monad, a world `impl` whose SamplerZ answer on `(σ̄, t̄)` is `samp σ̄ t̄`, every `c`: `simulateQ impl (sign164G (arithXN 10 C h) (chkOf C.rchk) (toKeyB1024 … k hk).toKey c) = signX C samp (storeC C.x C.xn k σ1024q) k c`; an instance of `Exec.signX_refinesP` (every size `2^(L+1)`, tables cut at `L + 1`) |
| `Exec.falcon1024_exec_vs_true`, `Exec.falcon1024_exec_vs_true256` | — | `falcon1024_fixed_vs_true_checked`, `falcon1024_fixed_vs_true256_checked` with F′ replaced by the executable signer's world (`execImpl1024`), for `AdmN 10 C`, `C.rchk = none`, `1/q` at 77 fraction bits, and a sampler `samp` agreeing on grid values with a world distributed as `D_{σ̄,t̄}`; same hypotheses and thresholds |
| `Exec.falcon1024_exec_vs_true43`, `…127`, `…256_43`, `…256_127` | — | the same at `δ43q_1024` and `δ127q_1024`, with the budget proved |
| `Exec.signX_word` | 2026/1531 §3.4 | `1 ≤ i ≤ 64`, `check`, `checkRange C i W k = true`, sampler answers clamped to `⌊t̄⌋ ± W`, a lawful monad: the attempt on `(i + 64)`-bit words equals the attempt on unbounded `Int` |
| `Exec.sign32_eq_sign64` | — | `check`, `checkRange C i W k` at `i = 32` and `i = 64`, a lawful monad, sampler answers clamped to `⌊t̄⌋ ± W`: the 32.64 and 64.64 attempts are bit-identical |
| `Exec.leafX_im` | — | `i ≤ 64`, `check`, `checkRange C i W k`, `\|c j\| < q`, sampler answers within `W` of `⌊t̄⌋`: every leaf centre of the unbounded attempt has `\|Im t̄\| ≤ imE i` (`2^(i−1)·2⁻³²` for `i ≥ 1`, `2⁻³²` at `i = 0`) |
| `Exec.signX_word1024` | 2026/1531 §3.4 | `27 ≤ i ≤ 64`, `check1024`, `checkRange C i W k σ1024q = true`, sampler answers clamped to `⌊t̄⌋ ± W`, a lawful monad: the attempt on `(i + 64)`-bit words equals the attempt on unbounded `Int` (`k : RawKey 10`, stored tree `storeC … σ1024q`) |
| `Exec.sign32_eq_sign64_1024` | — | `check1024`, `checkRange C i W k σ1024q` at `i = 32` and `i = 64`, a lawful monad, sampler answers clamped to `⌊t̄⌋ ± W`: the 32.64 and 64.64 attempts at Falcon-1024 are bit-identical |
| `Exec.checkRange_of_check`, `Exec.checkRange_of_check1024` | — | scale-first, `check` (resp. `check1024`) at any `δq`, tables `twOk C.x.rc` (resp. `twOkN C.x.rc 10`): `checkRange C i 19 k` for every `i ≥ 29` (resp. `checkRange C i 19 k σ1024q`, every `i ≥ 31`); over the thresholds: `Exec.checkRange_of_checkP` |
| `Exec.sign32_eq_sign64_of_check`, `Exec.sign32_eq_sign64_1024_of_check` | 2026/1531 §7.4 | `sign32_eq_sign64` (resp. `sign32_eq_sign64_1024`) at `W = 19` with `check` (resp. `check1024`), the tables and scale-first in place of `check` and `checkRange` at `i = 32` and `64` |
| `Exec.sign32_eq_sign64_of_checkP` | 2026/1531 §7.4 | scale-first, `twOkN C.x.rc (L + 1)`, `L + 1 ≤ 10`, `check` at thresholds `fB, FB ≤ 2⁴⁰`, `σlo ≥ 0`, `Λq ≥ 0`, `SideP` at `i = 32` and `64`: the 32.64 and 64.64 attempts are bit-identical; `Exec.sign32_eq_sign64_of_core`: the same with `SignCore` (the parts of `check` the proof uses: the `f̂`, `F̂` bounds, `CTree.Ok`, `realB`) in place of `check` |
| `Exec.sign32_eq_sign64_yes512` | 2026/1531 Table 5, §8.3 item 2, eq. (40) | scale-first, `twOk C.x.rc`, `check … 444 3500 σlo lamY512q` (root `179`, below it `0.9923`), any `σlo ≥ 0`: 32.64 = 64.64 at Falcon-512 |
| `Exec.signX_word_eq_64_yes1024` | 2026/1531 Table 5; 2026/2431 §3.3 | scale-first, `twOkN C.x.rc 10`, `check … 725 7365 σlo lamY1024q σ1024q` (root `614`, below it `0.9990`), any `σlo ≥ 0`: the attempts on `(i + 64)`-bit and 128-bit words are bit-identical for `35 ≤ i ≤ 64`; `i = 32` is not covered (`SideP` is proved here only for `i ≥ 35`, `Exec.sideY1024`) |
| `Exec.sign32_eq_sign64_yesR1024` | 2026/1531 Table 5; 2026/2431 §3.3, tuple B | the same with root `32.0001` (`lam1024q`; 2026/2431's `γroot = 32`, a Suggested check in 2026/1531 Table 5): 32.64 = 64.64 at Falcon-1024 |
| `Exec.sign32_eq_sign64_B512` | 2026/1531 Table 5, p. 42; §7.4 | Theorem B at Falcon-512: scale-first, key expansion at 64 fraction bits (`C.xn = 0`), `C.x.rm` ties to even or ties away, tables `twOkN C.x.rc 9` and `twConjN C.x.rc 64 8`, every root and division mode, a raw key with `fG − gF = q` (`ntruB`), αhybrid ≤ 4 (`HybridLe 4`), αGPV ≤ 1.17 (`GpvLe (117/100)`) and `‖F̂‖, ‖Ĝ‖ ≤ 3500` (exact values), a lawful monad, sampler answers clamped to `⌊t̄⌋ ± 19`: the 32.64 and 64.64 attempts are bit-identical |
| `Exec.sign32_eq_sign64_BR1024` | 2026/1531 Table 5; 2026/2431 §3.3 | Theorem B at Falcon-1024 with γroot: the same with tables `twOkN C.x.rc 10`, `twConjN C.x.rc 64 9`, `α² ≤ 2¹⁹/q`, `HybridLe α`, `‖F̂‖, ‖Ĝ‖ ≤ 7365` and `‖g10/g00‖ ≤ 32` (2026/2431's `γroot`; the check is Suggested in 2026/1531 Table 5, §8.6) |
| `Exec.signX_word_eq_64_B1024` | 2026/1531 Table 5; 2026/2431 §3.3 | the premises of `sign32_eq_sign64_BR1024` without `‖g10/g00‖ ≤ 32`: the attempts on `(i + 64)`-bit and 128-bit words are bit-identical for `35 ≤ i ≤ 64`; `i = 32` is not covered (this is not a proof that the outputs differ) |
| `Exec.leafX_im1024` | — | `27 ≤ i ≤ 64`, `check1024`, `checkRange C i W k σ1024q`, `\|c j\| < q`, sampler answers within `W` of `⌊t̄⌋`: every leaf centre of the unbounded attempt has `\|Im t̄\| ≤ imE i` |
| `Exec.pathSum_signLoopX` | spec Alg. 10 l. 4-11 | a restart loop with cap `N` on a checked key, whose salt and hash make no signing-oracle call, makes at most `N` signing-oracle calls along every execution |

By `#eval`: `twOk` and `twOkN rc 10` (as `twOkFastN`, the ten table levels of Falcon-1024) are each `true` for
`halfEven`, `halfUp` and `halfAway` and `false` for `floor`; KAT entry 0 passes `checkFast` at `δ45q` and `checkRange`
at `i = 32` and `i = 64` with `W = 19` (ties to even, `xn = 0`, scale-first). At Falcon-1024 (ties to even, `xn = 0`,
`W = 19`) `checkRangeA … σ1024q` is `true` for all 100 round-3 KAT keys at scale-first `i = 32` and `i = 64` and at
multiply-first `i = 64`, and `false` for all 100 at multiply-first `i = 32`, where its bound does not fit
([LIMITS.md](LIMITS.md), E25).

### SamplerZ

`Exec.samplerZ P S ub σ̄ t̄` is SamplerZ (spec Alg. 12-15) on uniform bits `ub`. `S.base` selects the 72-bit table of
spec Table 3.1 or a 79-bit table `tab79` built by the rule that reproduces Table 3.1 (NIST's 79-bit table is
unpublished); `S.shiftRej` rejects a candidate whose shift is `≥ 64` (ePrint 2026/2902 Alg. 9) or saturates the shift
at 63 (spec). `x`, `ccs` and `r` are exact in `ℚ`; the loop stops after 128 rejections with output `⌊t̄⌋`.
`falcon512S` has `σmin = 1.277833697`, `σmax = 1.8205`; `falcon1024S` has `σmin = 1.298280334` (spec Table 3.3) and is
otherwise `falcon512S` (`sampS c` is `falcon512S` with `σmin := c`).

| Lean | Paper / spec | Statement |
|---|---|---|
| `Exec.samplerZ_law` | spec Alg. 12-15 | for a table passing `okB` and uniform bits (`UnifBits ub`), the output law of `samplerZ P S ub σ̄ t̄` is the computable `lawZ P S σ̄ t̄` |
| `Exec.lawZ_close` | — | with shift rejection, either table, every `σ̄ ∈ [σmin, σmax]` and every `t̄`: `lawZ ≤ (1 + 2⁻⁴⁰)·D_{σ̄,t̄}` pointwise and `χ²(lawZ ‖ D_{σ̄,t̄}) ≤ 2⁻⁷⁶` |
| `Exec.samplerZ_mgf` | — | for `a ≥ 2`, uniform bits (`UnifBits ub`) and `σ̄ ∈ [σmin, σmax]`: the Rényi MGF of order `a` of SamplerZ with shift rejection against `D_{σ̄,t̄}` is `≤ exp((a − 1)·εZ a)`, `εZ a = a/2·(1 + 2⁻⁴⁰)^(a−2)·2⁻⁷⁶` |
| `Exec.samplerZ_tv` | 2026/2902 Alg. 9 | for uniform bits (`UnifBits ub`) and `σ̄ ∈ [σmin, σmax]`, saturating instead of rejecting moves at most `2⁻¹¹⁰` per call in total variation |
| `Exec.lawZ_closeP`, `samplerZ_mgfP`, `samplerZ_tvP` | — | the three statements above for `sampS c`, every `c ∈ [1.277833697, 1.3]` (`SminOk c`) and `σ̄ ∈ [c, σmax]`; the Falcon-512 theorems are their instances |
| `Exec.lawZ_close1024`, `samplerZ_mgf1024`, `samplerZ_tv1024` | spec Table 3.3 | the same at Falcon-1024 (`falcon1024S`, `σ̄ ∈ [1.298280334, 1.8205]`) |
| `Exec.sampler_hop1024` | — | along executions with at most `N` SamplerZ calls on the oracle `specZP falcon1024S` (`σ̄` in `falcon1024S`'s range), SamplerZ with shift rejection against an ideal sampler: `Pr[s]^(a/(a−1))/exp(N·εZ a) ≤ Pr_ideal[s]` (`sampler_hopP` for `sampS c`) |
| `Exec.thresh_sampler1024`, `thresh_sampler1024_256` | — | for `x`, `y` with `x^(2¹⁴/(2¹⁴−1))/exp(2048K·εZ) ≤ y` (the probability step of a Rényi bound `R_{2¹⁴} ≤ exp(2048K·εZ)` along executions), `K ≤ 2²⁹`: `x > 2^(1/64)·θ ⇒ y > θ`, `θ = T·2⁻¹²⁶ + 2⁻²⁸⁰` resp. `T·2⁻²⁵⁴ + 2⁻²⁸⁰` (`thresh_samplerE`: every `θ ≥ 2⁻ᵉ`, `e < 256`, `N ≤ 2⁴⁶·(256 − e)` calls) |
| `Exec.falcon512_exec_sampler_vs_true` | — | `falcon512_exec_vs_true` with the executable signer running `samplerZ falcon512S C.samp ub`, on keys whose stored leaves lie in `[σmin, σmax]` (`SampKey`; every key passing `check` is one, `sampKeyEquiv`; `Exec.falcon512_exec_sampler_vs_true_checked` is the statement on checked keys), for every SamplerZ choice (`C.samp`; the signer uses the plain centre, `C.samp.centre` is not read), on uniform bits `ub` (`UnifBits`): `2^(1/64)·(T·2⁻¹²⁶ + 2⁻¹⁴⁰) + ε < Pr_exec[s] ⇒ T·2⁻¹³¹ < Pr_Y[s] + 2⁻¹⁴¹`, `ε = 0` with shift rejection and `2⁻⁶¹` with saturated shifts; the perfect-sampler hypotheses remain only on ideal worlds |
| `Exec.exec_sampler_worlds_exist` | — | those ideal-world hypotheses and `UnifBits` hold together in one monad |
| `Exec.falcon1024_exec_sampler_vs_true`, `falcon1024_exec_sampler_vs_true256` | — | `falcon1024_exec_vs_true`, `falcon1024_exec_vs_true256` with the executable signer running `samplerZ falcon1024S C.samp ub`, on keys passing `check1024` (`SampKey1024`, whose leaf range `[1.298280334, 1.8205]` is derived from `check1024`, `sampKey1024Equiv`; the `_checked` versions state it on checked keys), `AdmN 10 C`, `K ≤ 2²⁹`, `K·s2B1024 41.5 δ ≤ 2⁻⁹` resp. `2⁻¹⁰`, for every SamplerZ choice (`C.samp`; `C.samp.centre` is not read), on uniform bits `ub` (`UnifBits`): `2^(1/64)·(T·2⁻¹²⁶ + 2⁻²⁸⁰) + ε < Pr_exec[s] ⇒ T·2⁻¹³¹ < Pr_Y[s] + 2⁻²⁸¹` resp. `2^(1/64)·(T·2⁻²⁵⁴ + 2⁻²⁸⁰) + ε < Pr_exec[s] ⇒ T·2⁻²⁵⁹ < Pr_Y[s] + 2⁻²⁸¹`, `ε = 0` with shift rejection and `2⁻⁷⁰` with saturated shifts (the λ = 256 statement is meaningful only with shift rejection); the perfect-sampler hypotheses remain only on ideal worlds |
| `Exec.falcon1024_exec_sampler_vs_true43`, `…127`, `…256_43`, `…256_127` | — | the same at `δ43q_1024` and `δ127q_1024`, with the budget proved |
| `Exec.sampKeyEquiv`, `sampKey1024Equiv`, `falcon512_exec_sampler_vs_true_checked`, `falcon1024_exec_sampler_vs_true(256)_checked`, `…(43, 127)_checked`, `…256(_43, _127)_checked` | — | keys passing `check` resp. `check1024` are `SampKey`s resp. `SampKey1024`s (`CTree.leavesB_of_okB`: the leaf test of `okB` is SamplerZ's range test); the composed theorems on experiments over checked keys (`specK`, `specK1024`), other hypotheses and constants unchanged; the word theorems likewise (`falcon512_exec_word_sampler_vs_true_checked`, `falcon1024_exec_word_sampler_vs_true(256)_checked`, keys passing the check and `checkRange`); on keys passing the check alone (scale-first, `W = 19`, under `Adm C` / `AdmN 10 C`): `falcon512_exec_word_sampler_vs_true_of_check` (`29 ≤ i ≤ 64`), `falcon1024_exec_word_sampler_vs_true(256)_of_check` (`31 ≤ i ≤ 64`) |
| `Exec.exec_sampler_worlds_exist1024` | — | those ideal-world hypotheses (`hI` on `falcon1024S`'s range) and `UnifBits` hold together in one monad |

The sampler step is a Rényi step of order `2¹⁴` over the `1024K ≤ 2⁴⁹` SamplerZ calls. With saturated shifts (the
spec's own SamplerZ) the additive `2⁻⁶¹` makes the statement empty for success `≤ 2⁻⁶¹` and is most of the threshold
for `T ≤ 2⁶⁴`. By `#eval`: the 16 SamplerZ test vectors of spec Table 3.2 (output and bytes used), with the 72-bit
table, saturated and with shift rejection. At Falcon-1024, by `#eval`: `samplerZ falcon1024S` gives the accepted `z`
of all 2048 SamplerZ calls of one round-3 Falcon-1024 signature trace with every byte used, saturated and with shift
rejection (no call reaches a shift `≥ 64`) ([LIMITS.md](LIMITS.md), E26). There the sampler step over `2048K ≤ 2⁴⁰`
calls keeps the factor `2^(1/64)` at both thresholds (`thresh_sampler1024`, `thresh_sampler1024_256`), and
`Exec.falcon1024_exec_sampler_vs_true(256)` compose it with the signer. With saturated shifts the additive `2⁻⁷⁰`
makes them empty for success `≤ 2⁻⁷⁰` and is most of the threshold for `T ≤ 2⁵⁵` (128-bit type) and `T ≤ 2¹⁸³` (λ =
256 level); the λ = 256 statement is meaningful only with shift rejection. The `2⁶⁴` results use, in place of `εZ`,
the per-call bounds `Q64.hs1024`, `Q64.hs512` at orders `a_S = 8192` (79-bit table) and `1280` (72-bit table)
([below](#results-at-264-signing-attempts-falcon-1024-and-falcon-512)).

### Design-space pairs

For pairs of `Choices`: equality on every input under stated conditions, or an input on which the two differ. Witness
inputs are round-3 KAT entries 0 and 70 of `falcon512-KAT.rsp` and entries 0 and 2 of `falcon1024-KAT.rsp` (and the hash
of its entry 70 as the second hash of `wit_salt1024`, `wit_cap1024`) with scripted SamplerZ draws (call `j` reads a
script, then fixed draws); the theorems `wit_*` are proved implications `wit*B = true → the outputs differ`, and each
`wit*B` (`wit*B1024`) is `true` by `#eval`.

| Lean | Paper / spec | Statement |
|---|---|---|
| `Exec.signMsgX_32_64` | 2026/1531 §3.4 | `check`, `checkRange` at `i = 32` and `i = 64`, every sampler clamped to `⌊t̄⌋ ± W`: the signers whose attempts run on 96-bit and 128-bit words give the same output on every message, salt source and hash |
| `Exec.signMsgZ_32_64` | — | the same with the executable SamplerZ (`W = 19`), unclamped, on every random-bit source |
| `Exec.signMsgX_32_64_1024`, `Exec.signMsgZ_32_64_1024` | 2026/1531 §3.4 | `signMsgX_32_64` and `signMsgZ_32_64` at Falcon-1024 (SamplerZ at `falcon1024S`), on keys passing `check1024` and `checkRange · σ1024q` at `i = 32` and `i = 64` |
| `Exec.signMsgZ_32_64_of_check`, `Exec.signMsgZ_32_64_1024_of_check` | 2026/1531 §7.4 | `signMsgZ_32_64` (resp. `signMsgZ_32_64_1024`) with `check` (resp. `check1024`), the tables and scale-first in place of `check` and `checkRange` at `i = 32` and `64` |
| `Exec.signMsgZ_32_64_of_checkP` | 2026/1531 §7.4 | `sign32_eq_sign64_of_checkP` with the executable SamplerZ (`W = 19`) at any `P` with `hP` (`clampS 19 (samplerZ P s ub) = samplerZ P s ub`), unclamped, on every random-bit source; `Exec.signMsgZ_32_64_of_core` with `SignCore` |
| `Exec.signMsgZ_32_64_yes512`, `Exec.signMsgZ_32_64_yesR1024` | 2026/1531 Table 5; 2026/2431 §3.3 | `sign32_eq_sign64_yes512`, `sign32_eq_sign64_yesR1024` with the executable SamplerZ (`falcon512S`, `falcon1024S`), unclamped, on every message, salt source, hash and random-bit source |
| `Exec.signMsgZ_word_eq_64_yes1024` | 2026/1531 Table 5; 2026/2431 §3.3 | `signX_word_eq_64_yes1024` with the executable SamplerZ (`falcon1024S`): `(i + 64)`-bit = 128-bit words for `35 ≤ i ≤ 64`; `i = 32` is not covered |
| `Exec.signMsgZ_32_64_B512`, `Exec.signMsgZ_32_64_BR1024`, `Exec.signMsgZ_word_eq_64_B1024` | 2026/1531 Table 5, p. 42 | Theorem B for the signer with the executable SamplerZ (`falcon512S`, resp. `falcon1024S`), unclamped: under the premises of `sign32_eq_sign64_B512`, `sign32_eq_sign64_BR1024`, `signX_word_eq_64_B1024` (without the sampler clamp), the same output on every message, salt source, hash and random-bit source (`signMsgZ_word_eq_64_B1024`: `(i + 64)`-bit = 128-bit words, `35 ≤ i ≤ 64`) |
| `Exec.falcon512_exec_word_sampler_vs_true` | — | `falcon512_exec_sampler_vs_true` for the signer whose attempts run on `(i + 64)`-bit words, `1 ≤ i ≤ 64`, on keys passing `checkRange C i 19`; same hypotheses and constants; on keys passing `check` and `checkRange C i 19` (`CheckedRKey`, `rKeyEquiv`): `Exec.falcon512_exec_word_sampler_vs_true_checked`; on keys passing `check` alone, `29 ≤ i ≤ 64`, under `Adm C`: `Exec.falcon512_exec_word_sampler_vs_true_of_check` |
| `Exec.falcon1024_exec_word_sampler_vs_true`, `…_vs_true256` | — | `falcon1024_exec_sampler_vs_true(256)` for the signer whose attempts run on `(i + 64)`-bit words, `27 ≤ i ≤ 64`, on keys passing `checkRange C i 19 · σ1024q`; same hypotheses and constants; on keys passing `check1024` and `checkRange C i 19 · σ1024q` (`CheckedRKey1024`, `rKey1024Equiv`): `Exec.falcon1024_exec_word_sampler_vs_true(256)_checked`; on keys passing `check1024` alone, `31 ≤ i ≤ 64`, under `AdmN 10 C`: `Exec.falcon1024_exec_word_sampler_vs_true(256)_of_check` |
| `Exec.signX_rc`, `Exec.signMsgX_rc` | — | two roundings of stored constants whose tables (and, for the signer, stored `σ`) agree give the same attempt, resp. signer output, on every input |
| `Exec.signMsgX_store` | 2026/2902 (iii), (iv) | choices that differ only in key expansion (`dm`, `root`, `xn`) give the same signer output on a key whose stored trees are equal |
| `Exec.signLoopX_one`, `Exec.signMsgX_cap_add` | spec Alg. 10 | with cap 1, salt per attempt and reused salt are equal; with a fresh salt per attempt, cap `N + j` is cap `N` followed, on failure, by cap `j` |
| `Exec.signX_rc1024`, `Exec.signMsgX_rc1024`, `Exec.signMsgX_store1024`, `Exec.signMsgX_cap_add1024` | 2026/2902 (iii), (iv); spec Alg. 10 | the stored-constant, key-expansion and cap statements at Falcon-1024 (tables at levels `≤ 9`, `σ1024q`); `signLoopX_oneP` holds at every size |
| `Exec.Witness.wit_target`, `wit_dm`, `wit_root`, `wit_rm_up`, `wit_rm_away`, `wit_rm_floor`, `wit_rc_floor`, `wit_qinv`, `wit_word_mf`, and `wit_*_sig` | 2026/2431 §3.1, §3.4; 2026/2902 (iii), (iv); 2026/1531 p. 15 | the attempts (`_sig`: the signers) differ: scale-first / multiply-first; `y/x` / `1/x·y` and plain / NTRU root at `xn = 0`; ties to even / ties up, ties up / ties away, ties to even / floor; stored constants ties to even / floor; `1/q` at 77 / 64 bits; multiply-first 32.64 / 64.64 (entry 70: `wit_word_mf_none`, no signature at 32.64, a signature at 64.64) |
| `Exec.Witness.wit_centre`, `wit_salt`, `wit_cap` | 2026/2902; spec Alg. 10 | plain / fractional centre (attempts); reused salt / salt per attempt after one rejection (stand-in hashes); cap 1 / cap 27 |
| `Exec.Witness.samp_base`, `samp_shift` | spec Table 3.1; 2026/2902 Alg. 9 | one SamplerZ call differs between the 72-bit table and `tab79` (with our 79-bit draw), and between saturated and rejected shifts; kernel-checked |
| `Exec.Witness.wit_*1024`, `wit_*_sig1024`, `samp_base1024`, `samp_shift1024` | as for Falcon-512 | the same 12 pairs (attempt witnesses for 10, signer witnesses for 11: `wit_salt1024` and `wit_cap1024` compare signers) and the two sampler pairs at Falcon-1024 (`falcon1024S`, `σ1024q`); multiply-first 32.64 / 64.64 on entry 2 (`wit_word_mf1024`, `wit_word_mf_none1024`), the others on entry 0 |

### Encodings, HashToPoint and verification

`Exec.Codec.EncChoices` and `VerChoices` carry the bit order, headers, the public key in coefficient or NTT form,
field widths, a public-key hash in the secret key, the salt length, compressed or 12-bit signatures, padding, a
coefficient bound, BUFF hashing, raw, pure or prehash messages, `⌊β²⌋` and an optional ∞-norm bound. `round3` and
`round3V` are the round-3 (v1.2) instance at Falcon-512, `round3_1024` and `round3V1024` at Falcon-1024 (headers
`0x0A`, `0x5A`, `0x3A`, `f`, `g` over 5 bits, `sbytelen = 1280`, `⌊β²⌋ = 70265242`; spec §3.11, Table 3.3);
`fndsaProv`, `fndsaProvV` and `fndsaProv1024`, `fndsaProvV1024` are a provisional reading of NIST's FIPS 206 status
talk (Perlner, 2025), with placeholders for unpinned fields. Verification and the NTT form are at degree
`n = 2^logn` of the encoding choices. The round-3 decoders `Exec.Round3.decodePk`, `decodeSk` take `logn` and
return `none` unless `1 ≤ logn ≤ 10` (the spec's range).

| Lean | Paper / spec | Statement |
|---|---|---|
| `Exec.Codec.decodePk_encodePk`, `decodeSk_encodeSk`, `decodeSig_encodeSig`, `decodeSm_encodeSm`, `encodePk_of_decodePk`, `encodeSk_of_decodeSk`, `encodeSig_of_decodeSig`, `encodeSm_of_decodeSm` | spec §3.11 | for every `EncChoices`: decoding an encoding returns the encoded value (under each theorem's well-formedness hypothesis), and a byte string that decodes is the encoding of its result |
| `Exec.Codec.decompress_compress`, `compress_of_decompress` | spec §3.11.2, Alg. 17-18 | Decompress inverts Compress, for every coefficient bound; a string that decompresses to `s` is `Compress(s, slen)` |
| `Exec.Codec.decodePk_round3`, `decodeSk_round3` | — | at `round3` the decoders agree with `Exec.Round3.decodePk`, `decodeSk` |
| `Exec.Codec.decodePk_round3_1024`, `decodeSk_round3_1024` | — | at `round3_1024` the decoders agree with `Exec.Round3.decodePk`, `decodeSk` at `logn = 10` |
| `Exec.Codec.hashToPoint_spec` | spec Alg. 3 | `hashToPoint n str = some c` ⇒ `c` is the output of Alg. 3 l. 4-9 on every long enough prefix of the SHAKE-256 stream of `str` (VCVio's `shake256`) |
| `Exec.Codec.verifyCore_iffP` | spec Alg. 16 l. 5-9 | at every `logn`: acceptance iff some `s₁ ≡ c − s₂h (mod q)` in `ℤ[x]/(x^(2^logn) + 1)` with `\|s₁ᵢ\| ≤ ⌊q/2⌋` has `‖(s₁, s₂)‖² ≤ ⌊β²⌋` and passes the ∞-norm check |
| `Exec.Codec.verifyCore_iff` | spec Alg. 16 l. 5-9 | at `logn = 9` (the default of `verifyCore`): acceptance iff some `s₁ ≡ c − s₂h (mod q)` in `ℤ[x]/(x⁵¹² + 1)` with `\|s₁ᵢ\| ≤ ⌊q/2⌋` has `‖(s₁, s₂)‖² ≤ ⌊β²⌋` and passes the ∞-norm check |
| `Exec.Codec.verifyCoreChecked_iff`, `verifyCoreChecked_eq`, `verifyCoreChecked_spec` | spec Alg. 16 l. 5-9 | at every `logn`: `verifyCoreChecked` accepts iff `h`, `c` and `s₂` have exactly `2^logn` coefficients and `verifyCore` accepts (so iff the lengths are exact and the condition of `verifyCore_iffP` holds); on such inputs it equals `verifyCore`, which reads missing coefficients as `0` and ignores extra ones |
| `Exec.Codec.entryOk_of`, `entriesOk_of` | — | `entryOkB e = true` ⇒ `EntryOk e`: at `round3`, `pk`, `sk` and `sm` decode and re-encode byte for byte, the decoders agree with `Round3`, `sm` carries `msg`, a linear checksum (mod `2⁶¹ − 1`) of the hashed point equals a value computed outside Lean, the detached signature verifies, `openSm` accepts `sm` and rejects it with one bit flipped in the salt, in the message, or in the first byte of the compressed `s₂` |
| `Exec.Codec.entryOkP_of`, `entriesOkP_of`, `entryOkB_eq` | — | the same checks at any `VerChoices` `V` (`EntryOkP V`, decided by `entryOkBP V`; the message is flipped at its first byte); `entryOkB` is `entryOkBP round3V` |
| `Exec.Codec.entryOkU_of` | spec §3.11.3, Alg. 17 l. 7-8 | `entryOkBU V e = true` ⇒ `EntryOkP V.unpadded e` (detached signatures unpadded) and `NoSigEnc V e`: the salt and `s₂` of `sm` have no detached encoding at `V` |

By `#eval`: `entryOkB` is `true` for all 100 entries of the round-3 `falcon512-KAT.rsp` (sha256
`dd75c946…7354b5cd`), so the 300 one-bit mutations are rejected; HashToPoint equals the Python value in full for
entries 0 and 70 (for the others a linear checksum of it is compared). For the 100 entries of the round-3
`falcon1024-KAT.rsp` (sha256 `036a0bf5…8acb20d`), `entryOkBP round3V1024` is `true` for the 99 entries other than
82, and `entryOkBU round3V1024` for entry 82, whose compressed `s₂` (9914 bits) does not fit a 1280-byte signature
(9912 bits after header and salt; its detached signature is checked unpadded); so for all 100 the keys and `sm`
re-encode byte for byte, `openSm` accepts, and the 300 one-bit mutations are rejected. HashToPoint (`n = 1024`)
equals the Python value in full for entries 0 and 70.

### Reference vectors

`Exec.refVecB δq k c z0 z1` is a ball trace of one signing attempt on the key `k` and hashed point `c`, conditioned
on the SamplerZ outputs `(z0, z1)`: a complex disc (centre at 64 fraction bits, radius on the grid `2⁻⁹⁶`) for the
FFTs of `c`, `f`, `F`, the target (hull of both target orders), and every node and leaf value of ffSampling.
For a KAT entry, `(z0, z1)` is the unique `z` with `s = (c, 0) − z·B` for the entry's signature.

| Lean | Paper / spec | Statement |
|---|---|---|
| `Exec.refVec_sound` | — | `C.word = none`, `twOk C.x.rc`, `check C.x C.xn δq k = true`, `refVecB δq k c z0 z1 = some V`: every intermediate of the attempt at `C` (`traceX`) lies in its ball |
| `Exec.refVec_word` | — | the same at `(i + 64)`-bit words, `1 ≤ i`, when `V.magOkB C.target i` |
| `Exec.refVec_exact` | — | `0 ≤ δq L` for every `L`: the exact attempt (exact FFT, true tree `k.trueTree`, exact operations) lies in the same balls |
| `Exec.refVec_adm` | — | `refVec_sound` at every `C` with `Adm C` |
| `Exec.signX_log` | — | `C.rchk = none`, `\|c i\| < q`, a sampler answering by the tape of `(z0, z1)`: `signX` returns `(z0, z1)` and the SamplerZ queries it makes are the trace's leaf values |
| `Exec.katIn_spec` | — | `katIn e = some (k, c, s1, s2, z0, z1)` ⇒ `k` is the decoded `sk`, `c` the Lean HashToPoint of `sm`'s salt and message, `s1 = s1Of c s2 h`, and `sOf k c z0 z1 = (s1, s2)` |
| `Exec.refVec_sound1024`, `Exec.refVec_word1024`, `Exec.refVec_exact1024`, `Exec.refVec_adm1024` | — | the same at Falcon-1024 (`refVecB1024`, `traceX1024` on `storeC … σ1024q`, `traceE1024` on the true tree at `σ1024`), with `twOkN C.x.rc 10`, `check1024 C.x C.xn δq k`, `magOkBP` (resp. `AdmN 10 C`) |
| `Exec.signX_log1024`, `Exec.katIn1024_spec` | — | `signX_log` and `katIn_spec` at Falcon-1024 (`round3_1024`, `hashToPoint 1024`, `decodeKey · 10`) |
| `Exec.refVecBT_sound`, `Exec.refVecBT_word`, `Exec.refVecBT_exact`, `Exec.signX_logP` | — | the statements at every size `2^N`, on a ball tree given as a parameter whose balls contain the stored tree (resp. the true tree); the Falcon-512 and Falcon-1024 theorems are their instances |

By `#eval` (`Exec.genVecAt`; the JSON printer is not proved): vectors for KAT entries 0 and 70 at `δ45q` and at `δ127q`,
and for entry 27 at `δ45q` as a control (it fails `check` at every evaluated point, so `refVec_sound` does not apply to
it there). At Falcon-1024 (`Exec.genVecAt1024`): vectors for entries 0 and 2 of `falcon1024-KAT.rsp` at `δ43q_1024` and
at `δ127q_1024`, and for entry 11 at both as a control (it fails `check1024` at every evaluated point, so
`refVec_sound1024` does not apply to it there).

Which test vectors fixed-point implementations of Falcon should be checked against has been raised in public:
the CRYPTO 2026 talk "Toward a fixed-point implementation of the Falcon signature scheme" by De Almeida Braga,
Fouque, Lachguel and Prest asks, on its slide "KAT conformance", "Alternative set of KATs for fixed-point Falcon ?",
and the NIST pqc-forum thread "Fixed-point FN-DSA and special vs general purpose" (August 2026) discusses test
vectors (CAVP) generated from a fixed-point implementation.

## Results at 2^64 signing attempts (Falcon-1024 and Falcon-512)

Names are relative to `FalconPrecision`; the modules are `FalconPrecision/Q64/*.lean` and
`FalconPrecision/Exec/Check64*.lean`, the tests `test/Q64*Axioms.lean`. H below is Hwang, ePrint 2026/2902
([Related work](#related-work)); the proof follows its Def 4.12 and Lemmas 4.13 and 4.14 for the signer of this
repository (scale-first target, plain centre, stored tree against true tree).

`Q64.Q64Target1024 λ″ c_S η₁ check64`: for every set of auxiliary oracles with countable, inhabited answer types,
every lawful monad with evaluation semantics, every `C` in scope (`Q64.Scope1024`: `AdmN 10 C`, no range checks, `1/q`
at 77 bits, SamplerZ with shift rejection, `xn = 32`), every `δq`, every `K ≤ 2⁶⁴`, every `T ≥ 1`, worlds meeting
0.6.0's ideal-world hypotheses (`Q64.IdealWorlds`: `D_{σ,t}`, `D_{σ̄,t}`, `D_{σ̄,t̄}` worlds, an ideal sampler,
uniform bits `ub`), every experiment `oe` on keys `Q64.Key64` (raw keys passing `check1024 C.x C.xn δq` with stored
leaves in `falcon1024S`'s range, i.e. `SampKey1024`, and passing `check64 C.x C.xn`) that makes at most `K` signing
attempts along every execution (restarts counted), and every measurable event `s` (of a countable output type with
measurable singletons): `c_S·T·2^−(λ″−2) + c_S·K·η₁ < Pr_exec[s] ⇒ T·2^−λ″ < Pr_Y[s]`. `Pr_exec` is the executable
signer's world of 0.6.0 (`signX` on the stored tree) running `samplerZ falcon1024S C.samp ub`, `Pr_Y` exact Falcon
signing (Y of [Hop B at Falcon-1024](#hop-b-at-falcon-1024-tree-depth-10): ffSampling on the true tree at the exact
centre, SamplerZ answered by `D_{σ,t}`); `c_S` is per base table (`C.samp.base`). `Q64.Q64Final1024` is
`Q64.Meaningful1024 ∧ Q64Target1024`: `254 ≤ λ″ ≤ 512`, `c_S` at most `2^(1/4)` (79-bit table) and `2` (72-bit table),
and `c_S·2⁶⁴·η₁ ≤ 2^−(λ″+16)`. `Q64.Q64Target512`, `Q64.Q64Final512` are the same with 0.6.0's Falcon-512 objects
(`Q64.Scope512` with `Adm C`, `SampKey`, `check`, `falcon512S`, `Q64.Key64_512`) and `126 ≤ λ″`.

| Lean | Statement |
|---|---|
| `Q64.q64Final1024` | `Q64Final1024 256 cS1024 η₁1024 (check64 Θ1024)`: `λ″ = 256`, `η₁ = 2⁻³⁴⁰`, `c_S = 2^(3/16)` (79-bit table) and `2^(9/16)` (72-bit table), `Θ1024`: `D = 2⁻⁶⁰`, `s = 2⁻⁵⁷`, `r̄ = 2⁻³⁰`, `M = 2⁻¹¹⁰`, `B = 2⁻⁷⁷` |
| `Q64.q64Final512` | `Q64Final512 128 cS1024 η₁512 (check64_512 Θ1024)`: `λ″ = 128`, `η₁ = 2⁻²¹²`, the same `c_S` and `Θ1024` |
| `Q64.worlds1024`, `Q64.worlds512` | the ideal worlds of the targets (`IdealWorlds falcon1024S`, resp. `falcon512S`) exist together in one monad (`OracleComp (wspecU aux)`) |
| `q64Final1024_generic` (test/Q64GAxioms.lean), `q64Final512_generic` (test/Q64F5Axioms.lean) | the two theorems as instances of the size-generic statement `Q64.Q64FinalG` (`Q64.TargetG`) at `L = 9` and `L = 8`, at universe `0` (`Q64FinalG.{0}`) |
| `Q64.q64FromHyps`, `Q64.q64FromHyps512` | for every value of every parameter: the call embedding's specification, `HS`, `HLin`, `HTail`, `HCheck`, `HBudget` and `Meaningful` give `Q64Final1024`, resp. `Q64Final512` |
| `Exec.check64`, `Exec.check64G`, `Exec.check64_512`, `Exec.check64_eqG`, `Exec.check64Fast_eq`, `Exec.check64Fast512_eq` | the extended per-key check: on the ball key expansion of 0.6.0's check, it decides `r ≤ D·lb` for every stored leaf ball, `γ*↑·S↑ ≤ s²` and `γ*↑·S↑ ≤ M` (the µ bound), `σmax²·R↑ < r̄²` and `(1 + s)²·R↑ ≤ B` (the remainder bound), each sum exact or rounded up; `check64G` at every size, `check64` and `check64_512` its instances; the array versions are equal to them |
| `Q64.check64_sound`, `Q64.check64_sound512`, `Q64.check64_soundG` | every `Key64` (resp. `Key64_512`: a key passing `check1024` (resp. `check`) and `check64 Θ` (resp. `check64_512 Θ`)), for `C` in `Scope1024` (resp. `Scope512`), meets `HCheck` at `Θ`'s `D`, `M`, `B`: stored leaves in SamplerZ's range, `max \|σ̄ᵢ/σᵢ − 1\| ≤ D`, `µ_key ≤ M` and, for every hash with `\|cᵢ\| < q` and every full history in the `41.5` box, `Σᵢ (r(I + K))ᵢ²/σ̄ᵢ² ≤ B` |
| `Q64.hlin`, `Q64.hlin512`, `Q64.hlinG` | H's Lemma 4.13 for this signer: along every history, the centre differences are `Δ = eK + r(I + K)` with `K` strictly lower triangular, and the leaves are independent of the samples |
| `Q64.tail414`, `Q64.tail414_512`, `Q64.tail414G` | H's Lemma 4.14 for this signer, with `W` normalised by the stored leaves `σ̄` (so H's factor `(1 + D)²` is 1), with the box exits: from the call embedding's specification, `HLin`, `HCheck`, the smoothing bound on the leaf range, the `W_tail` inequality and `η_W + N·boxTail ≤ η₁`, one attempt under the ideal sampler stops (box exit or `W > W_tail`) with probability at most `η₁` (`HTail`) |
| `Q64.hs1024`, `Q64.hs512` | per SamplerZ call with shift rejection, every `σ̄` in range and every `t̄`, on uniform bits: `R_{a_S}(samplerZ ‖ D_{σ̄,t̄}) ≤ exp ε_S`, `a_S = 8192`, `ε_S = 1800/2⁹⁰` (79-bit table) and `a_S = 1280`, `ε_S = 6500/2⁹⁰` (72-bit table) |
| `Q64.r0`, `Q64.r1`, `Q64.r2a`, `Q64.r2b`, `Q64.q64Assembly`; `Q64.r0_512`, `Q64.r1_512`, `Q64.r2a512`, `Q64.r2b512`, `Q64.q64Assembly512` | the hops: SamplerZ against an ideal sampler at `2⁷⁵` (resp. `2⁷⁴`) calls (`H0`), the ideal sampler against the guarded world within `K·η₁` (`H1`), the centre hop under the guard (`H2a`) and the σ hop (`H2b`); their assembly into the target |
| `Q64.embedE_spec`, `Q64.embedE512_spec`, `Q64.embedE_specG` | the call embedding (one attempt on the stored and the true tree, each SamplerZ call carrying both leaves and both centres) is the executable attempt under the fixed-point world and exact signing on the true tree under the exact world, with at most `2048` (resp. `1024`) calls per attempt |

By `#eval` ([LIMITS.md](LIMITS.md#eval-evidence), E35, E36): `check64Fast` at `Θ1024`, ties to even, `y/x`, plain
root, `xn = 32`, is `true` for all 100 keys of the round-3 `falcon1024-KAT.rsp`; with E23 (`check1024` at
`δ127q_1024`, the same choices), 77 of them are `Key64`s there. `check64Fast512` at `Θ1024` and the same choices is
`true` for all 100 keys of `falcon512-KAT.rsp`; with E3 (`check` at `δ127q`), 92 of them are `Key64_512`s there.

`test/Q64*Axioms.lean` check with `#guard_msgs` that each theorem of this section depends only on `propext`,
`Classical.choice` and `Quot.sound`.

What these theorems do not prove (besides what 0.6.0's executable track does not prove,
[LIMITS.md](LIMITS.md#the-264-results-falcon-1024-and-falcon-512)):

- That any key passes `check64`, `check64_512`, `check1024` or `check`: the KAT runs are evidence. `Meaningful` does
  not exclude a check that accepts no key. No key is constructed in Lean: if none passed, the theorems over keys would
  hold vacuously (no signing query); that keys pass rests on the `#eval` facts E1-E3, E23, E35, E36.
- `AdmN 10 C` (resp. `Adm C`) for a concrete `C`: by `#eval` (E24, E7), as in 0.6.0; from 0.7.1 also kernel-checked
  for one concrete `C` (`test/ScopeKernel.lean`: `scope1024_cScope`, `scope512_cScope`). The scope fixes no range
  checks, unbounded words, the scale-first target, `1/q` at 77 bits, `xn = 32` and SamplerZ with shift rejection; the
  spec's SamplerZ with saturated shifts is not covered.
- `K` counts signing attempts (signing-oracle calls, restarts included), not signatures; the restart loop and the
  whole signer `signMsgX` are not the signing oracle. The statements are empty for success below `c_S·K·η₁`
  (at most `2^(9/16)·2⁶⁴·2⁻³⁴⁰`, resp. `2^(9/16)·2⁶⁴·2⁻²¹²`).
- No UF-CMA game is defined and no cost model ties `T` to the experiment, as in the earlier releases.
- The PRNG (`ub` is ideal), SamplerZ's internal arithmetic (exact in `ℚ`), the loop cap (`fuel = 128`), NIST's 79-bit
  table (`tab79` is ours), key generation and NTRUSolve, the range of the true leaves for these keys (proved for raw
  keys with `fG − gF = q` and `αGPV ≤ 1.17` in `Exec.HybridTree`, not composed; at Falcon-512 a leaf of the exact tree
  is below `σmin` for `αGPV` in `(σ512/(σmin·√q), 1.17]`, `Exec.RawKey.trueTree_gpv512_gap`), binary64 signers,
  multiply-first, the split path, half-spectrum storage and side channels are not modelled, as in 0.6.0.

## Related work

- Tian, Dong, Zhang, Wang, "Formal Verification Techniques for Implementing Post-quantum Cryptography Falcon"
  (in Chinese), Journal of Software 36(11):4990-5007, 2025: a Jasmin implementation of Falcon-512 signing and
  verification; EasyCrypt proofs of Montgomery multiplication and the NTT and of the values of the FFT root table;
  a proof of integer Gaussian sampling outlined, not completed.
- Vincent Hwang, "Formal Verification of Emulated Floating-Point Arithmetic in Falcon", IACR ePrint 2024/321, 2024:
  a CryptoLine model of the emulated floating-point addition, subtraction and multiplication of the Falcon
  submission package; shows that a discrepancy in the multiplication does not affect the complex FFT in signature
  generation; the author's Armv7-M and Jasmin floating-point multiplications proved equivalent to the model.
- Hannes Hacker, Shekoufeh Neisarian, Sara Zain, Elif Bilge Kavun, "PQMZ: Formally Verified Falcon-PKR for
  Post-Quantum Cryptographic Migration in Zcash", IACR ePrint 2026/2260, 2026: a machine-checked EasyCrypt
  formalisation of Falcon-PKR in the random oracle model, and machine-checked correctness of honest signing under an
  abstract Falcon signing interface.
- Bas Spitters, "CatCrypt: From Rust to Cryptographic Security in Lean", IACR ePrint 2026/604, 2026: a Lean library
  of security proofs in the computational model; lists FN-DSA (FIPS 206) among its constructions.
- Vincent Hwang, "Bounds of Falcon's Fast Fourier Sampler with Fixed-Point Arithmetic (Draft v0.1)", IACR ePrint
  2026/2902, 2026: bounds the Rényi divergence between the fast Fourier sampler in real arithmetic and a fixed-point
  implementation on the tail-cut event; reports 126.28 bits at `n = 512` (λ = 128) and 248.78 bits at `n = 1024`
  (λ = 256) over `2⁶⁴` signatures at the plain centre, with the SamplerZ shift rejection and key-generation checks
  it proposes, for every key that key generation accepts, under three code-alignment hypotheses and the summability
  hypotheses of its Lean theorems.
- Merve Karabulut, Panasayya Yalla, Reza Azarderakhsh, Mehran Mozaffari Kermani, "From Decoding Leakage to Full Key
  Recovery: A Single-Trace Attack on FALCON", IACR ePrint 2026/2908, 2026: a profiled template attack on the
  secret-key decoding at the start of signing; on an ARM Cortex-M4 running Falcon-1024 it recovers the secret key
  from one power trace for all 1000 keys tested.

## Assumptions and limits

This section covers S7 (Falcon-512, 0.2.0), S8 and hop B (0.3.0, 0.4.0; at Falcon-1024 from 0.6.0, with the 0.6.0
executable-track statements that compose with hop B); the other limits of the executable track and those of the 0.7.0
results are in [LIMITS.md](LIMITS.md).

- The sampler is perfect: SamplerZ returns exact discrete Gaussians, as assumed by the paper's theorems.
- Everything other than SamplerZ's parameters is assumed identical in the three worlds: signature assembly, norm
  test, compression, restart decision and key-generation rejection. For a fixed-point signer this is an
  implementation obligation (integer recomputation, or fixed-point error small enough to round to the exact result),
  in addition to the leaf and center bounds. The paper makes the same assumption implicitly.
- The error bounds on leaves and centers (or their sums along executions) are hypotheses of `theorem1`, `theorem2`,
  `falcon512`, `falcon1024`, `falcon512_rmse` and `falcon512_proved`, as in the paper; proving them for a fixed-point
  implementation is left to future work by the paper (§1, §9). S7, S8 and hop B prove the call count and the center sum
  for their signing models only, within the limits below.
- `oa` is a finite term: signing restarts are capped, and the hypotheses range over every history, so out-of-range
  samples must abort or clamp identically in the three worlds. Relating this experiment to uncapped Falcon is not
  formalised (the paper's `c` and "for any history" leave the same gap).
- The center sum in `falcon512_rmse` is a hypothesis on every execution; the paper's RMSE is a sample average.
- Outputs of the experiment and the answers of every auxiliary oracle range over countable types.

### S7

- Abort gap at tag 21: `Pr_E[abort]` is not bounded at the `2²¹` range of S7. For exact stored-tree signing X without
  aborts, `Pr_X[s] ≥ Pr_E[s] − Pr_E[abort]` (a coupling argument, not formalised for S7); the tree-only bound of S8
  (route B′) is vacuous at `2²¹`, so against abort-free exact signing the 128-bit statement does not follow for the S7
  model. S8 bounds it for the Type 1 model at `R64 = 2²⁴`.
- Hop B (stored tree to true tree: center shift `(t1 − z1)(ℓ̂ − ℓ)`, leaves `σ̄ → σ`) starts from abort-free exact
  signing on the stored tree (X); the S7 model is not related to X (abort gap above), so S7 states nothing relative
  to exact Falcon.
- Keys are any with `Key`'s bounds (`255` on `f`, `3500` on `F`: two of the checks of the paper's modified NTRUGen,
  Alg. 2 l. 7, 13); Falcon round-3 key generation and that of NIST's 2025 FIPS 206 preview do not run these checks, and
  NIST plans to add the checks later formats need (pqc-forum, 2026-09-28; not modelled). The executable track's key
  check, a different check, accepts 92 of the 100 round-3 Falcon-512 KAT keys (LIMITS.md E3). `Key`'s exact-FFT bounds
  hold only up to keygen's fixed-point rounding (not formalised). Theorem B (`Exec.TheoremB`) takes as premises the
  exact-value checks `‖F̂‖, ‖Ĝ‖ ≤ γF,G` and `αhybrid ≤ γhybrid` of ePrint 2026/1531 Table 5, `αGPV ≤ 1.17` and
  `fG − gF = q`, not the executable track's check; they too hold for a generated key only up to keygen's rounding (not
  formalised).
- SamplerZ is perfect (`hE`, `hM`, `hF`).
- No UF-CMA game is defined: `oa` is any experiment, and the conclusion transfers a success probability.
- Overflow is covered only on the checked values; sums and differences inside split, merge and line 10, products,
  each child's merged `ẑ0`, the root's merged output and the FFTs of `c/q`, `f`, `F` are not covered.
- The computation of the stored tree (ffLDL⋆, reciprocal, rsqrt) is not modelled; `falcon512_leaf` is conditional on
  `hroot`, `hstep`, `hs`. Lemma 8 (16), behind the inner `ℓ̂` bound, is proved on the exact tree of a raw key
  (`Exec.RawKey.trueTree_hybrid`, given `fG − gF = q` and `αhybrid ≤ α`, which no key is proved to satisfy); S7's tree
  is not tied to it.
- Tweak signing (tag 18) is not covered.
- Recovering `z` from the computed FFT form (invFFT and rounding) is not modelled.
- The norm check and restarts are integer code on `z` in `oa` (§7.3 item 4); signers computing `s = (t − z)B̂` in
  floating point are not modelled.
- The size-2 merge must multiply by `±i` exactly (tag 0 cannot hold `i`).
- Assumed (the paper does not specify their computation): `c/q` is within `½` ulp at tag 0, and the twiddle tables
  are within `0.7072·2⁻⁶³` of the exact roots. Not `Arith` instances: Karatsuba products, halve-then-multiply
  splits, truncating retags.
- The model uses the paper's Type 2 64-bit format (§7, centers at tag 21, Table 4); no existing implementation,
  including the paper's Type 2 Python implementation, is shown to meet F's conditions. It is not the paper's 64.64 Type
  1 C implementation (§6) and not the signer of NIST's 2025 FIPS 206 preview, which signed in binary64 floating point.
  NIST has announced plans to specify FN-DSA signing in 64.64 fixed point (pqc-forum, 28 September 2026, as cited in
  ePrint 2026/2431); S7 does not model that chain (S8 models one Type 1 chain, below).
- Falcon-1024 is not covered by S7.

### S8

- The model is the non-split Type 1 chain of ePrint 2026/2431 §3.1 in the scale-first target order, which §5 suggests
  pinning (§5 also recommends the split path, not modelled); it is not a
  chain specified by NIST. The multiply-first order `−(ĉ⊙F̂)/q` of the reference code, c-fn-dsa and the 64.64 C
  prototype fixed-point-c ([DAB26] in 2026/2431) and the split (`t_frac`) path are not modelled.
- No implementation (2026/2431's fxp32.64 signer, fixed-point-c [DAB26]) is shown to meet `sign164`'s operation
  sequence. The model computes every FFT slot; 2026/2431 works over the `n/2` slots with the conjugates implied, which
  agrees with the model only under conjugation-symmetric rounding, and its recommended ties-up rounding is not.
  c-fn-dsa signs in binary64 and is not a Type 1 arithmetic.
- The range checks of F are the model's; deployed signers run none. `falcon512_exact64(n)'` covers fixed-point
  signing without them (F′) under the same model.
- `FTreeP.Real` (every stored `ℓ̂` the FFT of a real polynomial) is a hypothesis: it holds by construction with
  half-spectrum storage or sign-symmetric rounding; full-spectrum storage rounded ties-up can violate it at ties.
  The `ℓ̂` bounds of `FTree` remain checks added by the model.
- Keys (any with `Key`'s bounds `255`, `3500`, two of the modified NTRUGen's checks; they hold up to keygen's rounding),
  the perfect sampler, the stored tree (its computation is not modelled; only the hypothesis `Close δ` of hop B ties it
  to the key), recovering `z` from the computed FFT form (not modelled), the norm check and restarts (integer code on
  `z` in `oa`), the absence of a UF-CMA game and of overflow modelling are as in S7. In 32.64 the checked values fit the
  integer bits on paper; the unchecked even merge inputs, merge sums and the line-10 operand are not covered.
- `falcon512_exact64(n)'` (through `etvDist_F_F'`) assume every auxiliary answer type is inhabited (`Nonempty`).
- Falcon-1024: the per-call and per-experiment centre budgets, the clamp lemma, the two total-variation bounds
  ([above](#s8-at-falcon-1024-tree-depth-10)) and hop A at `λ = 128` (`falcon1024_exact64n'`) and at `λ = 256`
  (`Errors.HopB.falcon1024_exact256'`), both for `K ≤ 2²⁹`. The other limits above (the modelled chain, implementations,
  range checks, `FTreeP.Real`, sampler, stored tree, overflow) apply at Falcon-1024 with `sign164R R64_1024` in place of
  `sign164`. Keys are any with `Key1024`'s bounds `256`, `7365` on the exact FFTs (2026/2431's tuple B with `≤`); no key
  generation is modelled. The `ℓ̂` bounds `32.0001`, `0.9990` are checks added by the model; that the 64-bit twiddle
  tables meet `0.7072·2⁻⁶⁴` at every level, level 9 included, is a hypothesis of `ρ` (as at Falcon-512); for the
  executable tables (`Exec.arithXN 10`) it holds by `#eval` (`twOkN rc 10`, [LIMITS.md](LIMITS.md), E24; for ties to
  even also by kernel evaluation from 0.7.1). `R64_1024 = 2²⁷` is a bound of the proof: in 32.64 the checked values fit
  the integer bits on paper; the unchecked values are not covered.

### Hop B

- Assumed on every signing key (`KeyB.Good δ`): the stored tree is real (`FTreeP.Real`, as in S8) and `Close δ` holds:
  the stored tree within `δ` of the true tree (`‖ℓ̂ − ℓ‖∞ ≤ δ L` at depth `L + 1`, `|σ̄/σ − 1| ≤ 2⁻⁴²` at every
  leaf), and the true leaves in `[1.2778, 1.825]`.
- `δ127` (`2⁻⁵⁸` at the root, `2⁻⁶³` below) is a target value for a key expansion at `p = 127` stored in 64-bit
  words. Hop B formalises no key expansion; the executable track's key expansion (at `64 + xn` fraction bits) is
  tied to `δ127` only by its per-key check, which is `true` for a key by `#eval` only ([LIMITS.md](LIMITS.md)). The
  constants of `δ63` (`0.8123·2⁻⁴⁰` at the root, `0.7072·2⁻⁴¹` below) are numerical estimates, not proved. For
  `δ63`, the leaf condition has the form of `LDL.falcon512_leaf`, which is conditional on its own hypotheses and
  whose tree is not tied to `KeyB.trueTree` in Lean.
- SamplerZ is perfect in every world (`hE`, `hM`, `hF`). The composed theorems take all hypotheses of hop A
  (`falcon512_exact64n'`: `εq = 2⁻⁷⁸`, every auxiliary answer type inhabited) and start from F′; F (with the model's
  range checks) and `εq = 2⁻⁶⁵` are not composed with hop B.
- `K` counts signing-oracle calls (one ffSampling call each, restarts included) along every execution. `K ≤ 2³⁹` is
  hop A's cap; hop B uses it for its clamp costs and the `2⁴⁹` SamplerZ calls of Theorem 2 at `λ = 131`. In hop A it
  enters through the centre budget (`2³⁹·(49·0.54·2⁻³² + 43700·2⁻⁴⁰)² ≤ 2⁻⁹`), the SamplerZ call count of Theorem 2
  and the clamp costs (`2·p(30)·1024K`, `2·p_F(29.9)·1024K ≤ 2⁻¹⁴⁰`); hop B's centre budget at `δ127` is not the
  limit (about `2⁻³⁶·⁵` against `2⁻⁹`).
- The clamp at `y = 30.5` (every SamplerZ answer within `30.5` of its true centre) is a proof device; no signer
  clamps. It costs `≤ 2⁻¹⁴¹` in X and in Y; in the composed theorems the X side is absorbed into
  `T·2⁻¹²⁸ ≥ T·2⁻¹²⁹ + 2⁻¹⁴¹ + 2⁻¹⁴⁰`.
- Not proved: that key expansion gives `Close δ` (at `p = 127` or `p = 63`) for any key (the executable track's check
  implies it per key; no key is proved to pass the check); NTRUSolve (nothing ties `g, G` to `f, F`; `fG − gF = q` is
  not assumed); the range `[1.2778, 1.825]` of the true leaves for these keys (paper §4.1, from `αGPV ≤ 1.17`; for a raw
  key with `fG − gF = q` and `αGPV ≤ 1.17` the true leaves are in `[1.277833696, 1.8205]`,
  `Exec.RawKey.trueTree_gpv512`; not composed with these theorems, and no key is proved to satisfy `αGPV ≤ 1.17`); any
  query bound above `2³⁹` for these theorems (for the executable signer in `Q64.Scope512` on `Q64.Key64_512` keys,
  `Q64.q64Final512` covers `K ≤ 2⁶⁴` signing attempts); and what S8 does not prove.
- Falcon-1024 (`falcon1024_hopB`, `falcon1024_fixed_vs_true(43, 127)`, `falcon1024_hopB259`,
  `falcon1024_fixed_vs_true256(_43, _127)`): the same assumptions on every key (`KeyBP.Good σ1024 δ`). `δ43_1024` and
  `δ127_1024` are candidate tree errors. Hop B formalises no key expansion; the executable track's key expansion at
  Falcon-1024 is tied to them only by its per-key check `Exec.check1024` (`Exec.check1024_sound`), which is `true` for
  77 of the 100 round-3 Falcon-1024 KAT keys at `δ43q_1024` (`xn = 0`) and at `δ127q_1024` (`xn = 32`) by `#eval` only
  ([LIMITS.md](LIMITS.md), E23). The executable attempt `signX` is the model signer of F′ at Falcon-1024
  (`Exec.signX_refines1024`, tables cut at `N = 10`); `Exec.falcon1024_exec_vs_true(256)` state
  `Exec.falcon1024_fixed_vs_true(256)_checked` for the executable signer's world under `AdmN 10 C`, whose table
  condition holds by `#eval` ([LIMITS.md](LIMITS.md), E24; for ties to even also by kernel evaluation from 0.7.1). Its
  integer ranges and words are `Exec.signX_word1024` and `Exec.sign32_eq_sign64_1024` (keys passing
  `checkRange … σ1024q`: at scale-first with the tables `twOkN rc 10` and `W = 19` it follows from `check1024` for
  `i ≥ 31`, `Exec.checkRange_of_check1024`; otherwise it is not proved for any key; by `#eval`, E25, at multiply-first
  it is `true` for the 100 round-3 KAT keys at `i = 64` and `false` at `i = 32`); the word signer (`27 ≤ i ≤ 64`) is
  composed with hop B and the executable SamplerZ in `Exec.falcon1024_exec_word_sampler_vs_true(256)`. The design-space
  equivalences of the signer are stated at Falcon-1024 (`Exec.SignEquiv1024`); their table, stored-tree and key
  conditions hold by `#eval` only ([LIMITS.md](LIMITS.md), E23, E25, E29, E30), except `checkRange` at scale-first at
  `W = 19`, `i ≥ 31`, which follows from `check1024` and the tables (`Exec.checkRange_of_check1024`). The 12 pairs that
  differ have witnesses on KAT keys 0 and 2 whose 21 premises hold by `#eval` only (`Exec.SignWitness1024`, E28); the
  two sampler witnesses are kernel-checked. The reference vectors are stated at Falcon-1024 (`Exec.refVec_sound1024`,
  `Exec.refVec_word1024`, `Exec.refVec_exact1024`); that a vector exists for an input (`refVecB1024 … = some V`), and
  their key and table conditions, hold by `#eval` ([LIMITS.md](LIMITS.md), E23, E24, E33; the table condition for ties
  to even also by kernel evaluation from 0.7.1). The executable SamplerZ's closeness, hop and threshold step hold at
  Falcon-1024 (`Exec.lawZ_close1024`, `Exec.samplerZ_mgf1024`, `Exec.samplerZ_tv1024`, `Exec.sampler_hop1024`,
  `Exec.thresh_sampler1024`, `Exec.thresh_sampler1024_256`), and `Exec.falcon1024_exec_sampler_vs_true(256)` compose
  them with the signer (λ = 256: meaningful only with shift rejection; on keys passing `Exec.check1024`:
  `Exec.falcon1024_exec_sampler_vs_true(256)_checked`, `Exec.sampKey1024Equiv`). Theorem 2 enters at `λ = 128` (hop A)
  and `λ = 131` (hop B) with the Falcon-512 certificates, and at `λ = 256` (hop A) and `λ = 259` (hop B) with
  `certs256`, `certs259`; query bounds above `2²⁹` (composed), `2³⁸` (hop B at `λ = 131`) or `2⁵³` (hop B at `λ = 259`,
  budget `K·s2B1024 41.5 δ ≤ 2⁻¹⁰` a hypothesis) are not covered by these theorems (for the executable signer in
  `Q64.Scope1024` on `Q64.Key64` keys, `Q64.q64Final1024` covers `K ≤ 2⁶⁴` signing attempts).
Open: a proof, for some key, that key expansion gives `Close δ`; NTRUSolve; the range of the true leaves for these keys
(proved for raw keys with `fG − gF = q` and `αGPV ≤ 1.17` in `Exec.HybridTree`, not composed; at Falcon-512 a leaf of
the exact tree is below `σmin` for `αGPV` in `(σ512/(σmin·√q), 1.17]`, `Exec.RawKey.trueTree_gpv512_gap`); the
multiply-first order; the split path; query bounds above `2³⁹` (Falcon-512) and `2²⁹` (Falcon-1024) for the theorems of
this section. The 0.7.0 results are about the executable signer in `Q64.Scope1024` / `Q64.Scope512` on `Q64.Key64` /
`Q64.Key64_512` keys, at `K ≤ 2⁶⁴` signing attempts
([above](#results-at-264-signing-attempts-falcon-1024-and-falcon-512)).

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain and the VCVio commit are pinned (`lean-toolchain`,
`lakefile.lean`, `lake-manifest.json`): VCVio `e7770ef7`, Lean `v4.35.0`.

```sh
lake exe cache get   # optional: download Mathlib's build cache
lake build           # every module, including S7, S8 and hop B (FalconPrecision/Errors, by glob)
lake build Axioms    # guarded #print axioms (test/Axioms.lean, test/S7Axioms.lean, test/ErrorsFalcon1024.lean, the executable-track tests, test/Q64*Axioms.lean and test/ScopeKernel.lean), the 0.5.0 compatibility tests (test/Compat050*.lean), the executable-track tests (every test/Exec*.lean except test/ExecEquivEval.lean, test/ExecEquivEval1024.lean and test/ExecEquivEval1024Sig.lean) and the end-to-end example
```

For release 0.5.0, both commands were run on x86_64 and on aarch64 (Linux, Lean `v4.35.0`, every dependency at its
pinned commit, no previously built module of this repository); every guarded `#print axioms` reports only `propext`,
`Classical.choice` and `Quot.sound`. On both, every `#eval` fact of [LIMITS.md](LIMITS.md) that `lake build Axioms`
does not check (E1, E2, E3, E8, E12, E17) was then re-run as described in [evidence/README.md](evidence/README.md):
each output equals the recorded one (run times excepted; the E8 and E12 runs print nothing), and the vector files
have the sha256 in `SHA256SUMS`.

For release 0.6.0, both commands were run on x86_64 and on aarch64 under the same conditions; every guarded
`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. On both, every `#eval` fact of
[LIMITS.md](LIMITS.md) that `lake build Axioms` does not check (E1, E2, E3, E8, E12, E17, E20, E21, E23, E25, E26, E28,
E33) was then re-run as described in [evidence/README.md](evidence/README.md): each output equals the recorded one (run
times excepted; the E8, E12, E20, E21 and E28 runs print nothing), and the vector files have the sha256 in
`SHA256SUMS`.

For release 0.7.0, both commands were run on x86_64 and on aarch64 under the same conditions; every guarded
`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. On both, every `#eval` fact of
[LIMITS.md](LIMITS.md) that `lake build Axioms` does not check (E1, E2, E3, E8, E12, E17, E20, E21, E23, E25, E26, E28,
E33, E35, E36) was then re-run as described in [evidence/README.md](evidence/README.md): each output equals the
recorded one (run times excepted; the E8, E12, E20, E21 and E28 runs print nothing), and the vector files have the
sha256 in `SHA256SUMS` (on aarch64 from a tree that differs from the release only in the module docstring of
`FalconPrecision/Q64/Target.lean` and in text files).

For release 0.7.1, both commands were run on x86_64: first incrementally on the 0.7.0 build (changed Lean files:
docstrings in nine files under `FalconPrecision/`, `lakefile.lean`, and the new `test/ScopeKernel.lean`), then cold, on
a tree that differs from the release only in this paragraph, with dependencies freshly fetched at their pinned commits
(the checkout of the 0.7.0 fresh-clone test, the same day), every dependency module the build imports compiled from
source (no prebuilt `.olean` in the tree) and nothing fetched by Lake: no warnings, and every guarded `#print axioms`
reports only `propext`, `Classical.choice` and `Quot.sound`. After the cold build, every `#eval` fact listed for 0.7.0
above was re-run: each output equals the recorded one (run times excepted), and the vector files have the sha256 in
`SHA256SUMS`. The closure of the 248 theorems and 7 definitions written with their full names in the first column of the
result tables of 0.7.0's README, and of the four theorems of `test/ScopeKernel.lean`, was accepted by
`lake check --paranoid` (Lean's kernel in paranoid and default mode, lean4lean, nanoda, con-leche, con-ron) and by a
newer nanoda built from its source, with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Theorems the
tables name only in other columns or only with `…`, `*` or parentheses, and `test/EndToEnd.lean`, were not roots of that
check; of these, the 47 written with `…`, `*` or parentheses and the two theorems of `test/EndToEnd.lean` are not in its
closure, and the others were not looked for. The 0.8.0 check below has all of them as roots. 0.7.1 was not built on
aarch64 (0.7.0 was; 0.7.1 changes docstrings and adds one test). Release 0.7.0 was also built from a fresh clone of this
repository with freshly fetched dependencies (every `#eval` fact above reproduced). These checks say nothing about
whether a statement means what the text above says.

For release 0.8.0, both commands were run on x86_64, cold, on a tree that differs from the release only in the text of
`README.md` and `LIMITS.md`, with the dependencies at their pinned commits (the checkout of the 0.7.1 cold build,
without local changes), every dependency module the build imports compiled from source (no prebuilt `.olean` in the
tree) and nothing fetched by Lake: no warnings, and every guarded `#print axioms` reports only `propext`,
`Classical.choice` and `Quot.sound`. After the cold build, every `#eval` fact listed for 0.7.0 above was re-run: each
output equals the recorded one (run times excepted), and the vector files have the sha256 in `SHA256SUMS`. Every public
theorem of 0.7.1 (2237) was restated with its 0.7.1 binders and statement as an `example` proved by the 0.8.0 theorem of
the same name, its arguments passed by name; all 2237 elaborate against 0.8.0 without error. The closure of every public
theorem of the 145 library modules (3003 theorem constants as Lean lists them, generated ones included) and of
`test/Q64GAxioms.lean`, `test/Q64F5Axioms.lean`, `test/ScopeKernel.lean` and `test/EndToEnd.lean` (8), of a named copy
of the end-to-end `example` of `test/EndToEnd.lean`, and of the 7 definitions written with their full names in the first
column of the result tables, was accepted by `lake check --paranoid` (Lean's kernel in paranoid and default mode,
lean4lean, nanoda, con-leche, con-ron) and by a newer nanoda built from its source, with no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. 0.8.0 was not built on aarch64 (the last aarch64 build is 0.7.0's). These checks
say nothing about whether a statement means what the text above says.

## Development

Developed with Claude Code (Anthropic) under the direction of XC0R. Every theorem named above is checked by the
Lean kernel; `lake build` and `lake build Axioms` re-check them without trusting how they were produced.

Changes since 0.2.0 (statements of 0.2.0 unchanged): in 0.3.0, `Errors.FFSamp.Uses` is a `def` over `UsesG`, so its
constructors are `UsesG.pure`, `UsesG.query`, `UsesG.sign`; `ffs`, `splitC`, `mergeC`, `updC` and `join` are defined as
`ffsU` (through `ffsG`), `splitCU`, `mergeCU`, `updCU` and `joinU` at tag 21, so their equation lemmas differ; `InB` and
`InC` are defined through `InBR` and `InCR`. 0.4.0 adds the modules `Errors.HopBCore` and `Errors.HopB` and changes no
earlier module; `test/S7Axioms.lean` guards the four hop B theorems. 0.5.0 adds the modules `Exec.*`
(`FalconPrecision/Exec/`), the tests `test/Exec*.lean` (all but `test/ExecEquivEval.lean` are `Axioms` roots),
`evidence/` and `scripts/`, and changes no earlier module. 0.6.0 adds the modules `Errors.Falcon1024Model`,
`Errors.Falcon1024Abort`, `Errors.Falcon1024HopB`, `Exec.Falcon1024Codec`, `Exec.KeyCheck1024`, `Exec.SignRangeN`,
`Exec.SignRange1024`, `Exec.SignRefine1024`, `Exec.SamplerCloseP`, `Exec.SamplerHop1024`, `Exec.SignWordHop1024`,
`Exec.SampKeyCheck`, `Exec.SignEquiv1024`, `Exec.SignWitness1024`, `Exec.WitnessData1024` and `Exec.RefVec1024`, and the
tests `test/ErrorsFalcon1024.lean`, `test/ExecFalcon1024.lean`, `test/ExecSampler1024.lean`,
`test/ExecSampKeyCheck.lean`, `test/ExecEquiv1024.lean`, `test/Compat050.lean`, `test/Compat050Exec.lean`,
`test/Compat050Defs.lean` (`Axioms` roots) and `test/ExecEquivEval1024.lean`, `test/ExecEquivEval1024Sig.lean`. It adds
the evidence folders `key-check-1024-d43/`, `key-check-1024-d127/`, `range-1024/`, `sampler-1024/` and `vectors-1024/`,
and `scripts/gen_evidence_runs.py` also writes the runs from `falcon1024-KAT.rsp` and the Falcon-1024 SamplerZ trace.
Earlier modules are generalised in the size: some 0.5.0 definitions and theorems gained size or threshold parameters,
and every 0.5.0 theorem statement still elaborates and is proved as stated (checked before release by 1133 examples
generated from the 0.5.0 sources). Declarations moved from `Exec.SamplerClose` to `Exec.SamplerCloseP` and from
`Exec.SignRange` to `Exec.SignRangeN`, which the old modules import publicly; `FTree.Real` and `KeyB.gram00`,
`KeyB.gram10`, `KeyB.gram11` are now `FTreeP.Real` and `KeyBP.gram00`, `KeyBP.gram10`, `KeyBP.gram11` (dot notation such
as `T.Real`, `k.gram00` is unchanged); `FTree`, `Key`, `KeyB`, `KeyB.Good`, `UsesG` and `Swap` are abbreviations of the
size-generic `FTreeP`, `KeyP`, `KeyBP`, `KeyBP.Good`, `UsesGP`, `SwapP`, whose constructors keep their 0.5.0 names;
their projections and recursors are named after the generic type (`KeyP.f`, `KeyBP.toKey`, `FTreeP.rec`), and
generalised declarations take new implicit arguments, which matters only for `@` applications. 0.7.0 adds the modules
`Q64.ApproxExp48`, `Q64.Assembly`, `Q64.BBound`, `Q64.BDepth`, `Q64.BKey`, `Q64.BRun`, `Q64.Calls`, `Q64.Check64Sound`,
`Q64.Check64Sound512`, `Q64.Embed`, `Q64.Embed512`, `Q64.Final1024`, `Q64.Final512`, `Q64.Lin`, `Q64.Mixture`, `Q64.Mu`,
`Q64.MuCheck`, `Q64.OutOfRange`, `Q64.PerCall`, `Q64.R0`, `Q64.R0_512`, `Q64.Reductions`, `Q64.Runs`, `Q64.SamplerHS`,
`Q64.SamplerHS512`, `Q64.SamplerTab`, `Q64.SamplerTail`, `Q64.Stopped`, `Q64.Tail`, `Q64.Tail512`, `Q64.Target`,
`Q64.Target512`, `Q64.TargetG`, `Q64.Weights` (`FalconPrecision/Q64/`), `Exec.Check64` and `Exec.Check64G`, and the
tests `test/Q64Axioms.lean`, `test/Q64BAxioms.lean`, `test/Q64CAxioms.lean`, `test/Q64EAxioms.lean`,
`test/Q64FAxioms.lean`, `test/Q64F5Axioms.lean`, `test/Q64GAxioms.lean`, `test/Q64HAxioms.lean`, `test/Q64KAxioms.lean`,
`test/Q64SAxioms.lean`, `test/Q64TAxioms.lean` (`Axioms` roots). It adds the evidence folders `key-check64-1024/` and
`key-check64-512/`, and `scripts/gen_evidence_runs.py` also writes their runs from `falcon1024-KAT.rsp` and
`falcon512-KAT.rsp`. In earlier modules it adds `Errors.GaussTail.tail_le_falcon` (`kappa_falcon` is proved from it) and
changes two docstrings (`Errors.Falcon1024HopB`, `Exec.SamplerHop1024`); every 0.5.0 and 0.6.0 theorem statement still
elaborates and is proved as stated (checked before release by examples generated from the 0.5.0 sources and from the
0.6.0 sources). 0.7.1 adds the test `test/ScopeKernel.lean` (an `Axioms` root). 0.8.0 adds the modules
`Errors.LDLHybrid`, `Exec.HybridTree`, `Exec.RangeOfCheck`, `Exec.RangeOfCheck1024`, `Exec.SignRangeP`,
`Exec.RangeOfCheckYes`, `Exec.WordHopOfCheck`, `Exec.ExpandErr`, `Exec.ExpandErrTree`, `Exec.StoreReal`,
`Exec.RootBound`, `Exec.SignCore` and `Exec.TheoremB`, and the tests `test/ExecRangeOfCheck.lean`,
`test/ExecHybridTree.lean`, `test/ExecRangeOfCheckYes.lean`, `test/ExecExpandErr.lean`, `test/ExecStoreReal.lean` and
`test/ExecTheoremB.lean` (`Axioms` roots). In earlier modules it adds lemmas and one definition (`Errors.LDL.hm_le_am`,
`Errors.LDL.one_div_hm`, `Errors.LDL.one_div_am_le`; `Exec.Cx.nUB_le_norm_add`, `Exec.Cx.nUB_le_of_nsq`;
`Exec.RawKey.fgNormSq`, `Exec.RawKey.g00_eq_fgNormSq`, `Exec.RawKey.fgNormSq_pos`; `Exec.foldl_max_le`, `Exec.nmax_le`,
`Exec.nmax_nonneg`), shortens the proofs of `Exec.root_premises` (with the `fgNormSq` lemmas) and `Exec.ffldl_inv` (with
`Errors.HopB.splitE_am_hm`; `Q64.Weights` now imports `Errors.LDLHybrid`), and changes docstrings in `Errors.SignModel`,
`Errors.FFSampModel`, `Errors.Falcon1024Model`, `Errors.FalconProved`, `Errors.HopB`, `Errors.LDLStep`,
`Exec.SignRange`, `Exec.SignRange1024`, `Exec.SignWordHop`, `Exec.SignWordHop1024`, `Exec.SignEquiv1024` and
`Exec.SampKeyCheck`; no earlier statement changes.

## Acknowledgements

Developed with the assistance of Claude models (Anthropic).

## License

Apache 2.0, as VCVio and Mathlib. Some files contain values from the Falcon round-3 submission package (its
known-answer-test file and specification test vectors); their source and terms are in [NOTICE](NOTICE).
