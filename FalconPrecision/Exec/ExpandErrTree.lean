/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Exec.ExpandErr

/-! # The stored key tree at 64 fraction bits against exact ffLDL⋆

`CTree.NearT εN ρ T U`: every factor of a node of type `CTree f (L + 1)` of `T` within `εN L` of
the factor of `U`, every leaf of `T` within relative `ρ` of the leaf of `U`.

`ldlC_near` (the inner levels): if a computed real diagonal `D` has relative error `ρ` against an
exact `De` with values in `[lo, hi]` (`RealIn`), the child tree `ldlC` of the split of `D` is
`NearT` the exact child tree `ffldl` of the split of `De`, with factor error `εI` and leaf error
`ρL`, when `ρ + (L + 1)·c ≤ ρm` and the budget `XBudget` holds: per level the relative error grows
by `c` (`xstep_rel`: `am_rel`, `hm_rel` and the step errors of `Exec.ExpandErr`). This proves the
content of the step premise `hstep` of `tree_rel` (`ε = c·lo`) for the executable computation,
directly on the tree (`tree_rel` is not instantiated).

`expandC_near` (the whole tree, every size `2^(L+1)`, every rounding rule, both division modes,
both root modes): for a raw key with `fG - gF = q` (`ntruB`), αhybrid ≤ α (`HybridLe α`, ePrint
2026/1531 eq. (7)), FFT tables within `0.7072·2⁻⁶⁴` (`twOkN P.rc (L + 1)`), exact FFT bounds
`‖f̂‖, ‖ĝ‖ ≤ Bf`, `‖F̂‖, ‖Ĝ‖ ≤ BF` and an exact root factor bound `‖g10/g00‖ ≤ Λ0` (the bound of
ePrint 2026/1531 eq. (40) or γroot), the stored tree `expandC P 64 k σq` is `NearT` the true
tree `k.trueTree σq` with root factor error `εR` and inner factor error `εI`, under the budgets
`XRootBudget` and `XBudget`: this gives the root relative error `ρ0` (the content of
`tree_rel`'s `hroot`) from the FFT error `fftC_err`, `xgram00_rel` and `xrootD_ntru_err` /
`xrootD_plain_err` (`expandC_rootRel`). `storeC_near`: the same for `storeC P 0` (64 fraction
bits, NIST's format).

Instances (budgets checked by `norm_num`): `storeC_near512` (Falcon-512, α = 4, every mode) and
`storeC_near1024` (Falcon-1024, `α² ≤ 2¹⁹/q`, every mode), with `‖f̂‖, ‖ĝ‖ ≤ Bf` from `HybridLe`
(`RawKey.norm_fft_le_of_hybridLe`, ePrint 2026/1531 §8.3 item 2). `falcon512_leaf`'s `hroot`
(`2⁻⁴⁵`) and `hstep` (`2⁻³⁵`) are not met at these constants (Falcon-512: `ρ0 = 4·10⁻⁷`,
`c·lo = 2·10⁻¹¹·q/16`). With ePrint 2026/1531 Lemma 8 (`RawKey.trueTree_hybrid`) and the leaf range
from αGPV ≤ 1.17 (`RawKey.trueTree_gpv_leafIn`) they give `CTree.Ok` of the stored tree
(`storeC_ok512`, `storeC_ok1024`) at `σlo ≤ 1.2778·(1 - 2·10⁻⁶)`, resp. `σlo ≤ 1.2982·(1 - 7·10⁻⁵)`:
below SamplerZ's σmin (`1.277833697`, resp. `1.298280334`), so the thresholds of `SignCore` and of
`Exec.RangeOfCheckYes` (any `σlo ≥ 0`), not `check`'s / `check1024`'s default `σlo`. This is the
kernel-checked counterpart, for this executable key expansion, of ePrint 2026/1531's partly
empirical precision analysis (abstract item 2; §7.5, Figs. 7-8, pp. 40-41).

Not proved here: `‖g10/g00‖ ≤ Λ0` for a key (a hypothesis here; `Exec.RootBound` proves eq. (40));
`‖F̂‖, ‖Ĝ‖ ≤ BF` (the Yes check of 2026/1531 §8.4, a premise); that any key satisfies `ntruB`,
`HybridLe`, `GpvLe`; `twOkN` (decided by evaluation, kernel-checked for ties to even in
`test/ScopeKernel.lean`); `CTree.Ok` at `check`'s default `σlo` (σmin); `okB = true` (the converse
of `ok_of_okB`); `realB` (`Exec.StoreReal`) and the ball tests (`normLeB`, `radOkB`) of `check`, so
not that a key passes `check`; `n > 0`; word sizes (unbounded `Int`). -/

@[expose] public section

namespace FalconPrecision.Exec

open FalconPrecision.Errors.FFTRec FalconPrecision.Errors.FFTDef FalconPrecision.Errors.FFSamp
  FalconPrecision.Errors.HopB FalconPrecision.Errors.LDL FalconPrecision.Errors.Fixed
  ComplexConjugate

/-- Every factor of a node of type `CTree f (L + 1)` within `εN L` of `U`'s, every leaf within
relative `ρ` of `U`'s. -/
def CTree.NearT {f : ℕ} (εN : ℕ → ℝ) (ρ : ℝ) : {L : ℕ} → CTree f L → LTree L → Prop
  | _, .leaf s, .leaf σ => |s.toReal - σ| ≤ ρ * σ
  | L + 1, .node ℓ T0 T1, .node ℓ' U0 U1 =>
    (∀ o, ‖(ℓ o).toC - ℓ' o‖ ≤ εN L) ∧ T0.NearT εN ρ U0 ∧ T1.NearT εN ρ U1

theorem CTree.nearT_node {f L : ℕ} {εN : ℕ → ℝ} {ρ : ℝ} {ℓ : Out (L + 1) → Cx f}
    {T0 T1 : CTree f L} {ℓ' : Out (L + 1) → ℂ} {U0 U1 : LTree L}
    (h : ∀ o, ‖(ℓ o).toC - ℓ' o‖ ≤ εN L) (h0 : T0.NearT εN ρ U0) (h1 : T1.NearT εN ρ U1) :
    (CTree.node ℓ T0 T1).NearT εN ρ (.node ℓ' U0 U1) :=
  ⟨h, h0, h1⟩

/-- The inner budget: computed diagonals in `[lo/2, 2hi]`, the split error `E₁`, the per-level
growth `c` of the relative error (`c·lo` bounds the step error of `xsplit_hm_err`), the factor
error `εI` (`xsplit_factor_err` at `ρm`), the leaf error `ρL` (`xleaf_err` at `ρm`). -/
structure XBudget (σq : ℚ) (lo hi ρm c εI ρL E₁ sl sh : ℝ) : Prop where
  lo_pos : 0 < lo
  lo_le : lo ≤ hi
  ρm_le : ρm ≤ 1 / 4
  σ_pos : 0 < (σq : ℝ)
  hE : 4 / 2 ^ 64 + 7072 / 10000 / 2 ^ 64 * (2 * hi) ≤ E₁
  hE₁ : E₁ ≤ lo / 2 / 1024
  hu : 1 / 2 ^ 64 ≤ lo / 2 / 1024
  hc : 201 / 100 * (1 / 2 ^ 64 + E₁) + ((2 * hi + E₁) ^ 2 + 3) / 2 ^ 64 + 4 / 2 ^ 64 / (lo / 2) ≤
    c * lo
  hεI : 2 * ρm + 2 * (E₁ + 1 / 2 ^ 64) / (lo / 2) + (2 * hi + E₁ + 2) / 2 ^ 64 ≤ εI
  sl_pos : 0 < sl
  sl_sq : sl ^ 2 ≤ lo
  sh_nonneg : 0 ≤ sh
  sh_sq : hi ≤ sh ^ 2
  hτ : ρm + 1 / 2 ^ 64 / sl ≤ 1 / 2
  hρL : 2 * (ρm + 1 / 2 ^ 64 / sl + 1 / 2 ^ 64 / σq) + 1 / 2 ^ 64 * sh / σq ≤ ρL

theorem XBudget.c_pos {σq : ℚ} {lo hi ρm c εI ρL E₁ sl sh : ℝ}
    (B : XBudget σq lo hi ρm c εI ρL E₁ sl sh) : 1 / 2 ^ 64 ≤ c * lo ∧ 0 < c := by
  have hE0 : 0 ≤ E₁ := by linarith [B.hE, B.lo_pos, B.lo_le]
  have h1 : 1 / 2 ^ 64 ≤ c * lo := by
    have : (0 : ℝ) ≤ ((2 * hi + E₁) ^ 2 + 3) / 2 ^ 64 + 4 / 2 ^ 64 / (lo / 2) := by
      have := B.lo_pos
      exact add_nonneg (by positivity) (div_nonneg (by positivity) (by linarith [this]))
    linarith [B.hc]
  exact ⟨h1, pos_of_mul_pos_left ((by positivity : (0 : ℝ) < 1 / 2 ^ 64).trans_le h1)
    B.lo_pos.le⟩

/-- The exact factor of a split of a real `D`: `conj b/a = ζ·(x - y)/(x + y)`. -/
theorem splitE_factor {L : ℕ} {D : Out (L + 1) → ℂ} (hr : ∀ x, (D x).im = 0)
    (hp : ∀ x, 0 < (D x).re) (o : Out L) :
    conj ((splitE D).2 o) / (splitE D).1 o = zeta L o * ((((D (o, false)).re -
      (D (o, true)).re) / ((D (o, false)).re + (D (o, true)).re) : ℝ) : ℂ) := by
  have hx : D (o, false) = ((D (o, false)).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact hr _)
  have hy : D (o, true) = ((D (o, true)).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact hr _)
  have key : ∀ x y : ℝ, x + y ≠ 0 → conj (conj (zeta L o) / 2 * ((x : ℂ) - y)) /
      (((x : ℂ) + y) / 2) = zeta L o * (((x - y) / (x + y) : ℝ) : ℂ) := fun x y h => by
    have : (x : ℂ) + y ≠ 0 := by exact_mod_cast h
    rw [map_mul, map_div₀, Complex.conj_conj, map_ofNat, map_sub, Complex.conj_ofReal,
      Complex.conj_ofReal]
    push_cast
    field_simp
  change conj (conj (zeta L o) / 2 * (D (o, false) - D (o, true))) /
    ((D (o, false) + D (o, true)) / 2) = _
  conv_lhs => rw [hx, hy]
  exact key _ _ (by linarith [hp (o, false), hp (o, true)])

section Inner

variable (P : XChoices) (σq : ℚ) {N : ℕ} (htw : twOkN P.rc N = true)
  {lo hi ρm c εI ρL E₁ sl sh : ℝ} (B : XBudget σq lo hi ρm c εI ρL E₁ sl sh)
include htw B

/-- **One inner step** (ePrint 2026/1531 Alg. 5 l. 8-11, executable): for `D` real with relative
error `ρ` against `De` real in `[lo, hi]` and `ρ + c ≤ ρm`, both child diagonals (`a`, `D11`) are
real with relative error `ρ + c`, and every factor is within `εI` of the exact one. -/
theorem xstep_rel {M : ℕ} (hM : M < N) (D : Out (M + 1) → Cx 64) (De : Out (M + 1) → ℂ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ + c ≤ ρm) (hDe : RealIn lo hi De) (hD : ∀ x, (D x).im.m = 0)
    (hr : ∀ x, |(D x).re.toReal - (De x).re| ≤ ρ * (De x).re) :
    (∀ o, ((splitC P 64 M D).1 o).im.m = 0 ∧
      |((splitC P 64 M D).1 o).re.toReal - ((splitE De).1 o).re| ≤
        (ρ + c) * ((splitE De).1 o).re) ∧
    (∀ o, (d11C P 64 M (splitC P 64 M D).1 (fun o => ((splitC P 64 M D).2 o).conjg)
        (splitC P 64 M D).1 o).im.m = 0 ∧
      |(d11C P 64 M (splitC P 64 M D).1 (fun o => ((splitC P 64 M D).2 o).conjg)
          (splitC P 64 M D).1 o).re.toReal -
        ((splitE De).1 o - conj ((splitE De).2 o) * conj (conj ((splitE De).2 o)) /
          (splitE De).1 o).re| ≤
        (ρ + c) * ((splitE De).1 o - conj ((splitE De).2 o) * conj (conj ((splitE De).2 o)) /
          (splitE De).1 o).re) ∧
    ∀ o, ‖((((splitC P 64 M D).2 o).conjg).divR P.rm P.dm ((splitC P 64 M D).1 o).re).toC -
      conj ((splitE De).2 o) / (splitE De).1 o‖ ≤ εI := by
  obtain ⟨hcu, hc0⟩ := B.c_pos
  have hlo := B.lo_pos
  have hρm := B.ρm_le
  have hρ2 : ρ ≤ 1 / 2 := by linarith [hρ, hρm, hc0]
  have hDr : ∀ x, (De x).im = 0 := fun x => (hDe x).1
  have hDp : ∀ x, 0 < (De x).re := fun x => hlo.trans_le (hDe x).2.1
  have hbnd : ∀ x, lo / 2 ≤ (D x).re.toReal ∧ (D x).re.toReal ≤ 2 * hi := fun x => by
    have h := abs_le.1 (hr x)
    have h1 := (hDe x).2.1
    have h2 := (hDe x).2.2
    have h3 : ρ * (De x).re ≤ (De x).re / 2 := by
      linarith [mul_le_mul_of_nonneg_right hρ2 (hDp x).le]
    constructor <;> linarith [h.1, h.2, h1, h2, h3, hlo]
  have hl2 : 0 < lo / 2 := by linarith [hlo]
  refine ⟨fun o => ?_, fun o => ?_, fun o => ?_⟩ <;>
    obtain ⟨hae, hdx, -⟩ := splitE_am_hm hDr hDp o
  · obtain ⟨hi1, h1⟩ := xhalf_add_err P.rm (hD (o, false)) (hD (o, true))
    have ham := am_rel ρ _ _ _ _ (hr (o, false)) (hr (o, true))
    have hm := am_mem lo hi _ _ (hDe (o, false)).2 (hDe (o, true)).2
    simp only [splitC, memo_eq, hae, Complex.ofReal_re]
    refine ⟨hi1, ?_⟩
    unfold RelClose at ham
    have k := hcu.trans (mul_le_mul_of_nonneg_left hm.1 hc0.le)
    have k1 := abs_le.1 h1
    have k2 := abs_le.1 ham
    rw [abs_le]
    constructor <;> linarith [k, k1, k2]
  · have hz := tws_errN htw hM o
    obtain ⟨hi1, h1⟩ := xsplit_hm_err P.rm P.dm (hD (o, false)) (hD (o, true)) (norm_zeta M o) hz
      hl2 (hbnd _) (hbnd _) B.hE B.hE₁ B.hu
    have hhm := hm_rel ρ _ _ _ _ hρ0 (by linarith [hρ2]) (hDp _) (hDp _) (hr (o, false))
      (hr (o, true))
    have hm := hm_mem lo hi _ _ hlo (hDe (o, false)).2 (hDe (o, true)).2
    simp only [d11C, splitC, memo_eq, hdx, Complex.ofReal_re]
    refine ⟨hi1, ?_⟩
    unfold RelClose at hhm
    have k := B.hc.trans (mul_le_mul_of_nonneg_left hm.1 hc0.le)
    have k1 := abs_le.1 h1
    have k2 := abs_le.1 hhm
    rw [abs_le]
    constructor <;> linarith [k, k1, k2]
  · have hz := tws_errN htw hM o
    have h := xsplit_factor_err P.rm P.dm (hD (o, false)) (hD (o, true)) (norm_zeta M o) hz
      hl2 (hbnd _) (hbnd _) B.hE (by linarith [B.hu, hlo]) (hDp _) (hDp _) hρ2 (hr (o, false))
      (hr (o, true))
    simp only [splitC, memo_eq]
    rw [splitE_factor hDr hDp o]
    refine h.trans ?_
    linarith [B.hεI, hρ, hc0]

/-- **The inner levels** (the content of `tree_rel`'s `hstep` for `ldlC`): for `D` real with
relative error `ρ` against `De` real in `[lo, hi]` and `ρ + (L + 1)·c ≤ ρm`, the child tree `ldlC`
of the split of `D` (both child calls of `ldlC` have this shape) is `NearT` the exact child
`ffldl`. -/
theorem ldlC_near (εN : ℕ → ℝ) : ∀ (L : ℕ), L < N → (∀ j < L, εI ≤ εN j) →
    ∀ (D : Out (L + 1) → Cx 64) (De : Out (L + 1) → ℂ) (ρ : ℝ), 0 ≤ ρ →
    ρ + ((L : ℝ) + 1) * c ≤ ρm → RealIn lo hi De → (∀ x, (D x).im.m = 0) →
    (∀ x, |(D x).re.toReal - (De x).re| ≤ ρ * (De x).re) →
    (ldlC P 64 L (splitC P 64 L D).1 (fun o => ((splitC P 64 L D).2 o).conjg)
        (splitC P 64 L D).1 σq).NearT εN ρL
      (ffldl σq L (splitE De).1 (fun o => conj ((splitE De).2 o)) (splitE De).1)
  | 0, hL, _, D, De, ρ, hρ0, hρ, hDe, hD, hr => by
    obtain ⟨hc, -, -⟩ := xstep_rel P σq htw B hL D De hρ0 (by simpa using hρ) hDe hD hr
    obtain ⟨-, hrel⟩ := hc ()
    have hA := (splitE_ldl_mem B.lo_pos hDe).1 ()
    have hc0 := B.c_pos.2
    have hrel' : |((splitC P 64 0 D).1 ()).re.toReal - ((splitE De).1 ()).re| ≤
        ρm * ((splitE De).1 ()).re := by
      refine hrel.trans (mul_le_mul_of_nonneg_right (by simpa using hρ)
        (B.lo_pos.le.trans hA.2.1))
    have h := xleaf_err P.rm P.rc σq _ B.σ_pos hrel' hA.2.1 hA.2.2 B.sl_pos B.sl_sq B.sh_nonneg
      B.sh_sq B.hτ
    have hp : 0 ≤ (σq : ℝ) / √((splitE De).1 ()).re := by have := B.σ_pos; positivity
    exact h.trans (mul_le_mul_of_nonneg_right B.hρL hp)
  | L + 1, hL, hε, D, De, ρ, hρ0, hρ, hDe, hD, hr => by
    have hc0 := B.c_pos.2
    obtain ⟨ha, hd, hl⟩ := xstep_rel P σq htw B hL D De hρ0 (by
      push_cast at hρ; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hc0.le]) hDe
      hD hr
    have m := splitE_ldl_mem B.lo_pos hDe
    have hρ' : ρ + c + ((L : ℝ) + 1) * c ≤ ρm := by push_cast at hρ; linarith [hρ]
    refine CTree.nearT_node (fun o => ?_)
      (ldlC_near εN L (by omega) (fun j hj => hε j (by omega)) _ _ (ρ + c) (by positivity) hρ'
        m.1 (fun o => (ha o).1) fun o => (ha o).2)
      (ldlC_near εN L (by omega) (fun j hj => hε j (by omega)) _ _ (ρ + c) (by positivity) hρ'
        m.2.1 (fun o => (hd o).1) fun o => (hd o).2)
    rw [memo_eq]
    exact (hl o).trans (hε L (by omega))

end Inner

/-! ## The root -/

theorem RawKey.g11_eq_normSq {logn : ℕ} (k : RawKey logn) (o : Out logn) :
    k.g11 o = ((‖fftZ k.G o‖ ^ 2 + ‖fftZ k.F o‖ ^ 2 : ℝ) : ℂ) := by
  simp only [RawKey.g11, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

theorem RawKey.d11_re {logn : ℕ} (k : RawKey logn) (o : Out logn) :
    (k.g11 o - k.g10 o * conj (k.g10 o) / k.g00 o).re =
      (‖fftZ k.G o‖ ^ 2 + ‖fftZ k.F o‖ ^ 2) - ‖k.g10 o‖ ^ 2 / k.fgNormSq o := by
  rw [k.g11_eq_normSq, k.g00_eq_fgNormSq, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.ofReal_re]

/-- `‖f̂‖, ‖ĝ‖ ≤ B` from αhybrid ≤ α when `q·α² ≤ B²`: `‖f̂‖² + ‖ĝ‖² = u ≤ q·α²` (ePrint 2026/1531
§8.3 item 2). -/
theorem RawKey.norm_fft_le_of_hybridLe {logn : ℕ} (k : RawKey logn) {α B : ℝ}
    (hk : k.HybridLe α) (hB0 : 0 ≤ B) (hB : 12289 * α ^ 2 ≤ B ^ 2) (o : Out logn) :
    ‖fftZ k.f o‖ ≤ B ∧ ‖fftZ k.g o‖ ≤ B := by
  have h := (le_max_left _ _).trans (hk o)
  rw [RawKey.fgNormSq, div_le_iff₀ (by norm_num : (0 : ℝ) < 12289)] at h
  have hf := sq_nonneg ‖fftZ k.f o‖
  have hg := sq_nonneg ‖fftZ k.g o‖
  exact ⟨(pow_le_pow_iff_left₀ (norm_nonneg _) hB0 two_ne_zero).1 (by linarith [h, hB, hg]),
    (pow_le_pow_iff_left₀ (norm_nonneg _) hB0 two_ne_zero).1 (by linarith [h, hB, hf])⟩

/-- The root budget at size `2^N`: FFT errors `Ef`, `EF` (`fftC_err`), the relative error `ρ00`
of `g00` (`xgram00_rel`), the errors `E10`, `E11` of `g10`, `g11`, the root factor error `εR`
(`xrootL_err`), and the relative error `ρ0` of both root diagonals (`xrootD_ntru_err` in mode
`ntru`, `xrootD_plain_err` in mode `plain`). -/
structure XRootBudget (root : RootMode) (N : ℕ) (lo hi Bf BF Λ0 Ef EF κ ρ00 ρ0 E10 E11 εR : ℝ) :
    Prop where
  Bf_nonneg : 0 ≤ Bf
  BF_nonneg : 0 ≤ BF
  hEf : 4 ^ N * (7072 / 10000 / 2 ^ 64 * Bf + 4 / 2 ^ 64) ≤ Ef
  hEF : 4 ^ N * (7072 / 10000 / 2 ^ 64 * BF + 4 / 2 ^ 64) ≤ EF
  κ_nonneg : 0 ≤ κ
  hκ : 2 ≤ κ ^ 2 * lo
  h00 : 2 * Ef * κ + (2 * Ef ^ 2 + 4 / 2 ^ 64) / lo ≤ ρ00
  ρ00_le : ρ00 ≤ 1 / 2
  ρ00_ρ0 : ρ00 ≤ ρ0
  hE10 : 2 * (BF * Ef + Bf * EF + EF * Ef) + 8 / 2 ^ 64 ≤ E10
  hE11 : 4 * EF * BF + 2 * EF ^ 2 + 4 / 2 ^ 64 ≤ E11
  hR : 2 * (E10 / lo + Λ0 * ρ00) + (Λ0 * hi + E10 + 2) / 2 ^ 64 ≤ εR
  hDn : root = .ntru → 2 * ρ00 + (12289 ^ 2 + 2) / 2 ^ 64 / lo ≤ ρ0
  hDp : root = .plain → (E11 + 2 * ((2 * Λ0 + E10 / lo) * E10 + 2 / 2 ^ 64 / lo) +
    2 * (2 * BF ^ 2) * ρ00 + (hi * (2 * BF ^ 2) + (2 * Λ0 * hi + E10) * E10 + 3) / 2 ^ 64) / lo ≤
      ρ0

/-- **The root of `expandC_near`**: for a raw key with `fG - gF = q`, αhybrid ≤ α, tables
`twOkN P.rc (L + 1)`, exact bounds `‖f̂‖, ‖ĝ‖ ≤ Bf`, `‖F̂‖, ‖Ĝ‖ ≤ BF`, `‖g10/g00‖ ≤ Λ0` and the
budget `XRootBudget`, the computed `g00` is real with relative error `ρ00`, the computed `g10` is
within `E10`, and the computed root `D11` (mode `plain`: `d11C`; mode `ntru`: `q²/g00`) is real with
relative error `ρ0` against the exact `g00`, `g10`, `D11`. -/
theorem expandC_rootRel (P : XChoices) {L : ℕ} (k : RawKey (L + 1))
    {α Bf BF Λ0 Ef EF κ ρ00 ρ0 E10 E11 εR : ℝ}
    (htw : twOkN P.rc (L + 1) = true) (hn : ntruB k = true) (hα : 0 < α) (hk : k.HybridLe α)
    (hf : ∀ o, ‖fftZ k.f o‖ ≤ Bf) (hg : ∀ o, ‖fftZ k.g o‖ ≤ Bf) (hF : ∀ o, ‖fftZ k.F o‖ ≤ BF)
    (hG : ∀ o, ‖fftZ k.G o‖ ≤ BF) (hroot : ∀ o, ‖k.g10 o / k.g00 o‖ ≤ Λ0)
    (R : XRootBudget P.root (L + 1) (12289 / α ^ 2) (12289 * α ^ 2) Bf BF Λ0 Ef EF κ ρ00 ρ0 E10
      E11 εR) :
    (∀ x, ((gramC P 64 k).1 x).im.m = 0 ∧
      |((gramC P 64 k).1 x).re.toReal - (k.g00 x).re| ≤ ρ00 * (k.g00 x).re) ∧
    (∀ x, ‖((gramC P 64 k).2.1 x).toC - k.g10 x‖ ≤ E10) ∧
    (P.root = .plain → ∀ x, (d11C P 64 (L + 1) (gramC P 64 k).1 (gramC P 64 k).2.1
        (gramC P 64 k).2.2 x).im.m = 0 ∧
      |(d11C P 64 (L + 1) (gramC P 64 k).1 (gramC P 64 k).2.1 (gramC P 64 k).2.2 x).re.toReal -
        (k.g11 x - k.g10 x * conj (k.g10 x) / k.g00 x).re| ≤
        ρ0 * (k.g11 x - k.g10 x * conj (k.g10 x) / k.g00 x).re) ∧
    (P.root = .ntru → ∀ x, ((memo (L + 1) fun o => (Cx.ofInt (12289 ^ 2) : Cx 64).divR P.rm P.dm
        ((gramC P 64 k).1 o).re) x).im.m = 0 ∧
      |((memo (L + 1) fun o => (Cx.ofInt (12289 ^ 2) : Cx 64).divR P.rm P.dm
        ((gramC P 64 k).1 o).re) x).re.toReal -
        (k.g11 x - k.g10 x * conj (k.g10 x) / k.g00 x).re| ≤
        ρ0 * (k.g11 x - k.g10 x * conj (k.g10 x) / k.g00 x).re) := by
  have hlo : (0 : ℝ) < 12289 / α ^ 2 := by positivity
  have h00 := (k.hybridLe_iff hn hα).1 hk
  have h11 := k.d11_realIn hn hα hk
  have hEf0 : 0 ≤ Ef := le_trans (mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (by norm_num) R.Bf_nonneg) (by norm_num))) R.hEf
  have hEF0 : 0 ≤ EF := le_trans (mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (by norm_num) R.BF_nonneg) (by norm_num))) R.hEF
  have hρ00 : 0 ≤ ρ00 := le_trans (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hEf0)
    R.κ_nonneg) (div_nonneg (by positivity) hlo.le)) R.h00
  have ef : ∀ o, ‖(fftC P 64 (L + 1) k.f o).toC - fftZ k.f o‖ ≤ Ef := fun o =>
    (fftC_err P htw Bf le_rfl k.f hf o).trans R.hEf
  have eg : ∀ o, ‖(fftC P 64 (L + 1) k.g o).toC - fftZ k.g o‖ ≤ Ef := fun o =>
    (fftC_err P htw Bf le_rfl k.g hg o).trans R.hEf
  have eF : ∀ o, ‖(fftC P 64 (L + 1) k.F o).toC - fftZ k.F o‖ ≤ EF := fun o =>
    (fftC_err P htw BF le_rfl k.F hF o).trans R.hEF
  have eG : ∀ o, ‖(fftC P 64 (L + 1) k.G o).toC - fftZ k.G o‖ ≤ EF := fun o =>
    (fftC_err P htw BF le_rfl k.G hG o).trans R.hEF
  have e00 : ∀ o, (k.g00 o).re = k.fgNormSq o := fun o => by
    rw [k.g00_eq_fgNormSq, Complex.ofReal_re]
  have hG00 : ∀ x, ((gramC P 64 k).1 x).im.m = 0 ∧
      |((gramC P 64 k).1 x).re.toReal - (k.g00 x).re| ≤ ρ00 * (k.g00 x).re := fun x => by
    obtain ⟨hi, h⟩ := xgram_sq_err P.rm _ _ _ _ (eg x) (ef x)
    have e : (k.g00 x).re = ‖fftZ k.g x‖ ^ 2 + ‖fftZ k.f x‖ ^ 2 := by
      rw [e00, RawKey.fgNormSq, add_comm]
    have hl := (h00 x).2.1
    rw [e] at hl ⊢
    simp only [gramC, memo_eq]
    exact ⟨hi, xgram00_rel h hlo hl R.κ_nonneg R.hκ hEf0 R.h00⟩
  have hG10 : ∀ x, ‖((gramC P 64 k).2.1 x).toC - k.g10 x‖ ≤ E10 := fun x => by
    simp only [gramC, memo_eq]
    exact (xgram10_err P.rm _ _ _ _ _ _ _ _ (eG x) (eg x) (eF x) (ef x) (hG x) (hF x) (hg x)
      (hf x)).trans R.hE10
  have hG11 : ∀ x, ((gramC P 64 k).2.2 x).im.m = 0 ∧
      |((gramC P 64 k).2.2 x).re.toReal - (‖fftZ k.G x‖ ^ 2 + ‖fftZ k.F x‖ ^ 2)| ≤ E11 :=
    fun x => by
    obtain ⟨hi, h⟩ := xgram_sq_err P.rm _ _ _ _ (eG x) (eF x)
    simp only [gramC, memo_eq]
    refine ⟨hi, h.trans ?_⟩
    have := mul_le_mul_of_nonneg_left (add_le_add (hG x) (hF x)) (by positivity : 0 ≤ 2 * EF)
    linarith [R.hE11]
  have hd : ∀ o, |((gramC P 64 k).1 o).re.toReal - k.fgNormSq o| ≤ ρ00 * k.fgNormSq o :=
    fun o => by have := (hG00 o).2; rwa [e00] at this
  have hGlo : ∀ o, 12289 / α ^ 2 ≤ k.fgNormSq o := fun o => by
    have := (h00 o).2.1; rwa [e00] at this
  have hGhi : ∀ o, k.fgNormSq o ≤ 12289 * α ^ 2 := fun o => by
    have := (h00 o).2.2; rwa [e00] at this
  have hD11 : ∀ o, (k.g11 o - k.g10 o * conj (k.g10 o) / k.g00 o).re =
      12289 ^ 2 / k.fgNormSq o := fun o => by rw [k.d11_eq hn o, Complex.ofReal_re]
  have hDlo : ∀ o, 12289 / α ^ 2 ≤ 12289 ^ 2 / k.fgNormSq o := fun o => by
    have := (h11 o).2.1; rwa [hD11] at this
  have hρ0 : 0 ≤ ρ0 := hρ00.trans R.ρ00_ρ0
  refine ⟨hG00, hG10, fun hP x => ?_, fun hP x => ?_⟩
  · have hG0 : 0 < k.fgNormSq x := hlo.trans_le (hGlo x)
    have hΛ : ‖k.g10 x‖ ≤ Λ0 * k.fgNormSq x := by
      have := hroot x
      rwa [k.g00_eq_fgNormSq, norm_div, Complex.norm_real, Real.norm_of_nonneg hG0.le,
        div_le_iff₀ hG0] at this
    have hpos : 0 < (‖fftZ k.G x‖ ^ 2 + ‖fftZ k.F x‖ ^ 2) - ‖k.g10 x‖ ^ 2 / k.fgNormSq x := by
      rw [← k.d11_re, hD11]; positivity
    have hB : ‖fftZ k.G x‖ ^ 2 + ‖fftZ k.F x‖ ^ 2 ≤ 2 * BF ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hG x) 2,
        pow_le_pow_left₀ (norm_nonneg _) (hF x) 2]
    obtain ⟨hi, h⟩ := xrootD_plain_err P.rm P.dm _ _ _ _ _ (k.g10 x) (hG11 x).2 (hG11 x).1
      (hG10 x) (hd x) hlo (hGlo x) (hGhi x) R.ρ00_le hΛ (by linarith [hpos]) hB
    simp only [d11C, memo_eq]
    refine ⟨hi, ?_⟩
    rw [k.d11_re]
    have hp := R.hDp hP
    rw [div_le_iff₀ hlo] at hp
    have hl := hDlo x
    rw [← hD11, k.d11_re] at hl
    nlinarith [mul_le_mul_of_nonneg_left hl hρ0]
  · have hG0 : 0 < k.fgNormSq x := hlo.trans_le (hGlo x)
    obtain ⟨hi, h⟩ := xrootD_ntru_err P.rm P.dm _ _ (hd x) hG0 R.ρ00_le
    simp only [memo_eq]
    refine ⟨hi, ?_⟩
    rw [hD11]
    have hn' := R.hDn hP
    have hl := hDlo x
    have ht : (12289 ^ 2 + 2) / 2 ^ 64 = (12289 ^ 2 + 2) / 2 ^ 64 / (12289 / α ^ 2) *
        (12289 / α ^ 2) := by field_simp
    have h1 := mul_le_mul_of_nonneg_left hl
      (by positivity : (0 : ℝ) ≤ (12289 ^ 2 + 2) / 2 ^ 64 / (12289 / α ^ 2))
    have h2 := mul_le_mul_of_nonneg_right hn' (hlo.le.trans hl)
    linarith [h, ht, h1, h2]

/-- **The stored tree against the true tree** (`expandC P 64`, every size `2^(L+1)`, every rounding
rule, both division and root modes): for a raw key with `fG - gF = q` and αhybrid ≤ α (ePrint
2026/1531 eq. (7)), tables `twOkN P.rc (L + 1)`, exact bounds `‖f̂‖, ‖ĝ‖ ≤ Bf`, `‖F̂‖, ‖Ĝ‖ ≤ BF`
(the Yes check of 2026/1531 §8.4), `‖g10/g00‖ ≤ Λ0` (eq. (40): `Exec.RootBound`), and the budgets
`XRootBudget`, `XBudget` at `lo = q/α²`, `hi = q·α²` with `ρ0 + (L + 1)·c ≤ ρm`: the root factor is
within `εR`, every other factor within `εI`, every leaf within relative `ρL` of `k.trueTree σq`. -/
theorem expandC_near (P : XChoices) (σq : ℚ) {L : ℕ} (k : RawKey (L + 1))
    {α Bf BF Λ0 Ef EF κ ρ00 ρ0 E10 E11 εR ρm c εI ρL E₁ sl sh : ℝ}
    (htw : twOkN P.rc (L + 1) = true) (hn : ntruB k = true) (hα : 0 < α) (hk : k.HybridLe α)
    (hf : ∀ o, ‖fftZ k.f o‖ ≤ Bf) (hg : ∀ o, ‖fftZ k.g o‖ ≤ Bf) (hF : ∀ o, ‖fftZ k.F o‖ ≤ BF)
    (hG : ∀ o, ‖fftZ k.G o‖ ≤ BF) (hroot : ∀ o, ‖k.g10 o / k.g00 o‖ ≤ Λ0)
    (R : XRootBudget P.root (L + 1) (12289 / α ^ 2) (12289 * α ^ 2) Bf BF Λ0 Ef EF κ ρ00 ρ0 E10
      E11 εR)
    (B : XBudget σq (12289 / α ^ 2) (12289 * α ^ 2) ρm c εI ρL E₁ sl sh)
    (hρ : ρ0 + ((L : ℝ) + 1) * c ≤ ρm) :
    (expandC P 64 k σq).NearT (fun j => if j = L then εR else εI) ρL (k.trueTree σq) := by
  have hlo : (0 : ℝ) < 12289 / α ^ 2 := by positivity
  have h00 := (k.hybridLe_iff hn hα).1 hk
  have h11 := k.d11_realIn hn hα hk
  obtain ⟨hG00, hG10, hpl, hnt⟩ := expandC_rootRel P k htw hn hα hk hf hg hF hG hroot R
  have e00 : ∀ o, (k.g00 o).re = k.fgNormSq o := fun o => by
    rw [k.g00_eq_fgNormSq, Complex.ofReal_re]
  have hd : ∀ o, |((gramC P 64 k).1 o).re.toReal - k.fgNormSq o| ≤ ρ00 * k.fgNormSq o :=
    fun o => by have := (hG00 o).2; rwa [e00] at this
  have hGlo : ∀ o, 12289 / α ^ 2 ≤ k.fgNormSq o := fun o => by
    have := (h00 o).2.1; rwa [e00] at this
  have hGhi : ∀ o, k.fgNormSq o ≤ 12289 * α ^ 2 := fun o => by
    have := (h00 o).2.2; rwa [e00] at this
  have hρ0 : 0 ≤ ρ0 := by
    have h := (abs_nonneg _).trans (hG00 (Out.ofIdx _ 0)).2
    rw [← zero_mul ((k.g00 (Out.ofIdx _ 0)).re)] at h
    exact (le_of_mul_le_mul_right h (hlo.trans_le (h00 (Out.ofIdx _ 0)).2.1)).trans R.ρ00_ρ0
  have hε : ∀ j < L, εI ≤ (fun j => if j = L then εR else εI) j := fun j hj => by
    simp only [Nat.ne_of_lt hj, ↓reduceIte, le_refl]
  have key : ∀ D : Out (L + 1) → Cx 64, (∀ x, (D x).im.m = 0) →
      (∀ x, |(D x).re.toReal - (k.g11 x - k.g10 x * conj (k.g10 x) / k.g00 x).re| ≤
        ρ0 * (k.g11 x - k.g10 x * conj (k.g10 x) / k.g00 x).re) →
      (ldlStepC P 64 L (gramC P 64 k).1 (gramC P 64 k).2.1 D
        fun a b c => ldlC P 64 L a b c σq).NearT (fun j => if j = L then εR else εI) ρL
        (k.trueTree σq) := by
    intro D hDi hDr
    refine CTree.nearT_node (fun o => ?_)
      (ldlC_near P σq htw B _ L (by omega) hε _ _ ρ0 hρ0 hρ h00 (fun x => (hG00 x).1)
        fun x => (hG00 x).2.trans
          (mul_le_mul_of_nonneg_right R.ρ00_ρ0 (hlo.le.trans (h00 x).2.1)))
      (ldlC_near P σq htw B _ L (by omega) hε _ _ ρ0 hρ0 hρ h11 hDi hDr)
    simp only [memo_eq, ↓reduceIte]
    rw [k.g00_eq_fgNormSq]
    have hΛ := hroot o
    rw [k.g00_eq_fgNormSq] at hΛ
    exact (xrootL_err P.rm P.dm _ _ _ _ (hG10 o) (hd o) hlo (hGlo o) (hGhi o) R.ρ00_le
      hΛ).trans R.hR
  rcases hP : P.root with _ | _
  · have e : expandC P 64 k σq = ldlStepC P 64 L (gramC P 64 k).1 (gramC P 64 k).2.1
        (d11C P 64 (L + 1) (gramC P 64 k).1 (gramC P 64 k).2.1 (gramC P 64 k).2.2)
        fun a b c => ldlC P 64 L a b c σq := by simp only [expandC, hP]
    rw [e]
    exact key _ (fun x => (hpl hP x).1) fun x => (hpl hP x).2
  · have e : expandC P 64 k σq = ldlStepC P 64 L (gramC P 64 k).1 (gramC P 64 k).2.1
        (memo (L + 1) fun o => (Cx.ofInt (12289 ^ 2)).divR P.rm P.dm ((gramC P 64 k).1 o).re)
        fun a b c => ldlC P 64 L a b c σq := by simp only [expandC, hP]
    rw [e]
    exact key _ (fun x => (hnt hP x).1) fun x => (hnt hP x).2

/-- **The stored tree at 64 fraction bits** (`storeC P 0`, NIST's format): `expandC_near`. -/
theorem storeC_near (P : XChoices) (σq : ℚ) {L : ℕ} (k : RawKey (L + 1))
    {α Bf BF Λ0 Ef EF κ ρ00 ρ0 E10 E11 εR ρm c εI ρL E₁ sl sh : ℝ}
    (htw : twOkN P.rc (L + 1) = true) (hn : ntruB k = true) (hα : 0 < α) (hk : k.HybridLe α)
    (hf : ∀ o, ‖fftZ k.f o‖ ≤ Bf) (hg : ∀ o, ‖fftZ k.g o‖ ≤ Bf) (hF : ∀ o, ‖fftZ k.F o‖ ≤ BF)
    (hG : ∀ o, ‖fftZ k.G o‖ ≤ BF) (hroot : ∀ o, ‖k.g10 o / k.g00 o‖ ≤ Λ0)
    (R : XRootBudget P.root (L + 1) (12289 / α ^ 2) (12289 * α ^ 2) Bf BF Λ0 Ef EF κ ρ00 ρ0 E10
      E11 εR)
    (B : XBudget σq (12289 / α ^ 2) (12289 * α ^ 2) ρm c εI ρL E₁ sl sh)
    (hρ : ρ0 + ((L : ℝ) + 1) * c ≤ ρm) :
    (storeC P 0 k σq).NearT (fun j => if j = L then εR else εI) ρL (k.trueTree σq) := by
  rw [storeC, CTree.lower_zero]
  exact expandC_near P σq k htw hn hα hk hf hg hF hG hroot R B hρ

/-! ## Instances -/

/-- **Falcon-512** (`α = 4 = γhybrid`, ePrint 2026/1531 Alg. 2 l. 8; every rounding rule, both
division and root modes): for a raw key of size `2⁹` with `fG - gF = q`, αhybrid ≤ 4 (which gives
`‖f̂‖, ‖ĝ‖ ≤ 444`, `√q·4 = 443.4`), tables `twOkN P.rc 9`, `‖F̂‖, ‖Ĝ‖ ≤ 3500` (γF,G, the Yes check
of 2026/1531 §8.4) and `‖g10/g00‖ ≤ 179` (eq. (40): 178.60), the stored tree `storeC P 0 k` has
its root factor within `2·10⁻⁹`, every other factor within `2·10⁻⁶` and every leaf within
relative `2·10⁻⁶` of the true tree. -/
theorem storeC_near512 (P : XChoices) (k : RawKey 9) (htw : twOkN P.rc 9 = true)
    (hn : ntruB k = true) (hk : k.HybridLe 4) (hF : ∀ o, ‖fftZ k.F o‖ ≤ 3500)
    (hG : ∀ o, ‖fftZ k.G o‖ ≤ 3500) (hroot : ∀ o, ‖k.g10 o / k.g00 o‖ ≤ 179) :
    (storeC P 0 k).NearT (fun j => if j = 8 then 2 / 10 ^ 9 else 2 / 10 ^ 6) (2 / 10 ^ 6)
      k.trueTree := by
  have hfg := k.norm_fft_le_of_hybridLe (B := 444) hk (by norm_num) (by norm_num)
  have h := storeC_near P σ512q k (α := 4) (Ef := 1 / 10 ^ 11) (EF := 1 / 10 ^ 10) (κ := 1 / 16)
    (ρ00 := 2 / 10 ^ 12) (ρ0 := 4 / 10 ^ 7) (E10 := 2 / 10 ^ 7) (E11 := 2 / 10 ^ 6)
    (ρm := 5 / 10 ^ 7) (c := 2 / 10 ^ 11) (E₁ := 3 / 10 ^ 14) (sl := 27) (sh := 444)
    (εR := 2 / 10 ^ 9) (εI := 2 / 10 ^ 6) (ρL := 2 / 10 ^ 6) htw hn
    (by norm_num) hk (fun o => (hfg o).1) (fun o => (hfg o).2) hF hG hroot
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => by norm_num,
      fun _ => by norm_num⟩
    ⟨by norm_num, by norm_num, by norm_num, by norm_num [σ512q], by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num [σ512q]⟩ (by norm_num)
  rwa [← σ512_eq] at h

/-- **Falcon-1024** (`α² ≤ 2¹⁹/q`, 2026/2431 §3.3; every rounding rule, both division and root
modes): for a raw key of size `2¹⁰` with `fG - gF = q`, αhybrid ≤ α (which gives `‖f̂‖, ‖ĝ‖ ≤ 725`,
`√(2¹⁹) = 724.08`), tables `twOkN P.rc 10`, `‖F̂‖, ‖Ĝ‖ ≤ 7365` (γF,G, the Yes check of 2026/1531
§8.4) and `‖g10/g00‖ ≤ 614` (eq. (40): 613.70), the stored tree `storeC P 0 k σ1024q` has its root
factor within `2·10⁻⁸`, every other factor within `7·10⁻⁵` and every leaf within relative `7·10⁻⁵`
of the true tree at `σ1024`. -/
theorem storeC_near1024 (P : XChoices) (k : RawKey 10) (htw : twOkN P.rc 10 = true)
    (hn : ntruB k = true) {α : ℝ} (h2 : α ^ 2 ≤ 2 ^ 19 / 12289) (hk : k.HybridLe α)
    (hF : ∀ o, ‖fftZ k.F o‖ ≤ 7365) (hG : ∀ o, ‖fftZ k.G o‖ ≤ 7365)
    (hroot : ∀ o, ‖k.g10 o / k.g00 o‖ ≤ 614) :
    (storeC P 0 k σ1024q).NearT (fun j => if j = 9 then 2 / 10 ^ 8 else 7 / 10 ^ 5) (7 / 10 ^ 5)
      (k.trueTree σ1024) := by
  set β := √(2 ^ 19 / 12289 : ℝ)
  have hβ : β ^ 2 = 2 ^ 19 / 12289 := Real.sq_sqrt (by positivity)
  have hk' : k.HybridLe β := fun o => (hk o).trans (hβ ▸ h2)
  have hfg := k.norm_fft_le_of_hybridLe (B := 725) hk' (by norm_num) (by rw [hβ]; norm_num)
  have R : XRootBudget P.root 10 (12289 / β ^ 2) (12289 * β ^ 2) 725 7365 614 (3 / 10 ^ 11)
      (3 / 10 ^ 10) (1 / 12) (6 / 10 ^ 12) (2 / 10 ^ 5) (14 / 10 ^ 7) (14 / 10 ^ 6)
      (2 / 10 ^ 8) := by
    rw [hβ]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      fun _ => by norm_num, fun _ => by norm_num⟩
  have B : XBudget σ1024q (12289 / β ^ 2) (12289 * β ^ 2) (3 / 10 ^ 5) (1 / 10 ^ 9) (7 / 10 ^ 5)
      (7 / 10 ^ 5) (1 / 10 ^ 13) 16 725 := by
    rw [hβ]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num [σ1024q], by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num [σ1024q]⟩
  have h := storeC_near P σ1024q k htw hn (Real.sqrt_pos.2 (by positivity)) hk'
    (fun o => (hfg o).1) (fun o => (hfg o).2) hF hG hroot R B (by norm_num)
  rwa [← σ1024_eq] at h

/-! ## The check's tree conditions -/

theorem Cx.nsq_le_of_norm {f : ℕ} {z : Cx f} {q : ℚ} (h : ‖z.toC‖ ≤ q) : z.nsq ≤ q ^ 2 := by
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Cx.norm_sq_eq_nsq] at h2
  exact_mod_cast h2

/-- `CTree.Ok` from `NearT`: a stored tree `NearT` a tree with factors `≤ Λ` and leaves in
`[a, b]` passes `CTree.Ok σlo Λq` when `Λ + εN j ≤ Λq j`, `σlo ≤ a(1 - ρ)`, `b(1 + ρ) ≤ 1.8205`. -/
theorem CTree.ok_of_nearT {f : ℕ} {εN : ℕ → ℝ} {ρ a b Λ : ℝ} {σlo : ℚ} {Λq : ℕ → ℚ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ha0 : 0 ≤ a) (ha : (σlo : ℝ) ≤ a * (1 - ρ))
    (hb : b * (1 + ρ) ≤ 18205 / 10000) :
    ∀ {L : ℕ} (T : CTree f L) (U : LTree L), (∀ j < L, Λ + εN j ≤ Λq j) →
      T.NearT εN ρ U → U.FactorLe (fun _ => Λ) → U.LeafIn a b → T.Ok σlo Λq
  | _, .leaf s, .leaf σ, _, hT, _, hU => by
    have h := abs_le.1 (show |s.toReal - σ| ≤ ρ * σ from hT)
    obtain ⟨h1, h2⟩ : a ≤ σ ∧ σ ≤ b := hU
    rw [Fx.toReal_eq_toRat] at h
    have k1 := mul_le_mul_of_nonneg_right h1 (by linarith [hρ1] : 0 ≤ 1 - ρ)
    have k2 := mul_le_mul_of_nonneg_right h2 (by linarith [hρ] : 0 ≤ 1 + ρ)
    constructor
    · have : (σlo : ℝ) ≤ s.toRat := by linarith [h.1, ha, k1]
      exact_mod_cast this
    · have : (s.toRat : ℝ) ≤ ((18205 / 10000 : ℚ) : ℝ) := by push_cast; linarith [h.2, hb, k2]
      exact Rat.cast_le.1 this
  | L + 1, .node ℓ T0 T1, .node ℓ' U0 U1, hΛ, hT, hU, hl => by
    obtain ⟨hr, h0, h1⟩ := hT
    obtain ⟨hu, u0, u1⟩ := hU
    refine ⟨fun o => Cx.nsq_le_of_norm ?_, ok_of_nearT hρ hρ1 ha0 ha hb T0 U0
      (fun j hj => hΛ j (by omega)) h0 u0 hl.1, ok_of_nearT hρ hρ1 ha0 ha hb T1 U1
      (fun j hj => hΛ j (by omega)) h1 u1 hl.2⟩
    have := norm_le_norm_add_norm_sub' (ℓ o).toC (ℓ' o)
    linarith [hu o, hr o, hΛ L (by omega)]

/-- **Falcon-512: the stored tree passes the check's tree conditions** (`CTree.Ok σlo Λq`, the part
of `check` that the 32.64 = 64.64 theorems use, `SignCore`): for a raw key of size `2⁹` with
`fG - gF = q`, αhybrid ≤ 4, αGPV ≤ 1.17 (spec v1.2 (3.28)), tables `twOkN P.rc 9`,
`‖F̂‖, ‖Ĝ‖ ≤ 3500` (the Yes check of 2026/1531 §8.4), `‖g10/g00‖ ≤ Λr ≤ 179` (`RawKey.root_le512`),
every rounding rule and mode, at thresholds `σlo ≤ 1.2778·(1 - 2·10⁻⁶)`, `255/257 + 2·10⁻⁶ ≤ Λq j`
(`j < 8`) and `Λr + 2·10⁻⁹ ≤ Λq 8`. `σlo` is below SamplerZ's σmin (`1.277833697`): the thresholds
of `SignCore` and `Exec.RangeOfCheckYes` (any `σlo ≥ 0`), not `check`'s default `σlo`. Not proved:
`realB` (`Exec.StoreReal`), the ball tests; that any key satisfies the premises. -/
theorem storeC_ok512 (P : XChoices) (k : RawKey 9) (htw : twOkN P.rc 9 = true)
    (hn : ntruB k = true) (hk : k.HybridLe 4) (hgpv : k.GpvLe (117 / 100))
    (hF : ∀ o, ‖fftZ k.F o‖ ≤ 3500) (hG : ∀ o, ‖fftZ k.G o‖ ≤ 3500) {Λr : ℝ}
    (hroot : ∀ o, ‖k.g10 o / k.g00 o‖ ≤ Λr) (hΛr : Λr ≤ 179) {σlo : ℚ} {Λq : ℕ → ℚ}
    (hσ : (σlo : ℝ) ≤ 12778 / 10000 * (1 - 2 / 10 ^ 6))
    (hi : ∀ j < 8, (255 / 257 : ℝ) + 2 / 10 ^ 6 ≤ Λq j) (hr : Λr + 2 / 10 ^ 9 ≤ Λq 8) :
    (storeC P 0 k).Ok σlo Λq := by
  have hN := storeC_near512 P k htw hn hk hF hG fun o => (hroot o).trans hΛr
  obtain ⟨ℓ, T0, T1, he, f0, -, f1, -⟩ := k.trueTree_hybrid σ512 hn (by norm_num) hk
  obtain ⟨ℓ', T0', T1', he', l0, l1⟩ := k.trueTree_gpv_leafIn (σ := σ512) (a := 12778 / 10000)
    (b := 18 / 10) hn (by norm_num) hgpv (by norm_num [σ512]) (by norm_num) (by norm_num [σ512])
    (by norm_num [σ512])
  obtain ⟨-, rfl, rfl⟩ := LTree.node.inj (he.symm.trans he')
  have hℓ := (LTree.node.inj ((show k.trueTree σ512 = LTree.node
    (fun o => k.g10 o / k.g00 o) _ _ from rfl).symm.trans he)).1
  have hΛ : ((4 : ℝ) ^ 4 - 1) / (4 ^ 4 + 1) = 255 / 257 := by norm_num
  rw [hΛ] at f0 f1
  change (storeC P 0 k).NearT _ _ (k.trueTree σ512) at hN
  rw [he] at hN
  generalize storeC P 0 k = S at hN ⊢
  rcases S with _ | ⟨ℓs, S0, S1⟩
  obtain ⟨hr0, h0, h1⟩ := hN
  have hεj : ∀ j < 8, (255 / 257 : ℝ) + (fun j => if j = 8 then (2 : ℝ) / 10 ^ 9 else 2 / 10 ^ 6) j
      ≤ Λq j := fun j hj => by simpa only [Nat.ne_of_lt hj, ↓reduceIte] using hi j hj
  refine ⟨fun o => Cx.nsq_le_of_norm ?_, CTree.ok_of_nearT (by norm_num) (by norm_num)
    (by norm_num) hσ (by norm_num) S0 T0 hεj h0 f0 l0, CTree.ok_of_nearT (by norm_num)
    (by norm_num) (by norm_num) hσ (by norm_num) S1 T1 hεj h1 f1 l1⟩
  have h1 := hr0 o
  simp only [↓reduceIte] at h1
  have h2 : ‖ℓ o‖ ≤ Λr := by rw [← hℓ]; exact hroot o
  have := norm_le_norm_add_norm_sub' (ℓs o).toC (ℓ o)
  linarith [this, h1, h2, hr]

/-- **Falcon-1024: the stored tree passes the check's tree conditions** (`CTree.Ok σlo Λq`): for a
raw key of size `2¹⁰` with `fG - gF = q`, αhybrid ≤ α, `α² ≤ 2¹⁹/q`, αGPV ≤ 1.17, tables
`twOkN P.rc 10`, `‖F̂‖, ‖Ĝ‖ ≤ 7365` (the Yes check of 2026/1531 §8.4), `‖g10/g00‖ ≤ Λr ≤ 614`
(`RawKey.root_le1024`), every rounding rule and mode, at thresholds `σlo ≤ 1.2982·(1 - 7·10⁻⁵)`,
`0.99898 ≤ Λq j` (`j < 9`) and `Λr + 2·10⁻⁸ ≤ Λq 9`. `σlo` is below SamplerZ's σmin (`1.298280334`):
the thresholds of `SignCore` and `Exec.RangeOfCheckYes` (any `σlo ≥ 0`), not `check1024`'s default
`σlo`. Not proved: `realB` (`Exec.StoreReal`), the ball tests; that any key satisfies the premises.
-/
theorem storeC_ok1024 (P : XChoices) (k : RawKey 10) (htw : twOkN P.rc 10 = true)
    (hn : ntruB k = true) {α : ℝ} (h2 : α ^ 2 ≤ 2 ^ 19 / 12289) (hk : k.HybridLe α)
    (hgpv : k.GpvLe (117 / 100)) (hF : ∀ o, ‖fftZ k.F o‖ ≤ 7365)
    (hG : ∀ o, ‖fftZ k.G o‖ ≤ 7365) {Λr : ℝ} (hroot : ∀ o, ‖k.g10 o / k.g00 o‖ ≤ Λr)
    (hΛr : Λr ≤ 614) {σlo : ℚ} {Λq : ℕ → ℚ} (hσ : (σlo : ℝ) ≤ 12982 / 10000 * (1 - 7 / 10 ^ 5))
    (hi : ∀ j < 9, (99898 / 100000 : ℝ) ≤ Λq j) (hr : Λr + 2 / 10 ^ 8 ≤ Λq 9) :
    (storeC P 0 k σ1024q).Ok σlo Λq := by
  have hN := storeC_near1024 P k htw hn h2 hk hF hG fun o => (hroot o).trans hΛr
  set β := √(2 ^ 19 / 12289 : ℝ)
  have hβ : β ^ 2 = 2 ^ 19 / 12289 := Real.sq_sqrt (by positivity)
  have hk' : k.HybridLe β := fun o => (hk o).trans (hβ ▸ h2)
  obtain ⟨ℓ, T0, T1, he, f0, -, f1, -⟩ :=
    k.trueTree_hybrid σ1024 hn (Real.sqrt_pos.2 (by positivity)) hk'
  obtain ⟨ℓ', T0', T1', he', l0, l1⟩ := k.trueTree_gpv_leafIn (σ := σ1024) (a := 12982 / 10000)
    (b := 18 / 10) hn (by norm_num) hgpv (by norm_num [σ1024]) (by norm_num)
    (by norm_num [σ1024]) (by norm_num [σ1024])
  obtain ⟨-, rfl, rfl⟩ := LTree.node.inj (he.symm.trans he')
  have hℓ := (LTree.node.inj ((show k.trueTree σ1024 = LTree.node
    (fun o => k.g10 o / k.g00 o) _ _ from rfl).symm.trans he)).1
  have hΛ : (β ^ 4 - 1) / (β ^ 4 + 1) ≤ 99891 / 100000 := by
    rw [show β ^ 4 = (β ^ 2) ^ 2 by ring, hβ]
    norm_num
  rw [he] at hN
  generalize storeC P 0 k σ1024q = S at hN ⊢
  rcases S with _ | ⟨ℓs, S0, S1⟩
  obtain ⟨hr0, h0, h1⟩ := hN
  have hεj : ∀ j < 9, (β ^ 4 - 1) / (β ^ 4 + 1) +
      (fun j => if j = 9 then (2 : ℝ) / 10 ^ 8 else 7 / 10 ^ 5) j ≤ Λq j := fun j hj => by
    simp only [Nat.ne_of_lt hj, ↓reduceIte]
    linarith [hi j hj, hΛ]
  refine ⟨fun o => Cx.nsq_le_of_norm ?_, CTree.ok_of_nearT (by norm_num) (by norm_num)
    (by norm_num) hσ (by norm_num) S0 T0 hεj h0 f0 l0, CTree.ok_of_nearT (by norm_num)
    (by norm_num) (by norm_num) hσ (by norm_num) S1 T1 hεj h1 f1 l1⟩
  have h1 := hr0 o
  simp only [↓reduceIte] at h1
  have h2 : ‖ℓ o‖ ≤ Λr := by rw [← hℓ]; exact hroot o
  have := norm_le_norm_add_norm_sub' (ℓs o).toC (ℓ o)
  linarith [this, h1, h2, hr]

end FalconPrecision.Exec
