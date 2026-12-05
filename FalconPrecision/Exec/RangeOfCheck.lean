/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Exec.SignEquiv
public import FalconPrecision.Errors.Parseval

/-! # `checkRange` from `check` for scale-first signing

The integer-range check `checkRange` (`Exec.Sign`) of a scale-first signer follows from the per-key
check `check` (`Exec.KeyCheck`) and the tables `twOkN` whenever the thresholds satisfy explicit
rational inequalities (`W = 19`; Falcon-512: every `i ≥ 29`; Falcon-1024: every `i ≥ 31`): every
quantity `checkRange` reads from the key is bounded by a threshold of `check`.

* `l1Q_le_of_fft`: `‖a‖₁ ≤ 2^L·B` from `‖â‖ ≤ B` at every point (Parseval, `Errors.Parseval`).
* `nmax_fftW_le`: the computed FFT maxima of `checkRange` are `≤ B + 1` from `‖â‖ ≤ B`
  (`fftW_errN`, `B ≤ 2⁴⁰`, degree `≤ 2¹⁰`); `CTree.bnd_of_ok`: stored nodes with `‖ℓ̂‖ ≤ Λq L`
  (`CTree.Ok`) have `nmax ℓ ≤ Λq L + 2⁻⁶⁴`, stored leaves `|σ̄| ≤ 1.8205`.
* `devU`, `rangeU`: `devT`, `rangeT` with every `nmax ℓ` at level `L` replaced by a bound `lu L`
  and one chain per level (`rangeT` is antitone in its input bound); `devT_le_devU`,
  `rangeT_of_rangeU`.
* `checkRange_of_checkP`: at every size `2^(L+1) ≤ 2¹⁰`, `check` at thresholds `fB`, `FB`, `σlo`,
  `Λq`, `σq` and `twOkN C.x.rc (L + 1)` give `checkRange C i W k σq` when the thresholds satisfy
  explicit rational inequalities.
* Falcon-512 (ePrint 2026/1531 §7.4, p. 39: the 32.64 format): `checkRange_of_check` (every
  `i ≥ 29`, `W = 19`, from `rangeU512`); `sign32_eq_sign64_of_check`, `signMsgZ_32_64_of_check`:
  `sign32_eq_sign64` at `W = 19` and `signMsgZ_32_64` with `check`, `twOk C.x.rc` and
  `C.target = .scaleFirst` as their only key premises (in place of `check` and `checkRange` at
  `i = 32` and `64`). Falcon-1024: `Exec.RangeOfCheck1024`.

Not proved here: that any key passes `check` (not proved for any key); that the tables pass
`twOk` for a given rounding (a premise; false for `floor` by `#eval`, kernel-checked for
`halfEven` in test/ScopeKernel.lean); the multiply-first order (its target bound
`bc·max(…) + 1` fails at `i = 32`); `checkRange` for `i < 29` or `W ≠ 19`. -/

@[expose] public section

open FalconPrecision.Errors.FFTRec FalconPrecision.Errors.FFTDef FalconPrecision.Errors.Fixed

namespace FalconPrecision.Exec

/-! ## Key quantities from FFT bounds -/

/-- **`‖a‖₁` from the FFT** (Parseval): `‖â‖ ≤ B` at every point gives `‖a‖₁ ≤ 2^L·B`. -/
theorem l1Q_le_of_fft {L : ℕ} (a : ZPoly L) {B : ℝ}
    (h : ∀ o, ‖evalAt (fun j => (a j : ℂ)) (pt L o)‖ ≤ B) : (l1Q a : ℝ) ≤ 2 ^ L * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (h (Out.ofIdx L 0))
  have hp := parseval zeta pt pt_succ zeta_sq norm_zeta L (fun j => (a j : ℂ))
  have hs : ∑ o, ‖evalAt (fun j => (a j : ℂ)) (pt L o)‖ ^ 2 ≤ 2 ^ L * B ^ 2 :=
    (Finset.sum_le_sum fun o _ => pow_le_pow_left₀ (norm_nonneg _) (h o) 2).trans
      (le_of_eq (by simp [card_out]))
  rw [hp] at hs
  have hsum : ∑ j, ‖(a j : ℂ)‖ ^ 2 ≤ B ^ 2 := le_of_mul_le_mul_left hs (by positivity)
  have hj : ∀ j, |(a j : ℝ)| ≤ B := fun j => by
    have := (Finset.single_le_sum (fun i _ => sq_nonneg ‖(a i : ℂ)‖)
      (Finset.mem_univ j)).trans hsum
    rw [Complex.norm_intCast] at this
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) hB0 two_ne_zero).1 this
  have e : (l1Q a : ℝ) = ∑ j, |(a j : ℝ)| := by
    norm_num [l1Q, ← Fin.sum_univ_def]
  rw [e]
  exact (Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq (by simp))

/-- **Computed FFT maxima**: with every exact output within `B ≤ 2⁴⁰` and tables `twOkN rc N`,
`L ≤ N`, `L ≤ 10`, the bound `nmax` on the unbounded `fftW` is `≤ B + 1`. -/
theorem nmax_fftW_le (C : Choices) (hw : C.word = none) {N : ℕ} (htw : twOkN C.x.rc N = true)
    {L : ℕ} (hL : L ≤ N) (hL10 : L ≤ 10) (a : Fin (2 ^ L) → ℤ) {B : ℚ} (hB : B ≤ 2 ^ 40)
    (ha : ∀ o, ‖evalAt (fun j => (a j : ℂ)) (pt L o)‖ ≤ B) : nmax L (fftW C L a) ≤ B + 1 := by
  have hB0 : (0 : ℝ) ≤ B := (norm_nonneg _).trans (ha (Out.ofIdx L 0))
  have hB0' : (0 : ℚ) ≤ B := by exact_mod_cast hB0
  have hB' : (B : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hB
  refine nmax_le _ (by linarith) fun o => ?_
  have e := fftW_errN C hw htw B L hL a ha o
  have h4 : (4 : ℝ) ^ L ≤ 4 ^ 10 := pow_le_pow_right₀ (by norm_num) hL10
  have m : (4 : ℝ) ^ L * (7072 / 10000 / 2 ^ 64 * B + 4 / 2 ^ 64) ≤ 1 / 2 ^ 4 :=
    (mul_le_mul h4 (by linarith : 7072 / 10000 / 2 ^ 64 * (B : ℝ) + 4 / 2 ^ 64 ≤
      7072 / 10000 / 2 ^ 64 * 2 ^ 40 + 4 / 2 ^ 64) (by linarith) (by positivity)).trans
      (by norm_num)
  have hn := norm_le_norm_add_norm_sub' (fftW C L a o).toC (evalAt (fun j => (a j : ℂ)) (pt L o))
  have hu := (fftW C L a o).nUB_le_norm_add
  have h : ((fftW C L a o).nUB : ℝ) ≤ ((B + 1 : ℚ) : ℝ) := by
    push_cast
    linarith [ha o]
  exact_mod_cast h

/-! ## Threshold versions of `devT` and `rangeT` -/

/-- For `E ≥ 0`, `lu ≥ 0`: `devT` with `nmax ℓ` of every node of depth `L + 1` replaced by
`lu L`. -/
def devU (W : ℕ) (E : ℚ) (lu : ℕ → ℚ) : ℕ → ℚ
  | 0 => W + 1 + E
  | L + 1 => (2 * devU W E lu L + 2) * (1 + lu L) + 1

/-- `rangeT` on trees of depth `L` with node bounds `lu` and leaves `|σ̄| ≤ s`, values `< K`: the
largest operand of each level along the larger input bound. -/
def rangeU (K : ℚ) (W : ℕ) (E : ℚ) (lu : ℕ → ℚ) (s : ℚ) : ℕ → ℚ → Prop
  | 0, A => A + W + 2 < K ∧ s + 1 < K
  | L + 1, A => 2 * (A + (2 * devU W E lu L + 2) * lu L + 2 + devU W E lu L) + 1 < K ∧
      rangeU K W E lu s L (A + (2 * devU W E lu L + 2) * lu L + 2)

/-- Every stored node of depth `L + 1` with `nmax ℓ ≤ lu L`, every stored leaf with `|σ̄| ≤ s`. -/
def CTree.Bnd (lu : ℕ → ℚ) (s : ℚ) : {L : ℕ} → CTree 64 L → Prop
  | _, .leaf σ => |σ.toRat| ≤ s
  | _, @CTree.node _ L ℓ T0 T1 => nmax (L + 1) ℓ ≤ lu L ∧ T0.Bnd lu s ∧ T1.Bnd lu s

theorem devT_nonneg (W : ℕ) {E : ℚ} (hE : 0 ≤ E) : ∀ {L : ℕ} (T : CTree 64 L), 0 ≤ devT W E T
  | _, .leaf _ => by
    simp only [devT]
    linarith [(Nat.cast_nonneg W : (0 : ℚ) ≤ W)]
  | _, @CTree.node _ L ℓ T0 T1 => by
    have := devT_nonneg W hE T1
    simp only [devT]
    exact le_max_of_le_left (by linarith)

theorem devT_le_devU (W : ℕ) {E : ℚ} (hE : 0 ≤ E) {lu : ℕ → ℚ} {s : ℚ} :
    ∀ {L : ℕ} (T : CTree 64 L), T.Bnd lu s → devT W E T ≤ devU W E lu L
  | _, .leaf _, _ => by simp only [devT, devU, le_refl]
  | _, @CTree.node _ L ℓ T0 T1, hb => by
    simp only [CTree.Bnd] at hb
    obtain ⟨hl, h0, h1⟩ := hb
    have e0 := devT_le_devU W hE T0 h0
    have e1 := devT_le_devU W hE T1 h1
    have n1 := devT_nonneg W hE T1
    have hn := nmax_nonneg ℓ
    have m := mul_le_mul (by linarith : 2 * devT W E T1 + 2 ≤ 2 * devU W E lu L + 2) hl hn
      (by linarith)
    have p0 : 0 ≤ (2 * devT W E T1 + 2) * nmax (L + 1) ℓ := mul_nonneg (by linarith) hn
    simp only [devT, devU]
    exact max_le (by linarith) (by linarith)

/-- **`rangeT` from thresholds**: on a tree with node bounds `lu` and leaves `|σ̄| ≤ s`, inputs
bounded by `0 ≤ A ≤ A'` and `rangeU (2^(i-1)) W E lu s L A'`, `rangeT i W E T A` holds. -/
theorem rangeT_of_rangeU (i W : ℕ) {E : ℚ} (hE : 0 ≤ E) {lu : ℕ → ℚ} {s : ℚ} :
    ∀ {L : ℕ} (T : CTree 64 L), T.Bnd lu s → ∀ {A A' : ℚ}, 0 ≤ A → A ≤ A' →
      rangeU (2 ^ (i - 1)) W E lu s L A' → rangeT i W E T A = true
  | _, .leaf σ, hb, A, A', _, hAA, hr => by
    simp only [CTree.Bnd] at hb
    simp only [rangeU] at hr
    simp only [rangeT, fitsQ, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  | _, @CTree.node _ L ℓ T0 T1, hb, A, A', hA, hAA, hr => by
    simp only [CTree.Bnd] at hb
    obtain ⟨hl, h0, h1⟩ := hb
    simp only [rangeU] at hr
    obtain ⟨hr, hr'⟩ := hr
    have e0 := devT_le_devU W hE T0 h0
    have e1 := devT_le_devU W hE T1 h1
    have n1 := devT_nonneg W hE T1
    have hn := nmax_nonneg ℓ
    have m := mul_le_mul (by linarith : 2 * devT W E T1 + 2 ≤ 2 * devU W E lu L + 2) hl hn
      (by linarith)
    have p0 : 0 ≤ (2 * devT W E T1 + 2) * nmax (L + 1) ℓ := mul_nonneg (by linarith) hn
    have hl' : lu L ≤ (2 * devU W E lu L + 2) * lu L :=
      le_mul_of_one_le_left (hn.trans hl) (by linarith)
    simp only [rangeT, fitsQ, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩, by linarith⟩,
      by linarith⟩, rangeT_of_rangeU i W hE T1 h1 (by linarith) (by linarith) hr'⟩,
      rangeT_of_rangeU i W hE T0 h0 (by linarith) (by linarith) hr'⟩

/-- Stored nodes with `‖ℓ̂‖ ≤ Λq L` and stored leaves in `[σlo, 1.8205]` (`CTree.Ok`, `σlo ≥ 0`)
have `nmax ℓ ≤ Λq L + 2⁻⁶⁴` and `|σ̄| ≤ 1.8205`. -/
theorem CTree.bnd_of_ok {σlo : ℚ} {Λq : ℕ → ℚ} (hσ : 0 ≤ σlo) (hΛ : ∀ L, 0 ≤ Λq L) :
    ∀ {L : ℕ} (T : CTree 64 L), T.Ok σlo Λq →
      T.Bnd (fun L => Λq L + 1 / 2 ^ 64) (18205 / 10000)
  | _, .leaf σ, h => by
    simp only [CTree.Ok] at h
    simp only [CTree.Bnd]
    exact abs_le.2 ⟨by linarith [h.1], h.2⟩
  | _, @CTree.node _ L ℓ T0 T1, h => by
    simp only [CTree.Ok] at h
    simp only [CTree.Bnd]
    exact ⟨nmax_le ℓ (add_nonneg (hΛ L) (by norm_num)) fun o => Cx.nUB_le_of_nsq (hΛ L) (h.1 o),
      CTree.bnd_of_ok hσ hΛ T0 h.2.1, CTree.bnd_of_ok hσ hΛ T1 h.2.2⟩

/-! ## `checkRange` from `check` -/

/-- `checkRange` of a scale-first signer from its parts (the converse of `checkRange_sf`, at every
size). -/
theorem checkRange_of_sf {C : Choices} {L i W : ℕ} {k : RawKey (L + 1)} {σq : ℚ}
    (ht : C.target = .scaleFirst) (htw : twOkN C.x.rc (L + 1) = true)
    (h1 : (2 * (2 ^ (L + 1) * 12288) + 1 : ℚ) < 2 ^ (i - 1))
    (h2 : 2 * l1Q k.f + 1 < (2 : ℚ) ^ (i - 1)) (h3 : 2 * l1Q k.F + 1 < (2 : ℚ) ^ (i - 1))
    (h4 : 2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1 < (2 : ℚ) ^ (i - 1))
    (h5 : (2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1) *
      (nmax (L + 1) (fftW { C with word := none } (L + 1) k.F) + 1) + 1 < (2 : ℚ) ^ (i - 1))
    (h6 : (2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1) *
      (nmax (L + 1) (fftW { C with word := none } (L + 1) k.f) + 1) + 1 < (2 : ℚ) ^ (i - 1))
    (h7 : rangeT i W (imE i) (storeC C.x C.xn k σq)
      (max ((2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1) *
        (nmax (L + 1) (fftW { C with word := none } (L + 1) k.F) + 1) + 1)
      ((2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1) *
        (nmax (L + 1) (fftW { C with word := none } (L + 1) k.f) + 1) + 1)) = true) :
    checkRange C i W k σq = true := by
  obtain ⟨x, xn, tg, qi, wd, rch, sl, cap, b2, ib, sc⟩ := C
  change tg = _ at ht
  subst ht
  simp only [checkRange, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, fitsQ, decide_eq_true_eq]
  exact ⟨⟨htw, h1, h2, h3, h4, h5, h6⟩, h7⟩

/-- **`checkRange` from `check`, over the thresholds**: for a scale-first `C`, a key of degree
`2^(L+1) ≤ 2¹⁰` passing `check` at thresholds `fB, FB ≤ 2⁴⁰`, `σlo ≥ 0`, `Λq ≥ 0`, leaf constant
`σq`, and tables `twOkN C.x.rc (L + 1)`, `checkRange C i W k σq` holds when the thresholds satisfy:
`bc = 2·(2^(L+1)·12288) + 1`, `2·2^(L+1)·fB + 1`, `2·2^(L+1)·FB + 1` and `A` below `2^(i-1)`;
`cq·(fB + 2) + 1 ≤ A`, `cq·(FB + 2) + 1 ≤ A` (`cq = 2·bc/12289 + 1`); and
`rangeU (2^(i-1)) W (imE i) (Λq · + 2⁻⁶⁴) 1.8205 (L + 1) A`. -/
theorem checkRange_of_checkP (C : Choices) (ht : C.target = .scaleFirst) {L : ℕ}
    (hL : L + 1 ≤ 10) (δq : ℕ → ℚ) (k : RawKey (L + 1)) {fB FB σlo σq : ℚ} {Λq : ℕ → ℚ}
    (hk : check C.x C.xn δq k fB FB σlo Λq σq = true) (htw : twOkN C.x.rc (L + 1) = true)
    (hσ : 0 ≤ σlo) (hΛ : ∀ j, 0 ≤ Λq j) (hfB : fB ≤ 2 ^ 40) (hFB : FB ≤ 2 ^ 40) {i W : ℕ}
    {A : ℚ} (hbc : (2 * (2 ^ (L + 1) * 12288) + 1 : ℚ) < 2 ^ (i - 1))
    (hf1 : 2 * (2 ^ (L + 1) * fB) + 1 < (2 : ℚ) ^ (i - 1))
    (hF1 : 2 * (2 ^ (L + 1) * FB) + 1 < (2 : ℚ) ^ (i - 1))
    (hAf : (2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1) * (fB + 2) + 1 ≤ A)
    (hAF : (2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1) * (FB + 2) + 1 ≤ A)
    (hAK : A < 2 ^ (i - 1))
    (hr : rangeU (2 ^ (i - 1)) W (imE i) (fun j => Λq j + 1 / 2 ^ 64) (18205 / 10000) (L + 1)
      A) :
    checkRange C i W k σq = true := by
  have hko := check_ok C.x C.xn hk
  have hT : (storeC C.x C.xn k σq).Ok σlo Λq :=
    storeB_centreP C.x C.xn k σq ▸ CTree.ok_of_okB _ hko.ok
  have hf : ∀ o, ‖evalAt (fun j => (k.f j : ℂ)) (pt (L + 1) o)‖ ≤ fB := fun o =>
    CB.norm_le_of_normLeB (fftB_holds C.x _ (L + 1) k.f o) (hko.hf o)
  have hF : ∀ o, ‖evalAt (fun j => (k.F j : ℂ)) (pt (L + 1) o)‖ ≤ FB := fun o =>
    CB.norm_le_of_normLeB (fftB_holds C.x _ (L + 1) k.F o) (hko.hF o)
  have hl1f : l1Q k.f ≤ 2 ^ (L + 1) * fB := by exact_mod_cast l1Q_le_of_fft k.f hf
  have hl1F : l1Q k.F ≤ 2 ^ (L + 1) * FB := by exact_mod_cast l1Q_le_of_fft k.F hF
  have hmf := nmax_fftW_le { C with word := none } rfl htw le_rfl hL k.f hfB hf
  have hmF := nmax_fftW_le { C with word := none } rfl htw le_rfl hL k.F hFB hF
  have hm1 := nmax_nonneg (fftW { C with word := none } (L + 1) k.F)
  have hfB0 : (0 : ℚ) ≤ fB := by exact_mod_cast (norm_nonneg _).trans (hf (Out.ofIdx _ 0))
  have hcq : (0 : ℚ) ≤ 2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1 := by positivity
  have mf := mul_le_mul_of_nonneg_left (by linarith :
    nmax (L + 1) (fftW { C with word := none } (L + 1) k.f) + 1 ≤ fB + 2) hcq
  have mF := mul_le_mul_of_nonneg_left (by linarith :
    nmax (L + 1) (fftW { C with word := none } (L + 1) k.F) + 1 ≤ FB + 2) hcq
  have pF := mul_nonneg hcq (by linarith :
    0 ≤ nmax (L + 1) (fftW { C with word := none } (L + 1) k.F) + 1)
  have hc1 : 2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1 ≤
      (2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1) * (fB + 2) :=
    le_mul_of_one_le_right hcq (by linarith)
  refine checkRange_of_sf ht htw hbc (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (rangeT_of_rangeU i W (by unfold imE; positivity) _
      (CTree.bnd_of_ok hσ hΛ _ hT) (le_max_of_le_left (by linarith))
      (max_le (by linarith) (by linarith)) hr)

/-! ## Falcon-512 -/

/-- The threshold chain at Falcon-512 (`check`: input bound from `‖F̂‖ ≤ 3500`, `lam512q`, leaves
`≤ 1.8205`), `W = 19`, `E = K/2³²`, for every `K ≥ 2²⁸`. -/
theorem rangeU512 {K : ℚ} (hK : 2 ^ 28 ≤ K) :
    rangeU K 19 (K / 2 ^ 32) (fun j => lam512q j + 1 / 2 ^ 64) (18205 / 10000) 9
      ((2 * (2 * (2 ^ 9 * 12288) + 1) / 12289 + 1) * (3500 + 2) + 1) := by
  simp only [rangeU, devU, lam512q]
  norm_num
  and_intros <;> linarith

/-- **`checkRange` from `check` at Falcon-512**: for a scale-first `C` with tables `twOk C.x.rc`
and a key passing `check` (at any `δq`), `checkRange C i 19 k` holds for every `i ≥ 29`. -/
theorem checkRange_of_check (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ)
    (k : RawKey) (hk : check C.x C.xn δq k = true) (htw : twOk C.x.rc = true) {i : ℕ}
    (hi : 29 ≤ i) : checkRange C i 19 k = true := by
  have hK : (2 : ℚ) ^ 28 ≤ 2 ^ (i - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact checkRange_of_checkP C ht (by norm_num) δq k hk htw (by norm_num)
    (fun j => (lam512q_bounds j).1) (by norm_num) (by norm_num) (lt_of_lt_of_le (by norm_num) hK)
    (lt_of_lt_of_le (by norm_num) hK) (lt_of_lt_of_le (by norm_num) hK) (by norm_num)
    (by norm_num) (lt_of_lt_of_le (by norm_num) hK) (rangeU512 hK)

/-- **32.64 = 64.64 on a key passing `check`** (the 32.64 format: ePrint 2026/1531 §7.4,
p. 39): `sign32_eq_sign64` at `W = 19` for a scale-first `C` with tables `twOk C.x.rc`,
`checkRange` discharged by `checkRange_of_check`. -/
theorem sign32_eq_sign64_of_check (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ)
    (k : RawKey) (hc : check C.x C.xn δq k = true) (htw : twOk C.x.rc = true)
    {m : Type → Type*} [Monad m] [LawfulMonad m] (samp : Fx 64 → Fx 64 → m ℤ) (c : ZPoly) :
    signX { C with word := some 32 } (clampS 19 samp) (storeC C.x C.xn k) k c =
      signX { C with word := some 64 } (clampS 19 samp) (storeC C.x C.xn k) k c :=
  sign32_eq_sign64 C δq 19 k hc (checkRange_of_check C ht δq k hc htw (by norm_num))
    (checkRange_of_check C ht δq k hc htw (by norm_num)) samp c

/-- **32.64 = 64.64 for the signer with the executable SamplerZ on a key passing `check`**
(the 32.64 format: ePrint 2026/1531 §7.4, p. 39): `signMsgZ_32_64` for a scale-first `C` with tables
`twOk C.x.rc`, `checkRange` discharged by `checkRange_of_check`; bit-identical outputs on every
message, salt source, hash and random-bit source. -/
theorem signMsgZ_32_64_of_check (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ)
    (k : RawKey) (hc : check C.x C.xn δq k = true) (htw : twOk C.x.rc = true)
    {m : Type → Type*} [Monad m] [LawfulMonad m] {S M : Type} (ub : ℕ → m ℕ) (salt : m S)
    (hash : S → M → m ZPoly) (msg : M) :
    signMsgX { C with word := some 32 } (fun s => samplerZ falcon512S s ub) salt hash k msg =
      signMsgX { C with word := some 64 } (fun s => samplerZ falcon512S s ub) salt hash k msg :=
  signMsgZ_32_64 C δq k hc (checkRange_of_check C ht δq k hc htw (by norm_num))
    (checkRange_of_check C ht δq k hc htw (by norm_num)) ub salt hash msg

end FalconPrecision.Exec
