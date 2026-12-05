/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Exec.RangeOfCheck

/-! # 32.64 = 64.64 over general check thresholds

`Exec.SignRange` and `Exec.SignRange1024` prove `signX_word` and `sign32_eq_sign64` at the
thresholds of `check` (`‖f̂‖ ≤ 255`, `‖F̂‖ ≤ 3500`, `lam512`) and of `check1024`. Here the same
statements for a scale-first signer at every degree `2^(L+1) ≤ 2¹⁰` and every key passing the
parametric `check … fB FB σlo Λq σq`, under explicit numeric side conditions on the thresholds:

* `tgtE B`, `targetX_refP`: with `‖f̂‖, ‖F̂‖ ≤ B` the unbounded scale-first target is within
  `tgtE B` of the exact one (one bound for every degree `≤ 2¹⁰`).
* `leafR_rootP`: on a key passing `check` and `checkRange C i W k σq` with
  `gBP Λq (2^(i-1)) (L + 1) (tgtE (max fB FB)) ≤ imE i`, every leaf centre has `|Im t̄| ≤ imE i`.
* `signX_wordP`, `sign32_eq_sign64P`, `signMsgX_wordP`, `signMsgZ_wordP`, `signMsgZ_32_64P`: the
  signing attempt and the signer on `(i + 64)`-bit words are the unbounded ones; 32.64 = 64.64.
* `SideP L i W fB FB Λq`: the inequalities on the thresholds alone (`bc`, `‖f‖₁`, `‖F‖₁`, the
  target bound, `rangeU`, `gBP`) under which `check` implies `checkRange` (`checkRange_of_sideP`,
  from `checkRange_of_checkP`) and the leaf-centre condition. `signX_word_of_checkP`,
  `sign32_eq_sign64_of_checkP`, `signMsgZ_word_of_checkP`, `signMsgZ_32_64_of_checkP`: `check`,
  the tables `twOkN C.x.rc (L + 1)`, `C.target = .scaleFirst`, `L + 1 ≤ 10`, `σlo ≥ 0`, `Λq ≥ 0`,
  `fB, FB ≤ 2⁴⁰` and `SideP`; the word forms also `1 ≤ i ≤ 64`, the SamplerZ forms the clamp
  identity `hP` (`clampS_samplerZ`, `clampS_samplerZ1024`).

Instances at the thresholds of ePrint 2026/1531 Table 5 (p. 42) marked "Yes":
`Exec.RangeOfCheckYes`.

Not proved here: that any key passes `check` at any thresholds (not proved for any key); that
`SideP` holds at given thresholds (a premise; decided per instance); the multiply-first order;
sampler answers outside `⌊t̄⌋ ± W` other than SamplerZ; `i > 64`; key expansion `storeC` on words
(unbounded `Int` in both signers); that a word implementation of each operation computes
`Fx.wrap` of the unbounded result; Compress and its restart. -/

@[expose] public section

open FalconPrecision.Errors.FFTRec FalconPrecision.Errors.FFTDef FalconPrecision.Errors.FFSamp
  FalconPrecision.Errors.FFTReal FalconPrecision.Errors.Fixed ComplexConjugate

namespace FalconPrecision.Exec

/-! ## The target -/

/-- Bound on the error of the unbounded scale-first target at degree `≤ 2¹⁰` with
`‖f̂‖, ‖F̂‖ ≤ B`. -/
noncomputable def tgtE (B : ℝ) : ℝ :=
  4 / 2 ^ 64 + 2 ^ 30 * (7072 / 10000 / 2 ^ 64 * B + 4 / 2 ^ 64) + 3 * B / 2 ^ 36

theorem norm_evalAt_cP {L : ℕ} {c : ZPoly L} (hc : ∀ j, |c j| < 12289) (o : Out L) :
    ‖evalAt (fun j => (c j : ℂ)) (pt L o)‖ ≤ 2 ^ L * 12288 := by
  have := norm_evalAt_le (fun j => (c j : ℂ)) (pt L o) (norm_pt L o) 12288 fun j => by
    rw [Complex.norm_intCast]
    have : |c j| ≤ 12288 := by linarith [hc j]
    exact_mod_cast this
  push_cast at this
  exact this

/-- `fftW_errN` at degree `≤ 2¹⁰` with `4^L ≤ 2²⁰`. -/
theorem fftW_err10 (C : Choices) (hw : C.word = none) {N : ℕ} (htw : twOkN C.x.rc N = true)
    {L : ℕ} (hL : L ≤ N) (hL10 : L ≤ 10) (a : Fin (2 ^ L) → ℤ) {B : ℝ}
    (ha : ∀ o, ‖evalAt (fun j => (a j : ℂ)) (pt L o)‖ ≤ B) (o : Out L) :
    ‖(fftW C L a o).toC - evalAt (fun j => (a j : ℂ)) (pt L o)‖ ≤
      2 ^ 20 * (7072 / 10000 / 2 ^ 64 * B + 4 / 2 ^ 64) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (ha o)
  refine (fftW_errN C hw htw B L hL a ha o).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  calc (4 : ℝ) ^ L ≤ 4 ^ 10 := pow_le_pow_right₀ (by norm_num) hL10
    _ = 2 ^ 20 := by norm_num

section TargetP

variable (C : Choices) (hw : C.word = none) {L : ℕ} (hL : L ≤ 10) (htw : twOkN C.x.rc L = true)
  (f F c : ZPoly L) (hc : ∀ j, |c j| < 12289)
include hw hL htw hc

theorem norm_fftW_cP (o : Out L) : ‖(fftW C L c o).toC‖ ≤ 2 ^ L * 12288 + 1 := by
  have h2 : (2 : ℝ) ^ L ≤ 1024 := (pow_le_pow_right₀ (by norm_num) hL).trans (by norm_num)
  have hcB := norm_evalAt_cP hc o
  have Ec := fftW_err10 C hw htw le_rfl hL c (fun o => (norm_evalAt_cP hc o).trans
    (by linarith : (2 : ℝ) ^ L * 12288 ≤ 12582912)) o
  norm_num at Ec
  linarith [norm_le_norm_add_norm_sub' (fftW C L c o).toC (evalAt (fun j => (c j : ℂ)) (pt L o))]

/-- **Target error** at degree `2^L ≤ 2¹⁰`: with `‖f̂‖, ‖F̂‖ ≤ B`, the unbounded scale-first
target is within `tgtE B` of the exact one, in both components. -/
theorem targetX_refP (ht : C.target = .scaleFirst) {B : ℝ}
    (hf : ∀ o, ‖evalAt (fun j => (f j : ℂ)) (pt L o)‖ ≤ B)
    (hF : ∀ o, ‖evalAt (fun j => (F j : ℂ)) (pt L o)‖ ≤ B) (o : Out L) :
    ‖((targetX C f F c).1 o).toC - (tRef f F c).1 o‖ ≤ tgtE B ∧
      ‖((targetX C f F c).2 o).toC - (tRef f F c).2 o‖ ≤ tgtE B := by
  have h2 : (2 : ℝ) ^ L ≤ 1024 := (pow_le_pow_right₀ (by norm_num) hL).trans (by norm_num)
  have Ec := fftW_err10 C hw htw le_rfl hL c (fun o => (norm_evalAt_cP hc o).trans
    (by linarith : (2 : ℝ) ^ L * 12288 ≤ 12582912)) o
  have Ef := fftW_err10 C hw htw le_rfl hL f hf o
  have EF := fftW_err10 C hw htw le_rfl hL F hF o
  norm_num at Ec
  have hcB := norm_evalAt_cP hc o
  have hfB := hf o
  have hFB := hF o
  set ce := evalAt (fun j => (c j : ℂ)) (pt L o)
  set fe := evalAt (fun j => (f j : ℂ)) (pt L o)
  set Fe := evalAt (fun j => (F j : ℂ)) (pt L o)
  have nc : ‖(fftW C L c o).toC‖ ≤ 12582913 := by
    linarith [norm_le_norm_add_norm_sub' (fftW C L c o).toC ce]
  simp only [targetX, ht, hw, wordFn, memo_eq, Cx.wr_id, Cx.mulW_id, tRef]
  set qh := divqX C.x.rm C.qinv (fftW C L c o)
  have hq : ‖qh.toC - ce / 12289‖ ≤ 3 / 2 ^ 36 := by
    have h1 : ‖qh.toC - (fftW C L c o).toC / 12289‖ ≤
        2 / 2 ^ 64 + 2 * ‖(fftW C L c o).toC‖ / 2 ^ 64 := divqX_err C.x.rm C.qinv _
    rw [show qh.toC - ce / 12289 = (qh.toC - (fftW C L c o).toC / 12289) +
      ((fftW C L c o).toC - ce) / 12289 by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hqn : ‖qh.toC‖ ≤ 1024 := by
    have := norm_le_norm_add_norm_sub' qh.toC (ce / 12289)
    rw [norm_div, Complex.norm_ofNat] at this
    linarith
  unfold tgtE
  constructor
  · have e := norm_prod_err (x := -(ce / 12289)) (y := Fe)
      (Cx.mul_err C.x.rm qh.neg (fftW C L F o))
    rw [Cx.toC_neg, norm_neg, neg_sub_neg, norm_sub_rev (ce / 12289)] at e
    rw [show -(ce * Fe) / 12289 = -(ce / 12289) * Fe by ring]
    have m1 := mul_le_mul hqn EF (norm_nonneg _) (by norm_num)
    have m2 := mul_le_mul hq hFB (norm_nonneg _) (by norm_num)
    linarith
  · have e := norm_prod_err (x := ce / 12289) (y := fe) (Cx.mul_err C.x.rm qh (fftW C L f o))
    rw [show ce * fe / 12289 = ce / 12289 * fe by ring]
    have m1 := mul_le_mul hqn Ef (norm_nonneg _) (by norm_num)
    have m2 := mul_le_mul hq hfB (norm_nonneg _) (by norm_num)
    linarith

/-- The unbounded scale-first target within `checkRange`'s root bound at degree `2^L ≤ 2¹⁰`. -/
theorem targetX_norm_sfP (ht : C.target = .scaleFirst) (o : Out L) :
    ‖((targetX C f F c).1 o).toC‖ ≤ ((max ((2 * (2 * (2 ^ L * 12288) + 1) / 12289 + 1) *
        (nmax L (fftW C L F) + 1) + 1) ((2 * (2 * (2 ^ L * 12288) + 1) / 12289 + 1) *
        (nmax L (fftW C L f) + 1) + 1) : ℚ) : ℝ) ∧
      ‖((targetX C f F c).2 o).toC‖ ≤ ((max ((2 * (2 * (2 ^ L * 12288) + 1) / 12289 + 1) *
        (nmax L (fftW C L F) + 1) + 1) ((2 * (2 * (2 ^ L * 12288) + 1) / 12289 + 1) *
        (nmax L (fftW C L f) + 1) + 1) : ℚ) : ℝ) := by
  have hX : (0 : ℝ) ≤ 2 ^ L := by positivity
  have hq := norm_divqX_le C.x.rm C.qinv (fftW C L c o) (norm_fftW_cP C hw hL htw c hc o)
  have hqc : ‖(divqX C.x.rm C.qinv (fftW C L c o)).toC‖ ≤
      2 * (2 * (2 ^ L * 12288) + 1) / 12289 + 1 := by linarith
  have hc0 : (0 : ℝ) ≤ 2 * (2 * (2 ^ L * 12288) + 1) / 12289 + 1 := by positivity
  simp only [targetX, ht, hw, wordFn, memo_eq, Cx.wr_id, Cx.mulW_id]
  have h0 := norm_le_nmax (fftW C L F) o
  have h1 := norm_le_nmax (fftW C L f) o
  have m0 := mul_le_mul hqc h0 (norm_nonneg _) hc0
  have m1 := mul_le_mul hqc h1 (norm_nonneg _) hc0
  have p0 := Cx.norm_mul_le C.x.rm (divqX C.x.rm C.qinv (fftW C L c o)).neg (fftW C L F o)
  have p1 := Cx.norm_mul_le C.x.rm (divqX C.x.rm C.qinv (fftW C L c o)) (fftW C L f o)
  rw [Cx.toC_neg, norm_neg] at p0
  push_cast
  constructor
  · exact le_max_of_le_left (by linarith [p0, m0])
  · exact le_max_of_le_right (by linarith [p1, m1])

end TargetP

section TargetWordP

variable (C : Choices) {L : ℕ} (htw : twOkN C.x.rc L = true) (hL : L ≤ 10) {i : ℕ} (hi : 1 ≤ i)
  (f F c : ZPoly L) (hc : ∀ j, |c j| < 12289) (hbc : (2 * (2 ^ L * 12288) + 1 : ℚ) < 2 ^ (i - 1))
  (hf : 2 * l1Q f + 1 < (2 : ℚ) ^ (i - 1)) (hF : 2 * l1Q F + 1 < (2 : ℚ) ^ (i - 1))
include htw hL hi hc hbc hf hF

theorem fftW_word_targetP :
    fftW { C with word := some i } L c = fftW { C with word := none } L c ∧
      fftW { C with word := some i } L f = fftW { C with word := none } L f ∧
      fftW { C with word := some i } L F = fftW { C with word := none } L F := by
  have hbc' : 2 * ((2 : ℝ) ^ L * 12288) + 1 < 2 ^ (i - 1) := by exact_mod_cast hbc
  have hf' : 2 * (l1Q f : ℝ) + 1 < 2 ^ (i - 1) := by exact_mod_cast hf
  have hF' : 2 * (l1Q F : ℝ) + 1 < 2 ^ (i - 1) := by exact_mod_cast hF
  exact ⟨fftW_wordN C hL htw hi _ hbc' L le_rfl c (norm_evalAt_cP hc),
    fftW_wordN C hL htw hi _ hf' L le_rfl f (norm_evalAt_le_l1 f),
    fftW_wordN C hL htw hi _ hF' L le_rfl F (norm_evalAt_le_l1 F)⟩

theorem targetX_word_sfP (ht : C.target = .scaleFirst)
    (h0 : (2 * (2 * (2 ^ L * 12288) + 1) / 12289 + 1) *
      (nmax L (fftW { C with word := none } L F) + 1) + 1 < (2 : ℚ) ^ (i - 1))
    (h1 : (2 * (2 * (2 ^ L * 12288) + 1) / 12289 + 1) *
      (nmax L (fftW { C with word := none } L f) + 1) + 1 < (2 : ℚ) ^ (i - 1)) :
    targetX { C with word := some i } f F c = targetX { C with word := none } f F c := by
  obtain ⟨ec, ef, eF⟩ := fftW_word_targetP C htw hL hi f F c hc hbc hf hF
  have h0' := (Rat.cast_lt (K := ℝ)).2 h0
  have h1' := (Rat.cast_lt (K := ℝ)).2 h1
  push_cast at h0' h1'
  have hX : (0 : ℝ) ≤ 2 ^ L := by positivity
  have hc0 : (0 : ℝ) ≤ 2 * (2 * (2 ^ L * 12288) + 1) / 12289 + 1 := by positivity
  have hq : ∀ o, ‖(divqX C.x.rm C.qinv (fftW { C with word := none } L c o)).toC‖ ≤
      2 * (2 * (2 ^ L * 12288) + 1) / 12289 + 1 := fun o => by
    have := norm_divqX_le C.x.rm C.qinv _ (norm_fftW_cP { C with word := none } rfl hL htw c hc o)
    linarith
  have key : ∀ (g : ZPoly L) (o : Out L), (2 * (2 * (2 ^ L * 12288) + 1) / 12289 + 1) *
      ((nmax L (fftW { C with word := none } L g) : ℝ) + 1) + 1 < 2 ^ (i - 1) →
      ‖(divqX C.x.rm C.qinv (fftW { C with word := none } L c o)).toC‖ *
        ‖(fftW { C with word := none } L g o).toC‖ + 2 / 2 ^ 64 < 2 ^ (i - 1) ∧
      ‖(divqX C.x.rm C.qinv (fftW { C with word := none } L c o)).toC‖ < 2 ^ (i - 1) :=
    fun g o hg => by
      have h := norm_le_nmax (fftW { C with word := none } L g) o
      have m := mul_le_mul (hq o) h (norm_nonneg _) hc0
      have p := mul_nonneg hc0 ((norm_nonneg _).trans h)
      constructor <;> linarith [hq o]
  obtain ⟨x, xn, tg, qi, wd, rch, sl, cap, b2, ib, sc⟩ := C
  change tg = _ at ht
  subst ht
  simp only [targetX, memo_eq, wordFn_none, Cx.wr_id, Cx.mulW_id]
  rw [ec, ef, eF]
  dsimp only at hq key ⊢
  refine Prod.ext (funext fun o => ?_) (funext fun o => ?_) <;> dsimp only
  · obtain ⟨hm, hqi⟩ := key F o h0'
    rw [← norm_neg, ← Cx.toC_neg] at hm
    rw [Cx.wr_some hi hqi, Cx.wr_some hi (by rw [Cx.toC_neg, norm_neg]; exact hqi),
      Cx.mulW_some hi _ hm]
  · obtain ⟨hm, hqi⟩ := key f o h1'
    rw [Cx.wr_some hi hqi, Cx.mulW_some hi _ hm]

end TargetWordP

/-! ## Leaf centres and words -/

/-- `checkRange` of a scale-first signer at degree `2^(L+1)`, by parts. -/
theorem checkRange_sfP {C : Choices} {L i W : ℕ} {k : RawKey (L + 1)} {σq : ℚ}
    (ht : C.target = .scaleFirst) (h : checkRange C i W k σq = true) :
    twOkN C.x.rc (L + 1) = true ∧ (2 * (2 ^ (L + 1) * 12288) + 1 : ℚ) < 2 ^ (i - 1) ∧
      2 * l1Q k.f + 1 < (2 : ℚ) ^ (i - 1) ∧ 2 * l1Q k.F + 1 < (2 : ℚ) ^ (i - 1) ∧
      (2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1) *
        (nmax (L + 1) (fftW { C with word := none } (L + 1) k.F) + 1) + 1 < (2 : ℚ) ^ (i - 1) ∧
      (2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1) *
        (nmax (L + 1) (fftW { C with word := none } (L + 1) k.f) + 1) + 1 < (2 : ℚ) ^ (i - 1) ∧
      rangeT i W (imE i) (storeC C.x C.xn k σq)
        (max ((2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1) *
          (nmax (L + 1) (fftW { C with word := none } (L + 1) k.F) + 1) + 1)
        ((2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1) *
          (nmax (L + 1) (fftW { C with word := none } (L + 1) k.f) + 1) + 1)) = true := by
  obtain ⟨x, xn, tg, qi, wd, rch, sl, cap, b2, ib, sc⟩ := C
  change tg = _ at ht
  subst ht
  simp only [checkRange, Bool.and_eq_true, List.all_eq_true, List.mem_append,
    List.mem_cons, List.not_mem_nil, fitsQ, decide_eq_true_eq] at h
  obtain ⟨⟨htw, hfit⟩, hrng⟩ := h
  exact ⟨htw, hfit _ (Or.inl (Or.inl rfl)), hfit _ (Or.inl (Or.inr (Or.inl rfl))),
    hfit _ (Or.inl (Or.inr (Or.inr (Or.inl rfl)))), hfit _ (Or.inr (Or.inr (Or.inl rfl))),
    hfit _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hrng⟩

/-- The shared lemma at the root, over the thresholds: for a scale-first `C`, a key of degree
`2^(L+1) ≤ 2¹⁰` passing `check` at `fB, FB, σlo, Λq ≥ 0, σq` and `checkRange C i W k σq`, and
`gBP Λq (2^(i-1)) (L + 1) (tgtE (max fB FB)) ≤ imE i`, every leaf centre of the unbounded signer on
a hash with `|c j| < q` has `|Im t̄| ≤ imE i`. -/
theorem leafR_rootP (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ) {L : ℕ}
    (hL : L + 1 ≤ 10) (i W : ℕ) (hi64 : i ≤ 64) (k : RawKey (L + 1)) {fB FB σlo σq : ℚ}
    {Λq : ℕ → ℚ} (hΛ : ∀ j, 0 ≤ Λq j) (hk : check C.x C.xn δq k fB FB σlo Λq σq = true)
    (hr : checkRange C i W k σq = true)
    (hG : gBP (fun j => (Λq j : ℝ)) (2 ^ (i - 1)) (L + 1) (tgtE (max fB FB)) ≤ imE i)
    (c : ZPoly (L + 1)) (hc : ∀ j, |c j| < 12289) :
    ∀ x, LeafR { C with word := none } W (storeC C.x C.xn k σq)
      (targetX { C with word := none } k.f k.F c).1
      (targetX { C with word := none } k.f k.F c).2 x → |x.im.toReal| ≤ imE i := by
  have hko := check_ok C.x C.xn hk
  have hT : (storeC C.x C.xn k σq).Ok σlo Λq :=
    storeB_centreP C.x C.xn k σq ▸ CTree.ok_of_okB _ hko.ok
  have hR : (storeC C.x C.xn k σq).realB = true := storeB_centreP C.x C.xn k σq ▸ hko.real
  have hf : ∀ o, ‖evalAt (fun j => (k.f j : ℂ)) (pt (L + 1) o)‖ ≤ max (fB : ℝ) FB := fun o =>
    (CB.norm_le_of_normLeB (fftB_holds C.x _ (L + 1) k.f o) (hko.hf o))
      |>.trans (le_max_left _ _)
  have hF : ∀ o, ‖evalAt (fun j => (k.F j : ℂ)) (pt (L + 1) o)‖ ≤ max (fB : ℝ) FB := fun o =>
    (CB.norm_le_of_normLeB (fftB_holds C.x _ (L + 1) k.F o) (hko.hF o))
      |>.trans (le_max_right _ _)
  obtain ⟨htw, -, -, -, -, -, hrng⟩ := checkRange_sfP ht hr
  exact (ffsX_soundN { C with word := none } rfl htw (Λ := fun j => (Λq j : ℝ))
    (fun j => ⟨hΛ j, le_rfl⟩) i W hi64 (imE i) _ le_rfl hT hR _ _ _
    (fun o => targetX_norm_sfP { C with word := none } rfl hL htw k.f k.F c hc ht o) hrng _ _
    (isReal_tRef k.f k.F c).1 (isReal_tRef k.f k.F c).2 _
    (fun o => targetX_refP { C with word := none } rfl hL htw k.f k.F c hc ht hf hF o) hG).1

/-- **No reduction changes a value of the signing attempt, over the thresholds**: for a
scale-first `C` and a key of degree `2^(L+1) ≤ 2¹⁰` passing `check` at `fB, FB, σlo, Λq ≥ 0, σq`
and `checkRange C i W k σq`, with `gBP Λq (2^(i-1)) (L + 1) (tgtE (max fB FB)) ≤ imE i` and sampler
answers within `W` of `⌊t̄⌋`, the signing attempt on `(i + 64)`-bit words (`1 ≤ i ≤ 64`) is the
unbounded one, in every lawful monad. -/
theorem signX_wordP (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ) {L : ℕ}
    (hL : L + 1 ≤ 10) (i W : ℕ) (hi : 1 ≤ i) (hi64 : i ≤ 64) (k : RawKey (L + 1))
    {fB FB σlo σq : ℚ} {Λq : ℕ → ℚ} (hΛ : ∀ j, 0 ≤ Λq j)
    (hc : check C.x C.xn δq k fB FB σlo Λq σq = true) (hk : checkRange C i W k σq = true)
    (hG : gBP (fun j => (Λq j : ℝ)) (2 ^ (i - 1)) (L + 1) (tgtE (max fB FB)) ≤ imE i)
    {m : Type → Type*} [Monad m] [LawfulMonad m] (samp : Fx 64 → Fx 64 → m ℤ)
    (c : ZPoly (L + 1)) :
    signX { C with word := some i } (clampS W samp) (storeC C.x C.xn k σq) k c =
      signX { C with word := none } (clampS W samp) (storeC C.x C.xn k σq) k c := by
  unfold signX
  by_cases hcq : ∀ j, |c j| < 12289
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcq), ite_eq_right_of_eq_false _ _ (eq_false hcq)]
  have hlf := leafR_rootP C ht δq hL i W hi64 k hΛ hc hk hG c hcq
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcq), ite_eq_left_of_eq_true _ _ (eq_true hcq)]
  obtain ⟨htw, hbc, hf, hF, h0, h1, hrng⟩ := checkRange_sfP ht hk
  rw [targetX_word_sfP C htw hL hi k.f k.F c hcq hbc hf hF ht h0 h1,
    ffsX_wordN C htw i W hi hi64 (imE i) _ (storeC C.x C.xn k σq) le_rfl _ _ _
      (fun o => targetX_norm_sfP { C with word := none } rfl hL htw k.f k.F c hcq ht o) hrng hlf]

/-- **32.64 = 64.64, over the thresholds**: `signX_wordP` at `i = 32` and `i = 64`: on a key
passing `check` at `fB, FB, σlo, Λq ≥ 0, σq` and `checkRange` at `i = 32` and `64`, with the leaf
condition `gBP Λq (2^(i-1)) (L + 1) (tgtE (max fB FB)) ≤ imE i` at both, the signing attempts on
96-bit and 128-bit words are bit-identical (scale-first, sampler answers within `W` of `⌊t̄⌋`). -/
theorem sign32_eq_sign64P (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ) {L : ℕ}
    (hL : L + 1 ≤ 10) (W : ℕ) (k : RawKey (L + 1)) {fB FB σlo σq : ℚ} {Λq : ℕ → ℚ}
    (hΛ : ∀ j, 0 ≤ Λq j) (hc : check C.x C.xn δq k fB FB σlo Λq σq = true)
    (h32 : checkRange C 32 W k σq = true) (h64 : checkRange C 64 W k σq = true)
    (hG32 : gBP (fun j => (Λq j : ℝ)) (2 ^ 31) (L + 1) (tgtE (max fB FB)) ≤ imE 32)
    (hG64 : gBP (fun j => (Λq j : ℝ)) (2 ^ 63) (L + 1) (tgtE (max fB FB)) ≤ imE 64)
    {m : Type → Type*} [Monad m] [LawfulMonad m] (samp : Fx 64 → Fx 64 → m ℤ)
    (c : ZPoly (L + 1)) :
    signX { C with word := some 32 } (clampS W samp) (storeC C.x C.xn k σq) k c =
      signX { C with word := some 64 } (clampS W samp) (storeC C.x C.xn k σq) k c :=
  (signX_wordP C ht δq hL 32 W (by norm_num) (by norm_num) k hΛ hc h32 hG32 samp c).trans
    (signX_wordP C ht δq hL 64 W (by norm_num) le_rfl k hΛ hc h64 hG64 samp c).symm

/-- **No reduction changes the signer's output, over the thresholds**: `signX_wordP` for the
signer `signMsgX … σq` (restart loop, salt, norm check; key expansion unbounded in both), every
sampler family clamped to `⌊t̄⌋ ± W`, every salt source, hash and message. -/
theorem signMsgX_wordP (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ) {L : ℕ}
    (hL : L + 1 ≤ 10) (i W : ℕ) (hi : 1 ≤ i) (hi64 : i ≤ 64) (k : RawKey (L + 1))
    {fB FB σlo σq : ℚ} {Λq : ℕ → ℚ} (hΛ : ∀ j, 0 ≤ Λq j)
    (hc : check C.x C.xn δq k fB FB σlo Λq σq = true) (hk : checkRange C i W k σq = true)
    (hG : gBP (fun j => (Λq j : ℝ)) (2 ^ (i - 1)) (L + 1) (tgtE (max fB FB)) ≤ imE i)
    {m : Type → Type*} [Monad m] [LawfulMonad m] {S M : Type}
    (sampF : SampChoices → Fx 64 → Fx 64 → m ℤ) (salt : m S)
    (hash : S → M → m (ZPoly (L + 1))) (msg : M) :
    signMsgX { C with word := some i } (fun s => clampS W (sampF s)) salt hash k msg σq =
      signMsgX { C with word := none } (fun s => clampS W (sampF s)) salt hash k msg σq :=
  signMsgX_congrP _ salt hash k msg σq rfl rfl (accX_congrP rfl rfl k)
    (funext fun c => signX_wordP C ht δq hL i W hi hi64 k hΛ hc hk hG (sampF C.samp) c)

/-- **The signer with SamplerZ on words, over the thresholds**: `signMsgX_wordP` at `W = 19` for
SamplerZ at any parameters `P` that clamping to `⌊t̄⌋ ± 19` leaves unchanged (`hP`; Falcon-512:
`clampS_samplerZ`, Falcon-1024: `clampS_samplerZ1024`), unclamped. -/
theorem signMsgZ_wordP (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ) {L : ℕ}
    (hL : L + 1 ≤ 10) (i : ℕ) (hi : 1 ≤ i) (hi64 : i ≤ 64) (k : RawKey (L + 1))
    {fB FB σlo σq : ℚ} {Λq : ℕ → ℚ} (hΛ : ∀ j, 0 ≤ Λq j)
    (hc : check C.x C.xn δq k fB FB σlo Λq σq = true) (hk : checkRange C i 19 k σq = true)
    (hG : gBP (fun j => (Λq j : ℝ)) (2 ^ (i - 1)) (L + 1) (tgtE (max fB FB)) ≤ imE i)
    {m : Type → Type*} [Monad m] [LawfulMonad m] {S M : Type} (P : SampParams) (ub : ℕ → m ℕ)
    (hP : ∀ s, clampS 19 (samplerZ P s ub) = samplerZ P s ub) (salt : m S)
    (hash : S → M → m (ZPoly (L + 1))) (msg : M) :
    signMsgX { C with word := some i } (fun s => samplerZ P s ub) salt hash k msg σq =
      signMsgX { C with word := none } (fun s => samplerZ P s ub) salt hash k msg σq := by
  have e : (fun s => samplerZ P s ub) = fun s => clampS 19 (samplerZ P s ub) :=
    funext fun s => (hP s).symm
  rw [e]
  exact signMsgX_wordP C ht δq hL i 19 hi hi64 k hΛ hc hk hG _ salt hash msg

/-- **32.64 = 64.64 for the signer with SamplerZ, over the thresholds**: `signMsgZ_wordP` at
`i = 32` and `i = 64`; bit-identical outputs on every message, salt source, hash and random-bit
source. -/
theorem signMsgZ_32_64P (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ) {L : ℕ}
    (hL : L + 1 ≤ 10) (k : RawKey (L + 1)) {fB FB σlo σq : ℚ} {Λq : ℕ → ℚ}
    (hΛ : ∀ j, 0 ≤ Λq j) (hc : check C.x C.xn δq k fB FB σlo Λq σq = true)
    (h32 : checkRange C 32 19 k σq = true) (h64 : checkRange C 64 19 k σq = true)
    (hG32 : gBP (fun j => (Λq j : ℝ)) (2 ^ 31) (L + 1) (tgtE (max fB FB)) ≤ imE 32)
    (hG64 : gBP (fun j => (Λq j : ℝ)) (2 ^ 63) (L + 1) (tgtE (max fB FB)) ≤ imE 64)
    {m : Type → Type*} [Monad m] [LawfulMonad m] {S M : Type} (P : SampParams) (ub : ℕ → m ℕ)
    (hP : ∀ s, clampS 19 (samplerZ P s ub) = samplerZ P s ub) (salt : m S)
    (hash : S → M → m (ZPoly (L + 1))) (msg : M) :
    signMsgX { C with word := some 32 } (fun s => samplerZ P s ub) salt hash k msg σq =
      signMsgX { C with word := some 64 } (fun s => samplerZ P s ub) salt hash k msg σq :=
  (signMsgZ_wordP C ht δq hL 32 (by norm_num) (by norm_num) k hΛ hc h32 hG32 P ub hP salt hash
    msg).trans
    (signMsgZ_wordP C ht δq hL 64 (by norm_num) le_rfl k hΛ hc h64 hG64 P ub hP salt hash msg).symm

/-! ## From `check` alone -/

/-- The side conditions on the thresholds at degree `2^(L+1)`, budget `InRange i`, sampler bound
`W`: `bc`, `2·2^(L+1)·fB + 1`, `2·2^(L+1)·FB + 1` and the target bound
`A = cq·(max fB FB + 2) + 1` (`cq = 2·bc/12289 + 1`) below `2^(i-1)`; the threshold chain
`rangeU (2^(i-1)) W (imE i) (Λq · + 2⁻⁶⁴) 1.8205 (L + 1) A`; the leaf-centre condition
`gBP Λq (2^(i-1)) (L + 1) (tgtE (max fB FB)) ≤ imE i`. -/
structure SideP (L i W : ℕ) (fB FB : ℚ) (Λq : ℕ → ℚ) : Prop where
  bc : (2 * (2 ^ (L + 1) * 12288) + 1 : ℚ) < 2 ^ (i - 1)
  l1f : 2 * (2 ^ (L + 1) * fB) + 1 < (2 : ℚ) ^ (i - 1)
  l1F : 2 * (2 ^ (L + 1) * FB) + 1 < (2 : ℚ) ^ (i - 1)
  tgt : (2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1) * (max fB FB + 2) + 1 < (2 : ℚ) ^ (i - 1)
  rng : rangeU (2 ^ (i - 1)) W (imE i) (fun j => Λq j + 1 / 2 ^ 64) (18205 / 10000) (L + 1)
    ((2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1) * (max fB FB + 2) + 1)
  leaf : gBP (fun j => (Λq j : ℝ)) (2 ^ (i - 1)) (L + 1) (tgtE (max fB FB)) ≤ imE i

/-- **`checkRange` from `check` and `SideP`**: `checkRange_of_checkP` with the target bound
`cq·(max fB FB + 2) + 1`. -/
theorem checkRange_of_sideP (C : Choices) (ht : C.target = .scaleFirst) {L : ℕ}
    (hL : L + 1 ≤ 10) (δq : ℕ → ℚ) (k : RawKey (L + 1)) {fB FB σlo σq : ℚ} {Λq : ℕ → ℚ}
    (hk : check C.x C.xn δq k fB FB σlo Λq σq = true) (htw : twOkN C.x.rc (L + 1) = true)
    (hσ : 0 ≤ σlo) (hΛ : ∀ j, 0 ≤ Λq j) (hfB : fB ≤ 2 ^ 40) (hFB : FB ≤ 2 ^ 40) {i W : ℕ}
    (hs : SideP L i W fB FB Λq) : checkRange C i W k σq = true := by
  have hcq : (0 : ℚ) ≤ 2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1 := by positivity
  have mf := mul_le_mul_of_nonneg_left (add_le_add_right (le_max_left fB FB) 2) hcq
  have mF := mul_le_mul_of_nonneg_left (add_le_add_right (le_max_right fB FB) 2) hcq
  exact checkRange_of_checkP C ht hL δq k hk htw hσ hΛ hfB hFB hs.bc hs.l1f hs.l1F
    (by linarith) (by linarith) hs.tgt hs.rng

/-- **No reduction changes a value of the signing attempt, from `check`**: for a scale-first `C`
with tables `twOkN C.x.rc (L + 1)` and a key of degree `2^(L+1) ≤ 2¹⁰` passing `check` at
`fB, FB ≤ 2⁴⁰`, `σlo ≥ 0`, `Λq ≥ 0`, `σq` (at any `δq`), and thresholds with `SideP L i W fB FB Λq`,
the signing attempt on `(i + 64)`-bit words is the unbounded one (sampler answers within `W` of
`⌊t̄⌋`, every lawful monad). -/
theorem signX_word_of_checkP (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ) {L : ℕ}
    (hL : L + 1 ≤ 10) (k : RawKey (L + 1)) {fB FB σlo σq : ℚ} {Λq : ℕ → ℚ}
    (hk : check C.x C.xn δq k fB FB σlo Λq σq = true) (htw : twOkN C.x.rc (L + 1) = true)
    (hσ : 0 ≤ σlo) (hΛ : ∀ j, 0 ≤ Λq j) (hfB : fB ≤ 2 ^ 40) (hFB : FB ≤ 2 ^ 40) {i W : ℕ}
    (hi : 1 ≤ i) (hi64 : i ≤ 64) (hs : SideP L i W fB FB Λq) {m : Type → Type*} [Monad m]
    [LawfulMonad m] (samp : Fx 64 → Fx 64 → m ℤ) (c : ZPoly (L + 1)) :
    signX { C with word := some i } (clampS W samp) (storeC C.x C.xn k σq) k c =
      signX { C with word := none } (clampS W samp) (storeC C.x C.xn k σq) k c :=
  signX_wordP C ht δq hL i W hi hi64 k hΛ hk
    (checkRange_of_sideP C ht hL δq k hk htw hσ hΛ hfB hFB hs) hs.leaf samp c

/-- **32.64 = 64.64 from `check`, over the thresholds** (the 32.64 format: ePrint 2026/1531 §7.4,
p. 39): `signX_word_of_checkP` at `i = 32` and `i = 64`; premises: scale-first, tables
`twOkN C.x.rc (L + 1)`, `check` at thresholds with `σlo ≥ 0`, `Λq ≥ 0`, `fB, FB ≤ 2⁴⁰`, degree
`2^(L+1) ≤ 2¹⁰`, `SideP` at `i = 32` and `i = 64`. -/
theorem sign32_eq_sign64_of_checkP (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ)
    {L : ℕ} (hL : L + 1 ≤ 10) (k : RawKey (L + 1)) {fB FB σlo σq : ℚ} {Λq : ℕ → ℚ}
    (hk : check C.x C.xn δq k fB FB σlo Λq σq = true) (htw : twOkN C.x.rc (L + 1) = true)
    (hσ : 0 ≤ σlo) (hΛ : ∀ j, 0 ≤ Λq j) (hfB : fB ≤ 2 ^ 40) (hFB : FB ≤ 2 ^ 40) {W : ℕ}
    (h32 : SideP L 32 W fB FB Λq) (h64 : SideP L 64 W fB FB Λq) {m : Type → Type*} [Monad m]
    [LawfulMonad m] (samp : Fx 64 → Fx 64 → m ℤ) (c : ZPoly (L + 1)) :
    signX { C with word := some 32 } (clampS W samp) (storeC C.x C.xn k σq) k c =
      signX { C with word := some 64 } (clampS W samp) (storeC C.x C.xn k σq) k c :=
  (signX_word_of_checkP C ht δq hL k hk htw hσ hΛ hfB hFB (by norm_num) (by norm_num) h32 samp
    c).trans
    (signX_word_of_checkP C ht δq hL k hk htw hσ hΛ hfB hFB (by norm_num) le_rfl h64 samp c).symm

/-- **The signer with SamplerZ on words, from `check`**: `signMsgZ_wordP` with `checkRange`
discharged by `checkRange_of_sideP`. -/
theorem signMsgZ_word_of_checkP (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ)
    {L : ℕ} (hL : L + 1 ≤ 10) (k : RawKey (L + 1)) {fB FB σlo σq : ℚ} {Λq : ℕ → ℚ}
    (hk : check C.x C.xn δq k fB FB σlo Λq σq = true) (htw : twOkN C.x.rc (L + 1) = true)
    (hσ : 0 ≤ σlo) (hΛ : ∀ j, 0 ≤ Λq j) (hfB : fB ≤ 2 ^ 40) (hFB : FB ≤ 2 ^ 40) {i : ℕ}
    (hi : 1 ≤ i) (hi64 : i ≤ 64) (hs : SideP L i 19 fB FB Λq) {m : Type → Type*} [Monad m]
    [LawfulMonad m] {S M : Type} (P : SampParams) (ub : ℕ → m ℕ)
    (hP : ∀ s, clampS 19 (samplerZ P s ub) = samplerZ P s ub) (salt : m S)
    (hash : S → M → m (ZPoly (L + 1))) (msg : M) :
    signMsgX { C with word := some i } (fun s => samplerZ P s ub) salt hash k msg σq =
      signMsgX { C with word := none } (fun s => samplerZ P s ub) salt hash k msg σq :=
  signMsgZ_wordP C ht δq hL i hi hi64 k hΛ hk
    (checkRange_of_sideP C ht hL δq k hk htw hσ hΛ hfB hFB hs) hs.leaf P ub hP salt hash msg

/-- **32.64 = 64.64 for the signer with SamplerZ, from `check`, over the thresholds** (the 32.64
format: ePrint 2026/1531 §7.4, p. 39): `signMsgZ_word_of_checkP` at `i = 32` and `i = 64`;
bit-identical outputs on every message, salt source, hash and random-bit source. -/
theorem signMsgZ_32_64_of_checkP (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ)
    {L : ℕ} (hL : L + 1 ≤ 10) (k : RawKey (L + 1)) {fB FB σlo σq : ℚ} {Λq : ℕ → ℚ}
    (hk : check C.x C.xn δq k fB FB σlo Λq σq = true) (htw : twOkN C.x.rc (L + 1) = true)
    (hσ : 0 ≤ σlo) (hΛ : ∀ j, 0 ≤ Λq j) (hfB : fB ≤ 2 ^ 40) (hFB : FB ≤ 2 ^ 40)
    (h32 : SideP L 32 19 fB FB Λq) (h64 : SideP L 64 19 fB FB Λq) {m : Type → Type*} [Monad m]
    [LawfulMonad m] {S M : Type} (P : SampParams) (ub : ℕ → m ℕ)
    (hP : ∀ s, clampS 19 (samplerZ P s ub) = samplerZ P s ub) (salt : m S)
    (hash : S → M → m (ZPoly (L + 1))) (msg : M) :
    signMsgX { C with word := some 32 } (fun s => samplerZ P s ub) salt hash k msg σq =
      signMsgX { C with word := some 64 } (fun s => samplerZ P s ub) salt hash k msg σq :=
  (signMsgZ_word_of_checkP C ht δq hL k hk htw hσ hΛ hfB hFB (by norm_num) (by norm_num) h32 P
    ub hP salt hash msg).trans
    (signMsgZ_word_of_checkP C ht δq hL k hk htw hσ hΛ hfB hFB (by norm_num) le_rfl h64 P ub hP
      salt hash msg).symm

end FalconPrecision.Exec
