/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Exec.SignRangeP

/-! # 32.64 = 64.64 over the parts of `check` that the proof uses

The 32 = 64 theorems of `Exec.RangeOfCheck` and `Exec.SignRangeP` read from `check` (`check_ok`)
only: the exact bounds `‖f̂‖ ≤ fB`, `‖F̂‖ ≤ FB` (from the balls `fftB`), the stored tree
`CTree.Ok σlo Λq` (from `okB`) and its conjugate symmetry `realB`; not `radOkB`, not `ntruB`.
`SignCore P n k fB FB σlo Λq σq` is the conjunction of these four, as `Prop`s on the exact FFT and
on `storeC P n k σq`; `SignCore.of_check`: `check` implies it.

* `checkRange_of_core`: `SignCore`, the tables `twOkN C.x.rc (L + 1)`, `σlo ≥ 0`, `Λq ≥ 0`,
  `fB, FB ≤ 2⁴⁰` and `SideP L i W fB FB Λq` give `checkRange C i W k σq` (as
  `checkRange_of_sideP`).
* `leafR_root_core`, `signX_word_core`: `leafR_rootP` and `signX_wordP` with `SignCore` in place of
  `check`.
* `signX_word_of_core`, `sign32_eq_sign64_of_core`, `signMsgZ_word_of_core`,
  `signMsgZ_32_64_of_core`: `signX_word_of_checkP`, `sign32_eq_sign64_of_checkP`,
  `signMsgZ_word_of_checkP`, `signMsgZ_32_64_of_checkP` with `SignCore` in place of `check` (the
  32.64 format: ePrint 2026/1531 §7.4, p. 39).

Not proved here: that any key satisfies `SignCore` (`Exec.TheoremB` proves it from exact key
quantities at 64 fraction bits); that `SideP` holds at given thresholds; the multiply-first order;
sampler answers outside `⌊t̄⌋ ± W` other than SamplerZ; `i > 64`; key expansion on words; Compress
and its restart. -/

@[expose] public section

open FalconPrecision.Errors.FFTRec FalconPrecision.Errors.FFTDef FalconPrecision.Errors.FFSamp
  FalconPrecision.Errors.FFTReal FalconPrecision.Errors.Fixed

namespace FalconPrecision.Exec

/-- The parts of `check P n δq k fB FB σlo Λq σq` that the 32 = 64 proofs use: exact
`‖f̂‖ ≤ fB`, `‖F̂‖ ≤ FB` at every slot, the stored tree `storeC P n k σq` with `CTree.Ok σlo Λq` and
conjugate-symmetric (`realB`). -/
structure SignCore (P : XChoices) (n : ℕ) {L : ℕ} (k : RawKey (L + 1)) (fB FB σlo : ℚ)
    (Λq : ℕ → ℚ) (σq : ℚ) : Prop where
  hf : ∀ o, ‖evalAt (fun j => (k.f j : ℂ)) (pt (L + 1) o)‖ ≤ fB
  hF : ∀ o, ‖evalAt (fun j => (k.F j : ℂ)) (pt (L + 1) o)‖ ≤ FB
  ok : (storeC P n k σq).Ok σlo Λq
  real : (storeC P n k σq).realB = true

/-- `check` implies `SignCore` at the same thresholds. -/
theorem SignCore.of_check {P : XChoices} {n L : ℕ} {δq : ℕ → ℚ} {k : RawKey (L + 1)}
    {fB FB σlo σq : ℚ} {Λq : ℕ → ℚ} (h : check P n δq k fB FB σlo Λq σq = true) :
    SignCore P n k fB FB σlo Λq σq :=
  have hko := check_ok P n h
  ⟨fun o => CB.norm_le_of_normLeB (fftB_holds P _ (L + 1) k.f o) (hko.hf o),
    fun o => CB.norm_le_of_normLeB (fftB_holds P _ (L + 1) k.F o) (hko.hF o),
    storeB_centreP P n k σq ▸ CTree.ok_of_okB _ hko.ok, storeB_centreP P n k σq ▸ hko.real⟩

/-- **`checkRange` from `SignCore` and `SideP`**: `checkRange_of_sideP` with `SignCore` in place of
`check`. -/
theorem checkRange_of_core (C : Choices) (ht : C.target = .scaleFirst) {L : ℕ}
    (hL : L + 1 ≤ 10) (k : RawKey (L + 1)) {fB FB σlo σq : ℚ} {Λq : ℕ → ℚ}
    (hk : SignCore C.x C.xn k fB FB σlo Λq σq) (htw : twOkN C.x.rc (L + 1) = true)
    (hσ : 0 ≤ σlo) (hΛ : ∀ j, 0 ≤ Λq j) (hfB : fB ≤ 2 ^ 40) (hFB : FB ≤ 2 ^ 40) {i W : ℕ}
    (hs : SideP L i W fB FB Λq) : checkRange C i W k σq = true := by
  have hl1f : l1Q k.f ≤ 2 ^ (L + 1) * fB := by exact_mod_cast l1Q_le_of_fft k.f hk.hf
  have hl1F : l1Q k.F ≤ 2 ^ (L + 1) * FB := by exact_mod_cast l1Q_le_of_fft k.F hk.hF
  have hmf := nmax_fftW_le { C with word := none } rfl htw le_rfl hL k.f hfB hk.hf
  have hmF := nmax_fftW_le { C with word := none } rfl htw le_rfl hL k.F hFB hk.hF
  have hm1 := nmax_nonneg (fftW { C with word := none } (L + 1) k.F)
  have hfB0 : (0 : ℚ) ≤ fB := by exact_mod_cast (norm_nonneg _).trans (hk.hf (Out.ofIdx _ 0))
  have hcq : (0 : ℚ) ≤ 2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1 := by positivity
  have mf := mul_le_mul_of_nonneg_left (by linarith [hmf, le_max_left fB FB] :
    nmax (L + 1) (fftW { C with word := none } (L + 1) k.f) + 1 ≤ max fB FB + 2) hcq
  have mF := mul_le_mul_of_nonneg_left (by linarith [hmF, le_max_right fB FB] :
    nmax (L + 1) (fftW { C with word := none } (L + 1) k.F) + 1 ≤ max fB FB + 2) hcq
  have pF := mul_nonneg hcq (by linarith [hm1] :
    0 ≤ nmax (L + 1) (fftW { C with word := none } (L + 1) k.F) + 1)
  have hc1 : 2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1 ≤
      (2 * (2 * (2 ^ (L + 1) * 12288) + 1) / 12289 + 1) * (max fB FB + 2) :=
    le_mul_of_one_le_right hcq (by linarith [hfB0, le_max_left fB FB])
  refine checkRange_of_sf ht htw hs.bc (by linarith [hl1f, hs.l1f]) (by linarith [hl1F, hs.l1F])
    (by linarith [hc1, hs.tgt]) (by linarith [mF, hs.tgt]) (by linarith [mf, hs.tgt])
    (rangeT_of_rangeU i W (by unfold imE; positivity) _ (CTree.bnd_of_ok hσ hΛ _ hk.ok)
      (le_max_of_le_left (by linarith [pF])) (max_le (by linarith [mF]) (by linarith [mf]))
      hs.rng)

/-- **The leaf centres from `SignCore`**: `leafR_rootP` with `SignCore` in place of `check`. -/
theorem leafR_root_core (C : Choices) (ht : C.target = .scaleFirst) {L : ℕ}
    (hL : L + 1 ≤ 10) (i W : ℕ) (hi64 : i ≤ 64) (k : RawKey (L + 1)) {fB FB σlo σq : ℚ}
    {Λq : ℕ → ℚ} (hΛ : ∀ j, 0 ≤ Λq j) (hk : SignCore C.x C.xn k fB FB σlo Λq σq)
    (hr : checkRange C i W k σq = true)
    (hG : gBP (fun j => (Λq j : ℝ)) (2 ^ (i - 1)) (L + 1) (tgtE (max fB FB)) ≤ imE i)
    (c : ZPoly (L + 1)) (hc : ∀ j, |c j| < 12289) :
    ∀ x, LeafR { C with word := none } W (storeC C.x C.xn k σq)
      (targetX { C with word := none } k.f k.F c).1
      (targetX { C with word := none } k.f k.F c).2 x → |x.im.toReal| ≤ imE i := by
  have hf : ∀ o, ‖evalAt (fun j => (k.f j : ℂ)) (pt (L + 1) o)‖ ≤ max (fB : ℝ) FB := fun o =>
    (hk.hf o).trans (le_max_left _ _)
  have hF : ∀ o, ‖evalAt (fun j => (k.F j : ℂ)) (pt (L + 1) o)‖ ≤ max (fB : ℝ) FB := fun o =>
    (hk.hF o).trans (le_max_right _ _)
  obtain ⟨htw, -, -, -, -, -, hrng⟩ := checkRange_sfP ht hr
  exact (ffsX_soundN { C with word := none } rfl htw (Λ := fun j => (Λq j : ℝ))
    (fun j => ⟨hΛ j, le_rfl⟩) i W hi64 (imE i) _ le_rfl hk.ok hk.real _ _ _
    (fun o => targetX_norm_sfP { C with word := none } rfl hL htw k.f k.F c hc ht o) hrng _ _
    (isReal_tRef k.f k.F c).1 (isReal_tRef k.f k.F c).2 _
    (fun o => targetX_refP { C with word := none } rfl hL htw k.f k.F c hc ht hf hF o) hG).1

/-- **No reduction changes a value of the signing attempt, from `SignCore`**: `signX_wordP` with
`SignCore` in place of `check`. -/
theorem signX_word_core (C : Choices) (ht : C.target = .scaleFirst) {L : ℕ}
    (hL : L + 1 ≤ 10) (i W : ℕ) (hi : 1 ≤ i) (hi64 : i ≤ 64) (k : RawKey (L + 1))
    {fB FB σlo σq : ℚ} {Λq : ℕ → ℚ} (hΛ : ∀ j, 0 ≤ Λq j)
    (hc : SignCore C.x C.xn k fB FB σlo Λq σq) (hk : checkRange C i W k σq = true)
    (hG : gBP (fun j => (Λq j : ℝ)) (2 ^ (i - 1)) (L + 1) (tgtE (max fB FB)) ≤ imE i)
    {m : Type → Type*} [Monad m] [LawfulMonad m] (samp : Fx 64 → Fx 64 → m ℤ)
    (c : ZPoly (L + 1)) :
    signX { C with word := some i } (clampS W samp) (storeC C.x C.xn k σq) k c =
      signX { C with word := none } (clampS W samp) (storeC C.x C.xn k σq) k c := by
  unfold signX
  by_cases hcq : ∀ j, |c j| < 12289
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcq), ite_eq_right_of_eq_false _ _ (eq_false hcq)]
  have hlf := leafR_root_core C ht hL i W hi64 k hΛ hc hk hG c hcq
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcq), ite_eq_left_of_eq_true _ _ (eq_true hcq)]
  obtain ⟨htw, hbc, hf, hF, h0, h1, hrng⟩ := checkRange_sfP ht hk
  rw [targetX_word_sfP C htw hL hi k.f k.F c hcq hbc hf hF ht h0 h1,
    ffsX_wordN C htw i W hi hi64 (imE i) _ (storeC C.x C.xn k σq) le_rfl _ _ _
      (fun o => targetX_norm_sfP { C with word := none } rfl hL htw k.f k.F c hcq ht o) hrng hlf]

/-- **No reduction changes a value of the signing attempt, from `SignCore` and `SideP`**:
`signX_word_of_checkP` with `SignCore` in place of `check`: scale-first `C`, tables
`twOkN C.x.rc (L + 1)`, degree `2^(L+1) ≤ 2¹⁰`, `σlo ≥ 0`, `Λq ≥ 0`, `fB, FB ≤ 2⁴⁰`,
`SideP L i W fB FB Λq`, `1 ≤ i ≤ 64`, sampler answers within `W` of `⌊t̄⌋`. -/
theorem signX_word_of_core (C : Choices) (ht : C.target = .scaleFirst) {L : ℕ}
    (hL : L + 1 ≤ 10) (k : RawKey (L + 1)) {fB FB σlo σq : ℚ} {Λq : ℕ → ℚ}
    (hk : SignCore C.x C.xn k fB FB σlo Λq σq) (htw : twOkN C.x.rc (L + 1) = true)
    (hσ : 0 ≤ σlo) (hΛ : ∀ j, 0 ≤ Λq j) (hfB : fB ≤ 2 ^ 40) (hFB : FB ≤ 2 ^ 40) {i W : ℕ}
    (hi : 1 ≤ i) (hi64 : i ≤ 64) (hs : SideP L i W fB FB Λq) {m : Type → Type*} [Monad m]
    [LawfulMonad m] (samp : Fx 64 → Fx 64 → m ℤ) (c : ZPoly (L + 1)) :
    signX { C with word := some i } (clampS W samp) (storeC C.x C.xn k σq) k c =
      signX { C with word := none } (clampS W samp) (storeC C.x C.xn k σq) k c :=
  signX_word_core C ht hL i W hi hi64 k hΛ hk
    (checkRange_of_core C ht hL k hk htw hσ hΛ hfB hFB hs) hs.leaf samp c

/-- **32.64 = 64.64 from `SignCore`** (the 32.64 format: ePrint 2026/1531 §7.4, p. 39):
`signX_word_of_core` at `i = 32` and `i = 64`. -/
theorem sign32_eq_sign64_of_core (C : Choices) (ht : C.target = .scaleFirst) {L : ℕ}
    (hL : L + 1 ≤ 10) (k : RawKey (L + 1)) {fB FB σlo σq : ℚ} {Λq : ℕ → ℚ}
    (hk : SignCore C.x C.xn k fB FB σlo Λq σq) (htw : twOkN C.x.rc (L + 1) = true)
    (hσ : 0 ≤ σlo) (hΛ : ∀ j, 0 ≤ Λq j) (hfB : fB ≤ 2 ^ 40) (hFB : FB ≤ 2 ^ 40) {W : ℕ}
    (h32 : SideP L 32 W fB FB Λq) (h64 : SideP L 64 W fB FB Λq) {m : Type → Type*} [Monad m]
    [LawfulMonad m] (samp : Fx 64 → Fx 64 → m ℤ) (c : ZPoly (L + 1)) :
    signX { C with word := some 32 } (clampS W samp) (storeC C.x C.xn k σq) k c =
      signX { C with word := some 64 } (clampS W samp) (storeC C.x C.xn k σq) k c :=
  (signX_word_of_core C ht hL k hk htw hσ hΛ hfB hFB (by norm_num) (by norm_num) h32 samp
    c).trans
    (signX_word_of_core C ht hL k hk htw hσ hΛ hfB hFB (by norm_num) le_rfl h64 samp c).symm

/-- **The signer with SamplerZ on words, from `SignCore`**: `signMsgZ_word_of_checkP` with
`SignCore` in place of `check`; SamplerZ at parameters `P` that clamping to `⌊t̄⌋ ± 19` leaves
unchanged (`hP`). -/
theorem signMsgZ_word_of_core (C : Choices) (ht : C.target = .scaleFirst) {L : ℕ}
    (hL : L + 1 ≤ 10) (k : RawKey (L + 1)) {fB FB σlo σq : ℚ} {Λq : ℕ → ℚ}
    (hk : SignCore C.x C.xn k fB FB σlo Λq σq) (htw : twOkN C.x.rc (L + 1) = true)
    (hσ : 0 ≤ σlo) (hΛ : ∀ j, 0 ≤ Λq j) (hfB : fB ≤ 2 ^ 40) (hFB : FB ≤ 2 ^ 40) {i : ℕ}
    (hi : 1 ≤ i) (hi64 : i ≤ 64) (hs : SideP L i 19 fB FB Λq) {m : Type → Type*} [Monad m]
    [LawfulMonad m] {S M : Type} (P : SampParams) (ub : ℕ → m ℕ)
    (hP : ∀ s, clampS 19 (samplerZ P s ub) = samplerZ P s ub) (salt : m S)
    (hash : S → M → m (ZPoly (L + 1))) (msg : M) :
    signMsgX { C with word := some i } (fun s => samplerZ P s ub) salt hash k msg σq =
      signMsgX { C with word := none } (fun s => samplerZ P s ub) salt hash k msg σq := by
  have e : (fun s => samplerZ P s ub) = fun s => clampS 19 (samplerZ P s ub) :=
    funext fun s => (hP s).symm
  rw [e]
  exact signMsgX_congrP _ salt hash k msg σq rfl rfl (accX_congrP rfl rfl k)
    (funext fun c => signX_word_of_core C ht hL k hk htw hσ hΛ hfB hFB hi hi64 hs
      (samplerZ P C.samp ub) c)

/-- **32.64 = 64.64 for the signer with SamplerZ, from `SignCore`** (the 32.64 format: ePrint
2026/1531 §7.4, p. 39): `signMsgZ_word_of_core` at `i = 32` and `i = 64`; bit-identical outputs on
every message, salt source, hash and random-bit source. -/
theorem signMsgZ_32_64_of_core (C : Choices) (ht : C.target = .scaleFirst) {L : ℕ}
    (hL : L + 1 ≤ 10) (k : RawKey (L + 1)) {fB FB σlo σq : ℚ} {Λq : ℕ → ℚ}
    (hk : SignCore C.x C.xn k fB FB σlo Λq σq) (htw : twOkN C.x.rc (L + 1) = true)
    (hσ : 0 ≤ σlo) (hΛ : ∀ j, 0 ≤ Λq j) (hfB : fB ≤ 2 ^ 40) (hFB : FB ≤ 2 ^ 40)
    (h32 : SideP L 32 19 fB FB Λq) (h64 : SideP L 64 19 fB FB Λq) {m : Type → Type*} [Monad m]
    [LawfulMonad m] {S M : Type} (P : SampParams) (ub : ℕ → m ℕ)
    (hP : ∀ s, clampS 19 (samplerZ P s ub) = samplerZ P s ub) (salt : m S)
    (hash : S → M → m (ZPoly (L + 1))) (msg : M) :
    signMsgX { C with word := some 32 } (fun s => samplerZ P s ub) salt hash k msg σq =
      signMsgX { C with word := some 64 } (fun s => samplerZ P s ub) salt hash k msg σq :=
  (signMsgZ_word_of_core C ht hL k hk htw hσ hΛ hfB hFB (by norm_num) (by norm_num) h32 P ub hP
    salt hash msg).trans
    (signMsgZ_word_of_core C ht hL k hk htw hσ hΛ hfB hFB (by norm_num) le_rfl h64 P ub hP salt
      hash msg).symm

end FalconPrecision.Exec
