/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Exec.SignRangeP
public import FalconPrecision.Exec.SignWordHop1024
public import FalconPrecision.Exec.RangeOfCheck1024

/-! # 32.64 = 64.64 at the "Yes" key-generation checks of ePrint 2026/1531

ePrint 2026/1531 Table 5 (p. 42) marks as "Yes" for FN-DSA the bounds on `‖a‖∞` (§8.2),
`‖F̂‖∞, ‖Ĝ‖∞ ≤ γF,G` (§8.4) and `αhybrid ≤ γhybrid` (§8.5), and only as "Suggested"
`‖f̂‖∞, ‖ĝ‖∞ ≤ γf,g` (§8.3) and `‖k̂‖∞ ≤ γroot` (§8.6). Without the suggested checks the paper's
own bounds are `‖f̂‖∞ ≤ √q·γhybrid` (§8.3 item 2) and the root bound of eq. (40) (p. 43),
`√2·γF,G·γhybrid/√q`. Instances of `Exec.SignRangeP` at these bounds, with leaves `≤ 1.8205`
(`CTree.Ok`; SamplerZ's σmax, Falcon's αGPV ≤ 1.17), any lower leaf bound `σlo ≥ 0` and `σq` as
`check`: the 32 = 64 equivalence does not need `σ′ ≥ σmin`, so keys with a leaf below SamplerZ's
σmin (e.g. in the Falcon-512 gap of `gpv512_sigmaMin_gap`) are covered.

* Falcon-512 (`γhybrid = 4`, `γF,G = 3500`; p. 19): `check … 444 3500 σlo lamY512q σ512q`
  (`444 ≥ √q·4`, root `179 ≥ √2·3500·4/√q`: `yes512_fallbacks`; below the root `0.9923` as in
  `lam512q`, which holds `(4⁴ - 1)/(4⁴ + 1) = 255/257`, Lemma 8 (16), p. 23: `hybrid4_le_lam512q`).
  `sideY512`: `SideP` for every `i ≥ 31`; `checkRange_of_yes512`, `sign32_eq_sign64_yes512`,
  `signMsgZ_32_64_yes512`.
* Falcon-1024 (ePrint 2026/2431 §3.3, p. 8: `γhybrid² = 2¹⁹/q`, `γF,G = 7365`):
  `check … 725 7365 σlo lamY1024q σ1024q` (`725 ≥ √(2¹⁹)`, root `614 ≥ √2·7365·√(2¹⁹)/q`:
  `yes1024_fallbacks`; below the root `0.9990` as in `lam1024q`, Lemma 8 (16) at `α² ≤ 2¹⁹/q`:
  `hybrid1024_le_lam1024q`). `sideY1024` gives `SideP` for every `i ≥ 35`; below `35` it is not
  proved. `checkRange_of_yes1024`, `signX_word_eq_64_yes1024` and `signMsgZ_word_eq_64_yes1024`
  cover `35 ≤ i ≤ 64`, not 32.64.
* Falcon-1024 at these bounds plus ePrint 2026/2431's `γroot = 32` (tuple B, §3.3, p. 8; a
  Suggested check in ePrint 2026/1531 Table 5, §8.6): `check … 725 7365 σlo lam1024q σ1024q` (root
  `32.0001` as in `lam1024q`, below it `0.9990`). `sideYR1024`: `SideP` for every `i ≥ 31`;
  `checkRange_of_yesR1024`, `sign32_eq_sign64_yesR1024`, `signMsgZ_32_64_yesR1024`. With 2431's
  γroot (a Suggested check in 1531 Table 5), 32.64 = 64.64 at Falcon-1024; without it, `SideP` is
  proved here only for `i ≥ 35` (`sideY1024`).

Not proved here: that any key passes these checks (not proved for any key), nor that the exact key
quantities under the "Yes" checks alone (without `γroot`) give a key passing them (stored-tree
precision, ePrint 2026/1531's leaf bound; `Exec.TheoremB` proves, at 64 fraction bits, the parts of
`check` the 32 = 64 proofs use, `SignCore`, from them with `fG - gF = q`, αGPV ≤ 1.17, the tables
and ties-to-even or ties-away rounding; not `check` itself); 32.64 = 64.64 at Falcon-1024 under the
"Yes" checks alone (without `γroot`; `SideP` is proved here only for `i ≥ 35`, `sideY1024`; this is
not a proof that the outputs differ); the multiply-first order; `W ≠ 19`. -/

@[expose] public section

open FalconPrecision.Errors.FFTRec FalconPrecision.Errors.FFSamp

namespace FalconPrecision.Exec

/-! ## The constants -/

/-- Falcon-512 node bounds at the "Yes" checks: root `179`, below `0.9923`. -/
def lamY512q (L : ℕ) : ℚ := if L = 8 then 179 else 9923 / 10000

/-- Falcon-1024 node bounds at the "Yes" checks: root `614`, below `0.9990`. -/
def lamY1024q (L : ℕ) : ℚ := if L = 9 then 614 else 9990 / 10000

theorem lamY512q_nonneg (L : ℕ) : 0 ≤ lamY512q L := by unfold lamY512q; split_ifs <;> norm_num

theorem lamY1024q_nonneg (L : ℕ) : 0 ≤ lamY1024q L := by unfold lamY1024q; split_ifs <;> norm_num

/-- The Falcon-512 constants hold ePrint 2026/1531's bounds at `γhybrid = 4`, `γF,G = 3500`:
`√q·γhybrid ≤ 444` (§8.3 item 2) and `√2·γF,G·γhybrid/√q ≤ 179` (eq. (40), p. 43). -/
theorem yes512_fallbacks :
    Real.sqrt 12289 * 4 ≤ 444 ∧ Real.sqrt 2 * 3500 * 4 / Real.sqrt 12289 ≤ 179 := by
  have h1 : Real.sqrt 12289 ≤ 111 :=
    (Real.sqrt_le_sqrt (by norm_num : (12289 : ℝ) ≤ 111 ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have h2 : Real.sqrt 2 ≤ 14143 / 10000 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (14143 / 10000) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have h3 : 11085 / 100 ≤ Real.sqrt 12289 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11085 / 100)).symm.trans_le
      (Real.sqrt_le_sqrt (by norm_num))
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The Falcon-1024 constants hold the bounds of ePrint 2026/1531 §8.3 item 2 and eq. (40) at
`γhybrid = √(2¹⁹/q)` (ePrint 2026/2431 §3.3, p. 8), `γF,G = 7365`, with
`√q·√(2¹⁹/q) = √(2¹⁹)`, `2¹⁹ = 524288`: `√(2¹⁹) ≤ 725` and `√2·7365·√(2¹⁹)/q ≤ 614`. -/
theorem yes1024_fallbacks :
    Real.sqrt 524288 ≤ 725 ∧ Real.sqrt 2 * 7365 * Real.sqrt 524288 / 12289 ≤ 614 := by
  have h1 : Real.sqrt 524288 ≤ 7241 / 10 :=
    (Real.sqrt_le_sqrt (by norm_num : (524288 : ℝ) ≤ (7241 / 10) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have h2 : Real.sqrt 2 ≤ 14143 / 10000 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (14143 / 10000) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have m := mul_le_mul h2 h1 (Real.sqrt_nonneg _) (by norm_num)
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-! ## The side conditions -/

theorem rangeUY512 {K : ℚ} (hK : 2 ^ 30 ≤ K) :
    rangeU K 19 (K / 2 ^ 32) (fun j => lamY512q j + 1 / 2 ^ 64) (18205 / 10000) 9
      ((2 * (2 * (2 ^ 9 * 12288) + 1) / 12289 + 1) * (3500 + 2) + 1) := by
  simp only [rangeU, devU, lamY512q]
  norm_num
  and_intros <;> linarith

theorem gBPY512 {K : ℝ} (hK : 2 ^ 30 ≤ K) :
    gBP (fun j => (lamY512q j : ℝ)) K 9 (tgtE 3500) ≤ K / 2 ^ 32 := by
  simp only [gBP, mB, lamY512q, tgtE]
  norm_num
  linarith

theorem rangeUY1024 {K : ℚ} (hK : 2 ^ 34 ≤ K) :
    rangeU K 19 (K / 2 ^ 32) (fun j => lamY1024q j + 1 / 2 ^ 64) (18205 / 10000) 10
      ((2 * (2 * (2 ^ 10 * 12288) + 1) / 12289 + 1) * (7365 + 2) + 1) := by
  simp only [rangeU, devU, lamY1024q]
  norm_num
  and_intros <;> linarith

theorem gBPY1024 {K : ℝ} (hK : 2 ^ 34 ≤ K) :
    gBP (fun j => (lamY1024q j : ℝ)) K 10 (tgtE 7365) ≤ K / 2 ^ 32 := by
  simp only [gBP, mB, lamY1024q, tgtE]
  norm_num
  linarith

/-- `SideP` at the Falcon-512 "Yes" thresholds for every `i ≥ 31`, `W = 19`. -/
theorem sideY512 {i : ℕ} (hi : 31 ≤ i) : SideP 8 i 19 444 3500 lamY512q := by
  have hK : (2 : ℚ) ^ 30 ≤ 2 ^ (i - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hK' : (2 : ℝ) ^ 30 ≤ 2 ^ (i - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e : max (444 : ℚ) 3500 = 3500 := by norm_num
  have e' : max ((444 : ℚ) : ℝ) ((3500 : ℚ) : ℝ) = 3500 := by norm_num
  refine ⟨lt_of_lt_of_le (by norm_num) hK, lt_of_lt_of_le (by norm_num) hK,
    lt_of_lt_of_le (by norm_num) hK, ?_, ?_, ?_⟩
  · rw [e]
    exact lt_of_lt_of_le (by norm_num) hK
  · rw [e]
    exact rangeUY512 hK
  · rw [e', imE_eq]
    exact gBPY512 hK'

/-- `SideP` at the Falcon-1024 "Yes" thresholds for every `i ≥ 35`, `W = 19`. -/
theorem sideY1024 {i : ℕ} (hi : 35 ≤ i) : SideP 9 i 19 725 7365 lamY1024q := by
  have hK : (2 : ℚ) ^ 34 ≤ 2 ^ (i - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hK' : (2 : ℝ) ^ 34 ≤ 2 ^ (i - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e : max (725 : ℚ) 7365 = 7365 := by norm_num
  have e' : max ((725 : ℚ) : ℝ) ((7365 : ℚ) : ℝ) = 7365 := by norm_num
  refine ⟨lt_of_lt_of_le (by norm_num) hK, lt_of_lt_of_le (by norm_num) hK,
    lt_of_lt_of_le (by norm_num) hK, ?_, ?_, ?_⟩
  · rw [e]
    exact lt_of_lt_of_le (by norm_num) hK
  · rw [e]
    exact rangeUY1024 hK
  · rw [e', imE_eq]
    exact gBPY1024 hK'

theorem gBPYR1024 {K : ℝ} (hK : 2 ^ 30 ≤ K) :
    gBP (fun j => (lam1024q j : ℝ)) K 10 (tgtE 7365) ≤ K / 2 ^ 32 := by
  simp only [gBP, mB, lam1024q, tgtE]
  norm_num
  linarith

/-- `SideP` at the Falcon-1024 "Yes" thresholds with root `32.0001` (`lam1024q`) for every
`i ≥ 31`, `W = 19`; the threshold chain is `rangeU1024`. -/
theorem sideYR1024 {i : ℕ} (hi : 31 ≤ i) : SideP 9 i 19 725 7365 lam1024q := by
  have hK : (2 : ℚ) ^ 30 ≤ 2 ^ (i - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hK' : (2 : ℝ) ^ 30 ≤ 2 ^ (i - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e : max (725 : ℚ) 7365 = 7365 := by norm_num
  have e' : max ((725 : ℚ) : ℝ) ((7365 : ℚ) : ℝ) = 7365 := by norm_num
  refine ⟨lt_of_lt_of_le (by norm_num) hK, lt_of_lt_of_le (by norm_num) hK,
    lt_of_lt_of_le (by norm_num) hK, ?_, ?_, ?_⟩
  · rw [e]
    exact lt_of_lt_of_le (by norm_num) hK
  · rw [e]
    exact rangeU1024 hK
  · rw [e', imE_eq]
    exact gBPYR1024 hK'

/-! ## Falcon-512 -/

/-- **`checkRange` at the Falcon-512 "Yes" checks**: for a scale-first `C` with tables
`twOk C.x.rc` and a key passing `check` at `‖f̂‖ ≤ 444`, `‖F̂‖ ≤ 3500`, node bounds `lamY512q`,
leaves `≤ 1.8205` (`CTree.Ok`; SamplerZ's σmax, Falcon's αGPV ≤ 1.17), any lower leaf bound
`σlo ≥ 0`, `σq` as `check` (any `δq`), `checkRange C i 19 k` holds for every `i ≥ 31`. -/
theorem checkRange_of_yes512 (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ)
    (k : RawKey) {σlo : ℚ} (hσ : 0 ≤ σlo)
    (hk : check C.x C.xn δq k 444 3500 σlo lamY512q = true)
    (htw : twOk C.x.rc = true) {i : ℕ} (hi : 31 ≤ i) : checkRange C i 19 k = true :=
  checkRange_of_sideP C ht (by norm_num) δq k hk htw hσ lamY512q_nonneg (by norm_num)
    (by norm_num) (sideY512 hi)

/-- **32.64 = 64.64 at the Falcon-512 "Yes" checks** (ePrint 2026/1531 Table 5, p. 42; the 32.64
format: §7.4, p. 39): for a scale-first `C` with tables `twOk C.x.rc` and a key passing `check` at
`‖f̂‖ ≤ 444` (§8.3 item 2), `‖F̂‖ ≤ 3500` (§8.4), root `179` (eq. (40)) and `0.9923` below
(`lamY512q`), leaves `≤ 1.8205` (`CTree.Ok`; SamplerZ's σmax, Falcon's αGPV ≤ 1.17), any lower
leaf bound `σlo ≥ 0` (also leaves below σmin, `gpv512_sigmaMin_gap`), `σq` as `check` (any `δq`),
the signing attempts on 96-bit and 128-bit words with sampler answers clamped to `⌊t̄⌋ ± 19` are
bit-identical. -/
theorem sign32_eq_sign64_yes512 (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ)
    (k : RawKey) {σlo : ℚ} (hσ : 0 ≤ σlo)
    (hk : check C.x C.xn δq k 444 3500 σlo lamY512q = true)
    (htw : twOk C.x.rc = true) {m : Type → Type*} [Monad m] [LawfulMonad m]
    (samp : Fx 64 → Fx 64 → m ℤ) (c : ZPoly) :
    signX { C with word := some 32 } (clampS 19 samp) (storeC C.x C.xn k) k c =
      signX { C with word := some 64 } (clampS 19 samp) (storeC C.x C.xn k) k c :=
  sign32_eq_sign64_of_checkP C ht δq (L := 8) (by norm_num) k hk htw hσ
    lamY512q_nonneg (by norm_num) (by norm_num) (sideY512 (by norm_num)) (sideY512 (by norm_num))
    samp c

/-- **32.64 = 64.64 for the signer with SamplerZ at the Falcon-512 "Yes" checks** (ePrint
2026/1531 Table 5, p. 42; §7.4, p. 39): `sign32_eq_sign64_yes512` for the signer `signMsgX` with
the executable SamplerZ (`falcon512S`; leaves `≤ 1.8205`, any lower leaf bound `σlo ≥ 0`, `σq` as
`check`); bit-identical outputs on every message, salt source, hash and random-bit source. -/
theorem signMsgZ_32_64_yes512 (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ)
    (k : RawKey) {σlo : ℚ} (hσ : 0 ≤ σlo)
    (hk : check C.x C.xn δq k 444 3500 σlo lamY512q = true)
    (htw : twOk C.x.rc = true) {m : Type → Type*} [Monad m] [LawfulMonad m] {S M : Type}
    (ub : ℕ → m ℕ) (salt : m S) (hash : S → M → m ZPoly) (msg : M) :
    signMsgX { C with word := some 32 } (fun s => samplerZ falcon512S s ub) salt hash k msg =
      signMsgX { C with word := some 64 } (fun s => samplerZ falcon512S s ub) salt hash k msg :=
  signMsgZ_32_64_of_checkP C ht δq (L := 8) (by norm_num) k hk htw hσ
    lamY512q_nonneg (by norm_num) (by norm_num) (sideY512 (by norm_num)) (sideY512 (by norm_num))
    falcon512S ub (fun s => clampS_samplerZ s ub) salt hash msg

/-! ## Falcon-1024 -/

/-- **`checkRange` at the Falcon-1024 "Yes" checks**: for a scale-first `C` with tables
`twOkN C.x.rc 10` and a key passing `check` at `‖f̂‖ ≤ 725`, `‖F̂‖ ≤ 7365`, node bounds `lamY1024q`,
leaves `≤ 1.8205` (`CTree.Ok`; SamplerZ's σmax), any lower leaf bound `σlo ≥ 0`, `σq` as
`check1024` (any `δq`), `checkRange C i 19 k σ1024q` holds for every `i ≥ 35`. -/
theorem checkRange_of_yes1024 (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ)
    (k : RawKey 10) {σlo : ℚ} (hσ : 0 ≤ σlo)
    (hk : check C.x C.xn δq k 725 7365 σlo lamY1024q σ1024q = true)
    (htw : twOkN C.x.rc 10 = true) {i : ℕ} (hi : 35 ≤ i) : checkRange C i 19 k σ1024q = true :=
  checkRange_of_sideP C ht (by norm_num) δq k hk htw hσ lamY1024q_nonneg
    (by norm_num) (by norm_num) (sideY1024 hi)

/-- **`(i + 64)`-bit = 64.64 at the Falcon-1024 "Yes" checks for `35 ≤ i ≤ 64`** (ePrint 2026/1531
Table 5, p. 42, at ePrint 2026/2431 §3.3's `γhybrid`, `γF,G`): for a scale-first `C` with tables
`twOkN C.x.rc 10` and a key passing `check` at `‖f̂‖ ≤ 725`, `‖F̂‖ ≤ 7365`, root `614` and `0.9990`
below (`lamY1024q`), leaves `≤ 1.8205` (`CTree.Ok`; SamplerZ's σmax), any lower leaf bound
`σlo ≥ 0`, `σq` as `check1024` (any `δq`), the signing attempts on `(i + 64)`-bit and 128-bit
words with sampler answers clamped to `⌊t̄⌋ ± 19` are bit-identical. `i = 32` is not covered. -/
theorem signX_word_eq_64_yes1024 (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ)
    (k : RawKey 10) {σlo : ℚ} (hσ : 0 ≤ σlo)
    (hk : check C.x C.xn δq k 725 7365 σlo lamY1024q σ1024q = true)
    (htw : twOkN C.x.rc 10 = true) {i : ℕ} (hi : 35 ≤ i) (hi64 : i ≤ 64) {m : Type → Type*}
    [Monad m] [LawfulMonad m] (samp : Fx 64 → Fx 64 → m ℤ) (c : ZPoly 10) :
    signX { C with word := some i } (clampS 19 samp) (storeC C.x C.xn k σ1024q) k c =
      signX { C with word := some 64 } (clampS 19 samp) (storeC C.x C.xn k σ1024q) k c :=
  (signX_word_of_checkP C ht δq (L := 9) (by norm_num) k hk htw hσ lamY1024q_nonneg
    (by norm_num) (by norm_num) (by omega) hi64 (sideY1024 hi) samp c).trans
    (signX_word_of_checkP C ht δq (L := 9) (by norm_num) k hk htw hσ lamY1024q_nonneg
      (by norm_num) (by norm_num) (by norm_num) le_rfl (sideY1024 (by norm_num)) samp c).symm

/-- **`(i + 64)`-bit = 64.64 for the signer with SamplerZ at the Falcon-1024 "Yes" checks for
`35 ≤ i ≤ 64`**: `signX_word_eq_64_yes1024` for the signer `signMsgX … σ1024q` with the
executable SamplerZ (`falcon1024S`; leaves `≤ 1.8205`, any lower leaf bound `σlo ≥ 0`, `σq` as
`check1024`); bit-identical outputs on every message, salt source, hash and random-bit source.
`i = 32` is not covered. -/
theorem signMsgZ_word_eq_64_yes1024 (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ)
    (k : RawKey 10) {σlo : ℚ} (hσ : 0 ≤ σlo)
    (hk : check C.x C.xn δq k 725 7365 σlo lamY1024q σ1024q = true)
    (htw : twOkN C.x.rc 10 = true) {i : ℕ} (hi : 35 ≤ i) (hi64 : i ≤ 64) {m : Type → Type*}
    [Monad m] [LawfulMonad m] {S M : Type} (ub : ℕ → m ℕ) (salt : m S)
    (hash : S → M → m (ZPoly 10)) (msg : M) :
    signMsgX { C with word := some i } (fun s => samplerZ falcon1024S s ub) salt hash k msg
        σ1024q =
      signMsgX { C with word := some 64 } (fun s => samplerZ falcon1024S s ub) salt hash k msg
        σ1024q :=
  (signMsgZ_word_of_checkP C ht δq (L := 9) (by norm_num) k hk htw hσ
    lamY1024q_nonneg (by norm_num) (by norm_num) (by omega) hi64 (sideY1024 hi) falcon1024S ub
    (fun s => clampS_samplerZ1024 s ub) salt hash msg).trans
    (signMsgZ_word_of_checkP C ht δq (L := 9) (by norm_num) k hk htw hσ
      lamY1024q_nonneg (by norm_num) (by norm_num) (by norm_num) le_rfl (sideY1024 (by norm_num))
      falcon1024S ub (fun s => clampS_samplerZ1024 s ub) salt hash msg).symm

/-! ## Falcon-1024 with `γroot = 32` -/

/-- **`checkRange` at the Falcon-1024 "Yes" checks with ePrint 2026/2431's `γroot = 32`**: for a
scale-first `C` with tables `twOkN C.x.rc 10` and a key passing `check` at `‖f̂‖ ≤ 725`,
`‖F̂‖ ≤ 7365`, node bounds `lam1024q` (root `32.0001`, below `0.9990`), leaves `≤ 1.8205`
(`CTree.Ok`; SamplerZ's σmax), any lower leaf bound `σlo ≥ 0`, `σq` as `check1024` (any `δq`),
`checkRange C i 19 k σ1024q` holds for every `i ≥ 31`. -/
theorem checkRange_of_yesR1024 (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ)
    (k : RawKey 10) {σlo : ℚ} (hσ : 0 ≤ σlo)
    (hk : check C.x C.xn δq k 725 7365 σlo lam1024q σ1024q = true)
    (htw : twOkN C.x.rc 10 = true) {i : ℕ} (hi : 31 ≤ i) : checkRange C i 19 k σ1024q = true :=
  checkRange_of_sideP C ht (by norm_num) δq k hk htw hσ (fun j => (lam1024q_bounds j).1)
    (by norm_num) (by norm_num) (sideYR1024 hi)

/-- **32.64 = 64.64 at the Falcon-1024 "Yes" checks with `γroot = 32`** (ePrint 2026/1531 Table 5,
p. 42, at ePrint 2026/2431 §3.3's tuple B `γhybrid`, `γF,G`, `γroot`, p. 8; the 32.64 format: 1531
§7.4, p. 39): for a scale-first `C` with tables `twOkN C.x.rc 10` and a key passing `check` at
`‖f̂‖ ≤ 725`, `‖F̂‖ ≤ 7365`, root `32.0001` and `0.9990` below (`lam1024q`), leaves `≤ 1.8205`
(`CTree.Ok`; SamplerZ's σmax), any lower leaf bound `σlo ≥ 0`, `σq` as `check1024` (any `δq`), the
signing attempts on 96-bit and 128-bit words with sampler answers clamped to `⌊t̄⌋ ± 19` are
bit-identical. With 2431's γroot (a Suggested check in 1531 Table 5), 32.64 = 64.64 at Falcon-1024;
without it, `SideP` is proved here only for `i ≥ 35` (`sideY1024`, `signX_word_eq_64_yes1024`). -/
theorem sign32_eq_sign64_yesR1024 (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ)
    (k : RawKey 10) {σlo : ℚ} (hσ : 0 ≤ σlo)
    (hk : check C.x C.xn δq k 725 7365 σlo lam1024q σ1024q = true)
    (htw : twOkN C.x.rc 10 = true) {m : Type → Type*} [Monad m] [LawfulMonad m]
    (samp : Fx 64 → Fx 64 → m ℤ) (c : ZPoly 10) :
    signX { C with word := some 32 } (clampS 19 samp) (storeC C.x C.xn k σ1024q) k c =
      signX { C with word := some 64 } (clampS 19 samp) (storeC C.x C.xn k σ1024q) k c :=
  sign32_eq_sign64_of_checkP C ht δq (L := 9) (by norm_num) k hk htw hσ
    (fun j => (lam1024q_bounds j).1) (by norm_num) (by norm_num) (sideYR1024 (by norm_num))
    (sideYR1024 (by norm_num)) samp c

/-- **32.64 = 64.64 for the signer with SamplerZ at the Falcon-1024 "Yes" checks with
`γroot = 32`** (ePrint 2026/1531 Table 5, p. 42; ePrint 2026/2431 §3.3, p. 8; 1531 §7.4, p. 39):
`sign32_eq_sign64_yesR1024` for the signer `signMsgX … σ1024q` with the executable SamplerZ
(`falcon1024S`); bit-identical outputs on every message, salt source, hash and random-bit
source. With 2431's γroot (a Suggested check in 1531 Table 5), 32.64 = 64.64 at Falcon-1024; without
it, `SideP` is proved here only for `i ≥ 35` (`sideY1024`, `signMsgZ_word_eq_64_yes1024`). -/
theorem signMsgZ_32_64_yesR1024 (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ)
    (k : RawKey 10) {σlo : ℚ} (hσ : 0 ≤ σlo)
    (hk : check C.x C.xn δq k 725 7365 σlo lam1024q σ1024q = true)
    (htw : twOkN C.x.rc 10 = true) {m : Type → Type*} [Monad m] [LawfulMonad m] {S M : Type}
    (ub : ℕ → m ℕ) (salt : m S) (hash : S → M → m (ZPoly 10)) (msg : M) :
    signMsgX { C with word := some 32 } (fun s => samplerZ falcon1024S s ub) salt hash k msg
        σ1024q =
      signMsgX { C with word := some 64 } (fun s => samplerZ falcon1024S s ub) salt hash k msg
        σ1024q :=
  signMsgZ_32_64_of_checkP C ht δq (L := 9) (by norm_num) k hk htw hσ
    (fun j => (lam1024q_bounds j).1) (by norm_num) (by norm_num) (sideYR1024 (by norm_num))
    (sideYR1024 (by norm_num)) falcon1024S ub (fun s => clampS_samplerZ1024 s ub) salt hash msg

end FalconPrecision.Exec
