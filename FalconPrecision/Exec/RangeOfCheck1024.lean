/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Exec.RangeOfCheck
public import FalconPrecision.Exec.SignEquiv1024

/-! # `checkRange` from `check1024` for scale-first signing at Falcon-1024

`Exec.RangeOfCheck` at `n = 1024`: `checkRange_of_checkP` at the thresholds of `check1024`
(`‖f̂‖ ≤ 256`, `‖F̂‖ ≤ 7365`, `lam1024q`, leaves at `σ1024q`; ePrint 2026/2431 §3.3).

* `rangeU1024`: the threshold chain at `W = 19` for every `K ≥ 2³⁰`.
* `checkRange_of_check1024`: for a scale-first `C` with tables `twOkN C.x.rc 10` and a key passing
  `check1024`, `checkRange C i 19 k σ1024q` for every `i ≥ 31`.
* `sign32_eq_sign64_1024_of_check`, `signMsgZ_32_64_1024_of_check`: `sign32_eq_sign64_1024` at
  `W = 19` and `signMsgZ_32_64_1024` with `check1024`, `twOkN C.x.rc 10` and
  `C.target = .scaleFirst` as their only key premises (in place of `check1024` and `checkRange` at
  `i = 32` and `64`).

Not proved here: that any key passes `check1024` (not proved for any key); that the tables pass
`twOkN rc 10` for a given rounding (a premise; false for `floor` by `#eval`, kernel-checked for
`halfEven` in test/ScopeKernel.lean); the multiply-first order (its target bound fails at
`i = 32`); `checkRange` for `i < 31` or `W ≠ 19`. -/

@[expose] public section

namespace FalconPrecision.Exec

/-- The threshold chain at Falcon-1024 (`check1024`: input bound from `‖F̂‖ ≤ 7365`, `lam1024q`,
leaves `≤ 1.8205`), `W = 19`, `E = K/2³²`, for every `K ≥ 2³⁰`. -/
theorem rangeU1024 {K : ℚ} (hK : 2 ^ 30 ≤ K) :
    rangeU K 19 (K / 2 ^ 32) (fun j => lam1024q j + 1 / 2 ^ 64) (18205 / 10000) 10
      ((2 * (2 * (2 ^ 10 * 12288) + 1) / 12289 + 1) * (7365 + 2) + 1) := by
  simp only [rangeU, devU, lam1024q]
  norm_num
  and_intros <;> linarith

/-- **`checkRange` from `check1024`**: for a scale-first `C` with tables `twOkN C.x.rc 10` and a
key passing `check1024` (at any `δq`), `checkRange C i 19 k σ1024q` holds for every `i ≥ 31`. -/
theorem checkRange_of_check1024 (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ)
    (k : RawKey 10) (hk : check1024 C.x C.xn δq k = true) (htw : twOkN C.x.rc 10 = true)
    {i : ℕ} (hi : 31 ≤ i) : checkRange C i 19 k σ1024q = true := by
  have hK : (2 : ℚ) ^ 30 ≤ 2 ^ (i - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact checkRange_of_checkP C ht (by norm_num) δq k
    (show check C.x C.xn δq k 256 7365 (1298280334 / 10 ^ 9) lam1024q σ1024q = true from hk) htw
    (by norm_num) (fun j => (lam1024q_bounds j).1) (by norm_num) (by norm_num)
    (lt_of_lt_of_le (by norm_num) hK) (lt_of_lt_of_le (by norm_num) hK)
    (lt_of_lt_of_le (by norm_num) hK) (by norm_num) (by norm_num)
    (lt_of_lt_of_le (by norm_num) hK) (rangeU1024 hK)

/-- **32.64 = 64.64 at Falcon-1024 on a key passing `check1024`** (the 32.64 format: ePrint
2026/1531 §7.4, p. 39): `sign32_eq_sign64_1024` at `W = 19` for a scale-first `C` with tables
`twOkN C.x.rc 10`, `checkRange` discharged by `checkRange_of_check1024`. -/
theorem sign32_eq_sign64_1024_of_check (C : Choices) (ht : C.target = .scaleFirst)
    (δq : ℕ → ℚ) (k : RawKey 10) (hc : check1024 C.x C.xn δq k = true)
    (htw : twOkN C.x.rc 10 = true) {m : Type → Type*} [Monad m] [LawfulMonad m]
    (samp : Fx 64 → Fx 64 → m ℤ) (c : ZPoly 10) :
    signX { C with word := some 32 } (clampS 19 samp) (storeC C.x C.xn k σ1024q) k c =
      signX { C with word := some 64 } (clampS 19 samp) (storeC C.x C.xn k σ1024q) k c :=
  sign32_eq_sign64_1024 C δq 19 k hc (checkRange_of_check1024 C ht δq k hc htw (by norm_num))
    (checkRange_of_check1024 C ht δq k hc htw (by norm_num)) samp c

/-- **32.64 = 64.64 for the signer with the executable SamplerZ at Falcon-1024 on a key passing
`check1024`** (the 32.64 format: ePrint 2026/1531 §7.4, p. 39): `signMsgZ_32_64_1024` for a
scale-first `C` with tables `twOkN C.x.rc 10`, `checkRange` discharged by
`checkRange_of_check1024`; bit-identical outputs on every message, salt source, hash and
random-bit source. -/
theorem signMsgZ_32_64_1024_of_check (C : Choices) (ht : C.target = .scaleFirst) (δq : ℕ → ℚ)
    (k : RawKey 10) (hc : check1024 C.x C.xn δq k = true) (htw : twOkN C.x.rc 10 = true)
    {m : Type → Type*} [Monad m] [LawfulMonad m] {S M : Type} (ub : ℕ → m ℕ) (salt : m S)
    (hash : S → M → m (ZPoly 10)) (msg : M) :
    signMsgX { C with word := some 32 } (fun s => samplerZ falcon1024S s ub) salt hash k msg
        σ1024q =
      signMsgX { C with word := some 64 } (fun s => samplerZ falcon1024S s ub) salt hash k msg
        σ1024q :=
  signMsgZ_32_64_1024 C δq k hc (checkRange_of_check1024 C ht δq k hc htw (by norm_num))
    (checkRange_of_check1024 C ht δq k hc htw (by norm_num)) ub salt hash msg

end FalconPrecision.Exec
