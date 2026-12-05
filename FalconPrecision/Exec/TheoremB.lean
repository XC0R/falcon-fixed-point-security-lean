/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Exec.SignCore
public import FalconPrecision.Exec.RangeOfCheckYes
public import FalconPrecision.Exec.RootBound
public import FalconPrecision.Exec.StoreReal
public import FalconPrecision.Exec.ExpandErrTree

/-! # Theorem B: keys meeting the key-generation recommendations sign identically in 32.64 and 64.64

NIST's FIPS 206 plan (pqc-forum, 2026-09-28): "assuming we take the recommendations regarding key
generation" of ePrint 2026/1531 (Table 5, p. 42), "a 32.64 fixed-point format should yield
equivalent KATs". Here: a raw key whose exact quantities meet the "Yes" checks `‖F̂‖, ‖Ĝ‖ ≤ γF,G`
(§8.4) and `αhybrid ≤ γhybrid` (§8.5), Falcon's `αGPV ≤ 1.17` (spec v1.2 (3.28)) and `fG - gF = q`
(`ntruB`) is signed bit-identically by the 32.64 and the 64.64 signer, for a scale-first signer
whose key expansion runs at 64 fraction bits (`C.xn = 0`, NIST's format) with ties-to-even or
ties-away rounding (`C.x.rm`), every root mode and both division modes, and tables passing `twOkN`
and `twConjN`.

* Divisors: `ldlDivB_near`, `expandDivB_near`: under the budgets of `expandC_near` every divisor of
  the expansion is nonzero (the computed diagonals are within relative error `< 1` of exact
  diagonals `≥ q/α² > 0`); `expandDivB512`, `expandDivB1024` at the constants of
  `storeC_near512`, `storeC_near1024`. So `storeC_realB` needs no divisor premise here.
* `signCore_B512`, `signCore_BR1024`, `signCore_B1024`: the four parts of `check` used by the
  32 = 64 proofs (`SignCore`) from the exact key quantities, with `‖f̂‖ ≤ √q·γhybrid` (§8.3 item 2,
  `RawKey.norm_fft_le_of_hybridLe`), the root factor from eq. (40) (`RawKey.root_le512`,
  `RawKey.root_le1024`) or from γroot, the stored tree from `storeC_ok512`, `storeC_ok1024`
  (`σlo = 0`), `realB` from `storeC_realB`.
* Falcon-512 (`γhybrid = 4`, `γF,G = 3500`): `sign32_eq_sign64_B512`, `signMsgZ_32_64_B512`.
* Falcon-1024 (ePrint 2026/2431 §3.3, p. 8: `γhybrid² = 2¹⁹/q`, `γF,G = 7365`) with the check
  `‖g10/g00‖ ≤ γroot` (Suggested in 2026/1531 Table 5, §8.6) at 2026/2431's `γroot = 32`:
  `sign32_eq_sign64_BR1024`, `signMsgZ_32_64_BR1024`; without it (root `613.71` from eq. (40)):
  `signX_word_eq_64_B1024`, `signMsgZ_word_eq_64_B1024` for `35 ≤ i ≤ 64` only (`sideY1024`).

This is the kernel-checked counterpart, for this executable key expansion and signer, of ePrint
2026/1531's partly empirical precision analysis (abstract item 2; §7.5, Figs. 7-8, pp. 40-41).

Not proved here: that any key satisfies the premises (keygen's rejection sampling and its own
fixed-point computation of the checks are not modelled); that `GpvLe` (ePrint 2026/1531 eq. (6)
over the slots) is the spec's check (3.28) (equal by Parseval, not formalised: `Exec.HybridTree`);
that the stored leaves are `≥ σmin` (`σlo = 0`; the 32 = 64 proofs do not need it; see
`RawKey.trueTree_gpv512_gap`); the LTYZ25 tweak of Table 5 (§8.1, a sampler change; the `signMsgZ`
forms use round-3 SamplerZ; §8.2's `‖a‖∞` bounds are not needed); that the tables pass `twOkN`,
`twConjN` for a given rounding (premises; kernel-checked for ties to even in
`test/ScopeKernel.lean`, `test/ExecStoreReal.lean`); that the key passes `check` (its ball tests
`normLeB`, `radOkB` are not addressed); rounding `floor` or ties up; key expansion at `64 + n`
bits, `n > 0`, or on words (`storeC` is unbounded `Int` in both signers); that a word
implementation of each operation computes `Fx.wrap` of the unbounded result; Compress and its
restart; the multiply-first order; `W ≠ 19` or a sampler other than SamplerZ in the `signMsgZ`
forms; Falcon-1024 thresholds from ePrint 2026/1531 (it gives none; these are 2026/2431 §3.3's);
32.64 = 64.64 at Falcon-1024 without γroot (`SideP` is proved only for `i ≥ 35`; this is not a
proof that the outputs differ). -/

@[expose] public section

open FalconPrecision.Errors.FFTRec FalconPrecision.Errors.FFTDef FalconPrecision.Errors.HopB
  FalconPrecision.Errors.LDL ComplexConjugate

namespace FalconPrecision.Exec

/-! ## The divisors -/

/-- A fixed-point value within relative error `ρ < 1` of `e > 0` has a nonzero mantissa. -/
theorem Fx.m_ne_zero_of_rel {f : ℕ} {x : Fx f} {e ρ : ℝ} (he : 0 < e) (hρ : ρ < 1)
    (h : |x.toReal - e| ≤ ρ * e) : x.m ≠ 0 := by
  have h1 := (abs_le.1 h).1
  have h2 := mul_lt_mul_of_pos_right hρ he
  exact (Fx.m_pos (by linarith [h1, h2])).ne'

section Div

variable (P : XChoices) (σq : ℚ) {N : ℕ} (htw : twOkN P.rc N = true)
  {lo hi ρm c εI ρL E₁ sl sh : ℝ} (B : XBudget σq lo hi ρm c εI ρL E₁ sl sh)
include htw B

/-- **The inner divisors** (along `ldlC_near`): for `D` real with relative error `ρ` against `De`
real in `[lo, hi]` and `ρ + (L + 1)·c ≤ ρm`, every divisor of the child computation `ldlC` of the
split of `D` is nonzero (`ldlDivB`). -/
theorem ldlDivB_near : ∀ (L : ℕ), L < N → ∀ (D : Out (L + 1) → Cx 64) (De : Out (L + 1) → ℂ)
    (ρ : ℝ), 0 ≤ ρ → ρ + ((L : ℝ) + 1) * c ≤ ρm → RealIn lo hi De → (∀ x, (D x).im.m = 0) →
    (∀ x, |(D x).re.toReal - (De x).re| ≤ ρ * (De x).re) →
    ldlDivB P 64 L (splitC P 64 L D).1 (fun o => ((splitC P 64 L D).2 o).conjg)
      (splitC P 64 L D).1 = true
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | L + 1, hL, D, De, ρ, hρ0, hρ, hDe, hD, hr => by
    have hc0 := B.c_pos.2
    push_cast at hρ
    obtain ⟨ha, hd, -⟩ := xstep_rel P σq htw B hL D De hρ0
      (by linarith [hρ, mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hc0.le]) hDe hD hr
    have m := splitE_ldl_mem B.lo_pos hDe
    have hρ' : ρ + c + ((L : ℝ) + 1) * c ≤ ρm := by linarith [hρ]
    have hρ1 : ρ + c < 1 := by
      linarith [hρ, B.ρm_le, mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hc0.le]
    simp only [ldlDivB, divStepB, Bool.and_eq_true, allOut_iff, decide_eq_true_eq]
    exact ⟨⟨fun o => Fx.m_ne_zero_of_rel (B.lo_pos.trans_le (m.1 o).2.1) hρ1 (ha o).2,
      ldlDivB_near L (by omega) _ _ (ρ + c) (by positivity) hρ' m.1 (fun o => (ha o).1)
        fun o => (ha o).2⟩,
      ldlDivB_near L (by omega) _ _ (ρ + c) (by positivity) hρ' m.2.1 (fun o => (hd o).1)
        fun o => (hd o).2⟩

end Div

/-- **Every divisor of the expansion is nonzero** (`expandDivB P 64 k`, the premise of
`storeC_realB` in direct division), under the premises and budgets of `expandC_near`. -/
theorem expandDivB_near (P : XChoices) (σq : ℚ) {L : ℕ} (k : RawKey (L + 1))
    {α Bf BF Λ0 Ef EF κ ρ00 ρ0 E10 E11 εR ρm c εI ρL E₁ sl sh : ℝ}
    (htw : twOkN P.rc (L + 1) = true) (hn : ntruB k = true) (hα : 0 < α) (hk : k.HybridLe α)
    (hf : ∀ o, ‖fftZ k.f o‖ ≤ Bf) (hg : ∀ o, ‖fftZ k.g o‖ ≤ Bf) (hF : ∀ o, ‖fftZ k.F o‖ ≤ BF)
    (hG : ∀ o, ‖fftZ k.G o‖ ≤ BF) (hroot : ∀ o, ‖k.g10 o / k.g00 o‖ ≤ Λ0)
    (R : XRootBudget P.root (L + 1) (12289 / α ^ 2) (12289 * α ^ 2) Bf BF Λ0 Ef EF κ ρ00 ρ0 E10
      E11 εR)
    (B : XBudget σq (12289 / α ^ 2) (12289 * α ^ 2) ρm c εI ρL E₁ sl sh)
    (hρ : ρ0 + ((L : ℝ) + 1) * c ≤ ρm) : expandDivB P 64 k = true := by
  have hlo : (0 : ℝ) < 12289 / α ^ 2 := by positivity
  have h00 := (k.hybridLe_iff hn hα).1 hk
  have h11 := k.d11_realIn hn hα hk
  obtain ⟨hG00, -, hpl, hnt⟩ := expandC_rootRel P k htw hn hα hk hf hg hF hG hroot R
  have hρ0 : 0 ≤ ρ0 := by
    have h := (abs_nonneg _).trans (hG00 (Out.ofIdx _ 0)).2
    rw [← zero_mul ((k.g00 (Out.ofIdx _ 0)).re)] at h
    exact (le_of_mul_le_mul_right h (hlo.trans_le (h00 (Out.ofIdx _ 0)).2.1)).trans R.ρ00_ρ0
  have key : ∀ D : Out (L + 1) → Cx 64, (∀ x, (D x).im.m = 0) →
      (∀ x, |(D x).re.toReal - (k.g11 x - k.g10 x * conj (k.g10 x) / k.g00 x).re| ≤
        ρ0 * (k.g11 x - k.g10 x * conj (k.g10 x) / k.g00 x).re) →
      divStepB P 64 L (gramC P 64 k).1 D (ldlDivB P 64 L) = true := by
    intro D hDi hDr
    simp only [divStepB, Bool.and_eq_true, allOut_iff, decide_eq_true_eq]
    exact ⟨⟨fun o => Fx.m_ne_zero_of_rel (hlo.trans_le (h00 o).2.1)
      (by linarith [R.ρ00_le]) (hG00 o).2,
      ldlDivB_near P σq htw B L (by omega) _ _ ρ0 hρ0 hρ h00 (fun x => (hG00 x).1)
        fun x => (hG00 x).2.trans
          (mul_le_mul_of_nonneg_right R.ρ00_ρ0 (hlo.le.trans (h00 x).2.1))⟩,
      ldlDivB_near P σq htw B L (by omega) _ _ ρ0 hρ0 hρ h11 hDi hDr⟩
  rcases hP : P.root with _ | _
  · have e : expandDivB P 64 k = divStepB P 64 L (gramC P 64 k).1
        (d11C P 64 (L + 1) (gramC P 64 k).1 (gramC P 64 k).2.1 (gramC P 64 k).2.2)
        (ldlDivB P 64 L) := by simp only [expandDivB, hP]
    rw [e]
    exact key _ (fun x => (hpl hP x).1) fun x => (hpl hP x).2
  · have e : expandDivB P 64 k = divStepB P 64 L (gramC P 64 k).1
        (memo (L + 1) fun o => (Cx.ofInt (12289 ^ 2)).divR P.rm P.dm ((gramC P 64 k).1 o).re)
        (ldlDivB P 64 L) := by simp only [expandDivB, hP]
    rw [e]
    exact key _ (fun x => (hnt hP x).1) fun x => (hnt hP x).2

/-- **Falcon-512 divisors**: `expandDivB_near` at the constants of `storeC_near512` (every
rounding rule and mode, `twOkN P.rc 9`, `ntruB`, `HybridLe 4`, `‖F̂‖, ‖Ĝ‖ ≤ 3500`,
`‖g10/g00‖ ≤ 179`). -/
theorem expandDivB512 (P : XChoices) (k : RawKey 9) (htw : twOkN P.rc 9 = true)
    (hn : ntruB k = true) (hk : k.HybridLe 4) (hF : ∀ o, ‖fftZ k.F o‖ ≤ 3500)
    (hG : ∀ o, ‖fftZ k.G o‖ ≤ 3500) (hroot : ∀ o, ‖k.g10 o / k.g00 o‖ ≤ 179) :
    expandDivB P 64 k = true := by
  have hfg := k.norm_fft_le_of_hybridLe (B := 444) hk (by norm_num) (by norm_num)
  exact expandDivB_near P σ512q k (α := 4) (Ef := 1 / 10 ^ 11) (EF := 1 / 10 ^ 10)
    (κ := 1 / 16) (ρ00 := 2 / 10 ^ 12) (ρ0 := 4 / 10 ^ 7) (E10 := 2 / 10 ^ 7)
    (E11 := 2 / 10 ^ 6) (ρm := 5 / 10 ^ 7) (c := 2 / 10 ^ 11) (E₁ := 3 / 10 ^ 14) (sl := 27)
    (sh := 444) (εR := 2 / 10 ^ 9) (εI := 2 / 10 ^ 6) (ρL := 2 / 10 ^ 6) htw hn
    (by norm_num) hk (fun o => (hfg o).1) (fun o => (hfg o).2) hF hG hroot
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => by norm_num,
      fun _ => by norm_num⟩
    ⟨by norm_num, by norm_num, by norm_num, by norm_num [σ512q], by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num [σ512q]⟩ (by norm_num)

/-- **Falcon-1024 divisors**: `expandDivB_near` at the constants of `storeC_near1024` (every
rounding rule and mode, `twOkN P.rc 10`, `ntruB`, `HybridLe α` with `α² ≤ 2¹⁹/q`,
`‖F̂‖, ‖Ĝ‖ ≤ 7365`, `‖g10/g00‖ ≤ 614`). -/
theorem expandDivB1024 (P : XChoices) (k : RawKey 10) (htw : twOkN P.rc 10 = true)
    (hn : ntruB k = true) {α : ℝ} (h2 : α ^ 2 ≤ 2 ^ 19 / 12289) (hk : k.HybridLe α)
    (hF : ∀ o, ‖fftZ k.F o‖ ≤ 7365) (hG : ∀ o, ‖fftZ k.G o‖ ≤ 7365)
    (hroot : ∀ o, ‖k.g10 o / k.g00 o‖ ≤ 614) : expandDivB P 64 k = true := by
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
  exact expandDivB_near P σ1024q k htw hn (Real.sqrt_pos.2 (by positivity)) hk'
    (fun o => (hfg o).1) (fun o => (hfg o).2) hF hG hroot R B (by norm_num)

/-! ## `SignCore` from the exact key quantities -/

/-- **Falcon-512: the parts of `check` that 32 = 64 uses, from the recommendations**: for `P.rm`
ties to even or away, tables `twOkN P.rc 9` and `twConjN P.rc 64 8`, and a raw key with
`fG - gF = q`, αhybrid ≤ 4 (ePrint 2026/1531 §8.5), αGPV ≤ 1.17 (spec v1.2 (3.28)) and
`‖F̂‖, ‖Ĝ‖ ≤ 3500` (§8.4), every root and division mode: `SignCore P 0 k 444 3500 0 lamY512q σ512q`
(`‖f̂‖ ≤ 444` from §8.3 item 2; root `≤ 178.61` from eq. (40)). -/
theorem signCore_B512 (P : XChoices) (hr : P.rm = .halfEven ∨ P.rm = .halfAway)
    (htw : twOkN P.rc 9 = true) (htc : twConjN P.rc 64 8 = true) (k : RawKey 9)
    (hn : ntruB k = true) (hk : k.HybridLe 4) (hgpv : k.GpvLe (117 / 100))
    (hF : ∀ o, ‖fftZ k.F o‖ ≤ 3500) (hG : ∀ o, ‖fftZ k.G o‖ ≤ 3500) :
    SignCore P 0 k 444 3500 0 lamY512q σ512q := by
  have hroot := k.root_le512 hn hk hF hG
  have hfg := k.norm_fft_le_of_hybridLe (B := 444) hk (by norm_num) (by norm_num)
  refine ⟨fun o => by exact_mod_cast (hfg o).1, fun o => by exact_mod_cast hF o,
    storeC_ok512 P k htw hn hk hgpv hF hG hroot (by norm_num) (by norm_num) (fun j hj => ?_)
      (by norm_num [lamY512q]),
    storeC_realB P 0 k σ512q hr htc fun _ =>
      expandDivB512 P k htw hn hk hF hG fun o => (hroot o).trans (by norm_num)⟩
  simp only [lamY512q, Nat.ne_of_lt hj, ↓reduceIte]
  norm_num

/-- **Falcon-1024 with γroot: the parts of `check` that 32 = 64 uses**: for `P.rm` ties to even or
away, tables `twOkN P.rc 10` and `twConjN P.rc 64 9`, and a raw key with `fG - gF = q`, αhybrid ≤ α
with `α² ≤ 2¹⁹/q` (ePrint 2026/2431 §3.3), αGPV ≤ 1.17, `‖F̂‖, ‖Ĝ‖ ≤ 7365` and the check
`‖g10/g00‖ ≤ γroot` (Suggested in 2026/1531 Table 5, §8.6) at 2026/2431's `γroot = 32`, every root
and division mode: `SignCore P 0 k 725 7365 0 lam1024q σ1024q`. -/
theorem signCore_BR1024 (P : XChoices) (hr : P.rm = .halfEven ∨ P.rm = .halfAway)
    (htw : twOkN P.rc 10 = true) (htc : twConjN P.rc 64 9 = true) (k : RawKey 10)
    (hn : ntruB k = true) {α : ℝ} (h2 : α ^ 2 ≤ 2 ^ 19 / 12289) (hk : k.HybridLe α)
    (hgpv : k.GpvLe (117 / 100)) (hF : ∀ o, ‖fftZ k.F o‖ ≤ 7365)
    (hG : ∀ o, ‖fftZ k.G o‖ ≤ 7365) (hroot : ∀ o, ‖k.g10 o / k.g00 o‖ ≤ 32) :
    SignCore P 0 k 725 7365 0 lam1024q σ1024q := by
  have hfg := k.norm_fft_le_of_hybridLe (B := 725) hk (by norm_num) (by
    rw [le_div_iff₀ (by norm_num)] at h2
    linarith [h2])
  refine ⟨fun o => by exact_mod_cast (hfg o).1, fun o => by exact_mod_cast hF o,
    storeC_ok1024 P k htw hn h2 hk hgpv hF hG hroot (by norm_num) (by norm_num) (fun j hj => ?_)
      (by norm_num [lam1024q]),
    storeC_realB P 0 k σ1024q hr htc fun _ =>
      expandDivB1024 P k htw hn h2 hk hF hG fun o => (hroot o).trans (by norm_num)⟩
  simp only [lam1024q, Nat.ne_of_lt hj, ↓reduceIte]
  norm_num

/-- **Falcon-1024 without γroot: the parts of `check` that 32 = 64 uses**: `signCore_BR1024`
without the γroot premise, the root factor from eq. (40) (`RawKey.root_le1024`, `≤ 613.71`):
`SignCore P 0 k 725 7365 0 lamY1024q σ1024q`. -/
theorem signCore_B1024 (P : XChoices) (hr : P.rm = .halfEven ∨ P.rm = .halfAway)
    (htw : twOkN P.rc 10 = true) (htc : twConjN P.rc 64 9 = true) (k : RawKey 10)
    (hn : ntruB k = true) {α : ℝ} (h2 : α ^ 2 ≤ 2 ^ 19 / 12289) (hk : k.HybridLe α)
    (hgpv : k.GpvLe (117 / 100)) (hF : ∀ o, ‖fftZ k.F o‖ ≤ 7365)
    (hG : ∀ o, ‖fftZ k.G o‖ ≤ 7365) : SignCore P 0 k 725 7365 0 lamY1024q σ1024q := by
  have hroot := k.root_le1024 hn h2 hk hF hG
  have hfg := k.norm_fft_le_of_hybridLe (B := 725) hk (by norm_num) (by
    rw [le_div_iff₀ (by norm_num)] at h2
    linarith [h2])
  refine ⟨fun o => by exact_mod_cast (hfg o).1, fun o => by exact_mod_cast hF o,
    storeC_ok1024 P k htw hn h2 hk hgpv hF hG hroot (by norm_num) (by norm_num) (fun j hj => ?_)
      (by norm_num [lamY1024q]),
    storeC_realB P 0 k σ1024q hr htc fun _ =>
      expandDivB1024 P k htw hn h2 hk hF hG fun o => (hroot o).trans (by norm_num)⟩
  simp only [lamY1024q, Nat.ne_of_lt hj, ↓reduceIte]
  norm_num

/-! ## Theorem B -/

/-- **Theorem B, Falcon-512, the signing attempt** (ePrint 2026/1531 Table 5, p. 42; the 32.64
format: §7.4, p. 39): for a scale-first `C` with key expansion at 64 fraction bits (`C.xn = 0`),
`C.x.rm` ties to even or away, tables `twOkN C.x.rc 9` and `twConjN C.x.rc 64 8`, every root and
division mode, and a raw key with `fG - gF = q`, αhybrid ≤ 4, αGPV ≤ 1.17 and `‖F̂‖, ‖Ĝ‖ ≤ 3500`
(exact values), the signing attempts on 96-bit and 128-bit words with sampler answers clamped to
`⌊t̄⌋ ± 19` are bit-identical. -/
theorem sign32_eq_sign64_B512 (C : Choices) (ht : C.target = .scaleFirst) (hxn : C.xn = 0)
    (hr : C.x.rm = .halfEven ∨ C.x.rm = .halfAway) (htw : twOkN C.x.rc 9 = true)
    (htc : twConjN C.x.rc 64 8 = true) (k : RawKey 9) (hn : ntruB k = true) (hk : k.HybridLe 4)
    (hgpv : k.GpvLe (117 / 100)) (hF : ∀ o, ‖fftZ k.F o‖ ≤ 3500)
    (hG : ∀ o, ‖fftZ k.G o‖ ≤ 3500) {m : Type → Type*} [Monad m] [LawfulMonad m]
    (samp : Fx 64 → Fx 64 → m ℤ) (c : ZPoly) :
    signX { C with word := some 32 } (clampS 19 samp) (storeC C.x C.xn k) k c =
      signX { C with word := some 64 } (clampS 19 samp) (storeC C.x C.xn k) k c :=
  sign32_eq_sign64_of_core C ht (L := 8) (by norm_num) k
    (hxn ▸ signCore_B512 C.x hr htw htc k hn hk hgpv hF hG) htw le_rfl lamY512q_nonneg
    (by norm_num) (by norm_num) (sideY512 (by norm_num)) (sideY512 (by norm_num)) samp c

/-- **Theorem B, Falcon-512, the signer with SamplerZ** (ePrint 2026/1531 Table 5, p. 42; §7.4,
p. 39): under the premises of `sign32_eq_sign64_B512`, the signer `signMsgX` with the executable
SamplerZ (`falcon512S`) gives bit-identical outputs in 32.64 and 64.64 on every message, salt
source, hash and random-bit source. -/
theorem signMsgZ_32_64_B512 (C : Choices) (ht : C.target = .scaleFirst) (hxn : C.xn = 0)
    (hr : C.x.rm = .halfEven ∨ C.x.rm = .halfAway) (htw : twOkN C.x.rc 9 = true)
    (htc : twConjN C.x.rc 64 8 = true) (k : RawKey 9) (hn : ntruB k = true) (hk : k.HybridLe 4)
    (hgpv : k.GpvLe (117 / 100)) (hF : ∀ o, ‖fftZ k.F o‖ ≤ 3500)
    (hG : ∀ o, ‖fftZ k.G o‖ ≤ 3500) {m : Type → Type*} [Monad m] [LawfulMonad m] {S M : Type}
    (ub : ℕ → m ℕ) (salt : m S) (hash : S → M → m ZPoly) (msg : M) :
    signMsgX { C with word := some 32 } (fun s => samplerZ falcon512S s ub) salt hash k msg =
      signMsgX { C with word := some 64 } (fun s => samplerZ falcon512S s ub) salt hash k msg :=
  signMsgZ_32_64_of_core C ht (L := 8) (by norm_num) k
    (hxn ▸ signCore_B512 C.x hr htw htc k hn hk hgpv hF hG) htw le_rfl lamY512q_nonneg
    (by norm_num) (by norm_num) (sideY512 (by norm_num)) (sideY512 (by norm_num)) falcon512S ub
    (fun s => clampS_samplerZ s ub) salt hash msg

/-- **Theorem B, Falcon-1024 with γroot, the signing attempt** (ePrint 2026/1531 Table 5, p. 42, at
ePrint 2026/2431 §3.3's `γhybrid`, `γF,G`, `γroot`, p. 8): for a scale-first `C` with `C.xn = 0`,
`C.x.rm` ties to even or away, tables `twOkN C.x.rc 10` and `twConjN C.x.rc 64 9`, every root and
division mode, and a raw key with `fG - gF = q`, αhybrid ≤ α (`α² ≤ 2¹⁹/q`), αGPV ≤ 1.17,
`‖F̂‖, ‖Ĝ‖ ≤ 7365` and `‖g10/g00‖ ≤ 32` (exact values), the signing attempts on 96-bit and
128-bit words with sampler answers clamped to `⌊t̄⌋ ± 19` are bit-identical. -/
theorem sign32_eq_sign64_BR1024 (C : Choices) (ht : C.target = .scaleFirst) (hxn : C.xn = 0)
    (hr : C.x.rm = .halfEven ∨ C.x.rm = .halfAway) (htw : twOkN C.x.rc 10 = true)
    (htc : twConjN C.x.rc 64 9 = true) (k : RawKey 10) (hn : ntruB k = true) {α : ℝ}
    (h2 : α ^ 2 ≤ 2 ^ 19 / 12289) (hk : k.HybridLe α) (hgpv : k.GpvLe (117 / 100))
    (hF : ∀ o, ‖fftZ k.F o‖ ≤ 7365) (hG : ∀ o, ‖fftZ k.G o‖ ≤ 7365)
    (hroot : ∀ o, ‖k.g10 o / k.g00 o‖ ≤ 32) {m : Type → Type*} [Monad m] [LawfulMonad m]
    (samp : Fx 64 → Fx 64 → m ℤ) (c : ZPoly 10) :
    signX { C with word := some 32 } (clampS 19 samp) (storeC C.x C.xn k σ1024q) k c =
      signX { C with word := some 64 } (clampS 19 samp) (storeC C.x C.xn k σ1024q) k c :=
  sign32_eq_sign64_of_core C ht (L := 9) (by norm_num) k
    (hxn ▸ signCore_BR1024 C.x hr htw htc k hn h2 hk hgpv hF hG hroot) htw le_rfl
    (fun j => (lam1024q_bounds j).1) (by norm_num) (by norm_num) (sideYR1024 (by norm_num))
    (sideYR1024 (by norm_num)) samp c

/-- **Theorem B, Falcon-1024 with γroot, the signer with SamplerZ**: under the premises of
`sign32_eq_sign64_BR1024`, the signer `signMsgX … σ1024q` with the executable SamplerZ
(`falcon1024S`) gives bit-identical outputs in 32.64 and 64.64 on every message, salt source, hash
and random-bit source. -/
theorem signMsgZ_32_64_BR1024 (C : Choices) (ht : C.target = .scaleFirst) (hxn : C.xn = 0)
    (hr : C.x.rm = .halfEven ∨ C.x.rm = .halfAway) (htw : twOkN C.x.rc 10 = true)
    (htc : twConjN C.x.rc 64 9 = true) (k : RawKey 10) (hn : ntruB k = true) {α : ℝ}
    (h2 : α ^ 2 ≤ 2 ^ 19 / 12289) (hk : k.HybridLe α) (hgpv : k.GpvLe (117 / 100))
    (hF : ∀ o, ‖fftZ k.F o‖ ≤ 7365) (hG : ∀ o, ‖fftZ k.G o‖ ≤ 7365)
    (hroot : ∀ o, ‖k.g10 o / k.g00 o‖ ≤ 32) {m : Type → Type*} [Monad m] [LawfulMonad m]
    {S M : Type} (ub : ℕ → m ℕ) (salt : m S) (hash : S → M → m (ZPoly 10)) (msg : M) :
    signMsgX { C with word := some 32 } (fun s => samplerZ falcon1024S s ub) salt hash k msg
        σ1024q =
      signMsgX { C with word := some 64 } (fun s => samplerZ falcon1024S s ub) salt hash k msg
        σ1024q :=
  signMsgZ_32_64_of_core C ht (L := 9) (by norm_num) k
    (hxn ▸ signCore_BR1024 C.x hr htw htc k hn h2 hk hgpv hF hG hroot) htw le_rfl
    (fun j => (lam1024q_bounds j).1) (by norm_num) (by norm_num) (sideYR1024 (by norm_num))
    (sideYR1024 (by norm_num)) falcon1024S ub (fun s => clampS_samplerZ1024 s ub) salt hash msg

/-- **Falcon-1024 without γroot, `35 ≤ i ≤ 64`, the signing attempt**: under the premises of
`sign32_eq_sign64_BR1024` without `‖g10/g00‖ ≤ 32` (root `≤ 613.71` from eq. (40)), the signing
attempts on `(i + 64)`-bit and 128-bit words are bit-identical for `35 ≤ i ≤ 64`. `i = 32` is not
covered. -/
theorem signX_word_eq_64_B1024 (C : Choices) (ht : C.target = .scaleFirst) (hxn : C.xn = 0)
    (hr : C.x.rm = .halfEven ∨ C.x.rm = .halfAway) (htw : twOkN C.x.rc 10 = true)
    (htc : twConjN C.x.rc 64 9 = true) (k : RawKey 10) (hn : ntruB k = true) {α : ℝ}
    (h2 : α ^ 2 ≤ 2 ^ 19 / 12289) (hk : k.HybridLe α) (hgpv : k.GpvLe (117 / 100))
    (hF : ∀ o, ‖fftZ k.F o‖ ≤ 7365) (hG : ∀ o, ‖fftZ k.G o‖ ≤ 7365) {i : ℕ} (hi : 35 ≤ i)
    (hi64 : i ≤ 64) {m : Type → Type*} [Monad m] [LawfulMonad m] (samp : Fx 64 → Fx 64 → m ℤ)
    (c : ZPoly 10) :
    signX { C with word := some i } (clampS 19 samp) (storeC C.x C.xn k σ1024q) k c =
      signX { C with word := some 64 } (clampS 19 samp) (storeC C.x C.xn k σ1024q) k c :=
  have hc : SignCore C.x C.xn k 725 7365 0 lamY1024q σ1024q :=
    hxn ▸ signCore_B1024 C.x hr htw htc k hn h2 hk hgpv hF hG
  (signX_word_of_core C ht (L := 9) (by norm_num) k hc htw le_rfl lamY1024q_nonneg
    (by norm_num) (by norm_num) (by omega) hi64 (sideY1024 hi) samp c).trans
    (signX_word_of_core C ht (L := 9) (by norm_num) k hc htw le_rfl lamY1024q_nonneg
      (by norm_num) (by norm_num) (by norm_num) le_rfl (sideY1024 (by norm_num)) samp c).symm

/-- **Falcon-1024 without γroot, `35 ≤ i ≤ 64`, the signer with SamplerZ**: under the premises of
`signX_word_eq_64_B1024`, the signer `signMsgX … σ1024q` with the executable SamplerZ
(`falcon1024S`) gives bit-identical outputs on `(i + 64)`-bit and 128-bit words. `i = 32` is not
covered. -/
theorem signMsgZ_word_eq_64_B1024 (C : Choices) (ht : C.target = .scaleFirst) (hxn : C.xn = 0)
    (hr : C.x.rm = .halfEven ∨ C.x.rm = .halfAway) (htw : twOkN C.x.rc 10 = true)
    (htc : twConjN C.x.rc 64 9 = true) (k : RawKey 10) (hn : ntruB k = true) {α : ℝ}
    (h2 : α ^ 2 ≤ 2 ^ 19 / 12289) (hk : k.HybridLe α) (hgpv : k.GpvLe (117 / 100))
    (hF : ∀ o, ‖fftZ k.F o‖ ≤ 7365) (hG : ∀ o, ‖fftZ k.G o‖ ≤ 7365) {i : ℕ} (hi : 35 ≤ i)
    (hi64 : i ≤ 64) {m : Type → Type*} [Monad m] [LawfulMonad m] {S M : Type} (ub : ℕ → m ℕ)
    (salt : m S) (hash : S → M → m (ZPoly 10)) (msg : M) :
    signMsgX { C with word := some i } (fun s => samplerZ falcon1024S s ub) salt hash k msg
        σ1024q =
      signMsgX { C with word := some 64 } (fun s => samplerZ falcon1024S s ub) salt hash k msg
        σ1024q :=
  have hc : SignCore C.x C.xn k 725 7365 0 lamY1024q σ1024q :=
    hxn ▸ signCore_B1024 C.x hr htw htc k hn h2 hk hgpv hF hG
  (signMsgZ_word_of_core C ht (L := 9) (by norm_num) k hc htw le_rfl lamY1024q_nonneg
    (by norm_num) (by norm_num) (by omega) hi64 (sideY1024 hi) falcon1024S ub
    (fun s => clampS_samplerZ1024 s ub) salt hash msg).trans
    (signMsgZ_word_of_core C ht (L := 9) (by norm_num) k hc htw le_rfl lamY1024q_nonneg
      (by norm_num) (by norm_num) (by norm_num) le_rfl (sideY1024 (by norm_num)) falcon1024S ub
      (fun s => clampS_samplerZ1024 s ub) salt hash msg).symm

end FalconPrecision.Exec
