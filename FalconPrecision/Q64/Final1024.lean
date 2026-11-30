/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.Assembly
public import FalconPrecision.Q64.R0
public import FalconPrecision.Q64.Reductions
public import FalconPrecision.Q64.Lin
public import FalconPrecision.Q64.Check64Sound
public import FalconPrecision.Q64.Tail

/-! # The Falcon-1024 theorem at `2⁶⁴` signing attempts

`q64FromHyps`: `Q64FromHyps` for every parameter (`q64Assembly` with `r0`, `r1`, `r2a`, `r2b`).
The numerals: `Θ1024` (`check64`'s `D = 2⁻⁶⁰`, `s = 2⁻⁵⁷`, `r̄ = 2⁻³⁰`, `M = 2⁻¹¹⁰`, `B = 2⁻⁷⁷`),
`λ″ = 256`, `N₀ = 2³⁰`, `c_S = 2^(3/16)` (79-bit table) and `2^(9/16)` (72-bit table),
`η₁ = 2⁻³⁴⁰`, `η_W = 2⁻³⁴¹`, `ε = 2⁻³⁸`, `W_tail = 2⁻⁷⁶`, `HS`'s `aSCert`, `εSCert`. At them:
the smoothing bound on the leaf range (`gaussSum_mem_falcon`), `boxTail ≤ 2⁻³⁵²` (`boxTail_le`),
`Tail414`'s `W_tail` inequality (`wtail1024`), `HBudget` (`hbudget1024`), `Meaningful1024`
(`meaningful1024`). `q64Final1024 : Q64Final1024 256 cS1024 η₁1024 (check64 Θ1024)`.
`worlds1024`: the ideal worlds of the target exist together in `OracleComp (wspecU aux)`.

Not proved here: that any key passes `check64 Θ1024` (KAT acceptance is evidence), and what
`Q64Target1024` does not cover (Target.lean's header). -/

@[expose] public section

open OracleSpec OracleComp MeasureTheory LatticeCrypto FalconPrecision.Exec FalconPrecision.Errors
open scoped ENNReal

universe u

namespace FalconPrecision.Q64

/-! ## The composition -/

/-- **`Q64FromHyps`** for every value of every parameter. -/
theorem q64FromHyps (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞)
    (η₁ Wtail D M B : ℝ) (check64 : Check64) (E : CallEmbed64 check64) (L : Lin413 check64) :
    Q64FromHyps.{u} lam N₀ aS εS cS η₁ Wtail D M B check64 E L := by
  intro hM hE hS hL hT hC hB
  have h3 : 3 ≤ lam := le_trans (by norm_num) hM.1
  exact ⟨hM, q64Assembly lam N₀ cS η₁ Wtail check64 E h3 hE
    ⟨r0 lam N₀ aS εS cS η₁ Wtail D check64 hS hB, r1 η₁ Wtail E hE hT,
      r2a lam N₀ aS εS cS η₁ Wtail D M B E L h3 hE hL hT hC hB,
      r2b lam N₀ aS εS cS η₁ Wtail D M B E L h3 hM.2.1 hE hL hC hB⟩⟩

/-! ## The numerals -/

/-- `check64`'s numerals at Falcon-1024: `D = 2⁻⁶⁰`, `s = 2⁻⁵⁷`, `r̄ = 2⁻³⁰`, `M = 2⁻¹¹⁰`,
`B = 2⁻⁷⁷`. -/
def Θ1024 : Params64 := ⟨1 / 2 ^ 60, 1 / 2 ^ 57, 1 / 2 ^ 30, 1 / 2 ^ 110, 1 / 2 ^ 77⟩

/-- `c_S` per table: `2^(9/16)` (72-bit table), `2^(3/16)` (79-bit table). -/
noncomputable def cS1024 : BaseBits → ℝ≥0∞
  | .b72 => ENNReal.ofReal ((2 : ℝ) ^ (9 / 16 : ℝ))
  | .b79 => ENNReal.ofReal ((2 : ℝ) ^ (3 / 16 : ℝ))

/-- `η₁ = 2⁻³⁴⁰`. -/
noncomputable def η₁1024 : ℝ := 1 / 2 ^ 340

/-- `η_W = 2⁻³⁴¹`. -/
noncomputable def ηW1024 : ℝ := 1 / 2 ^ 341

/-- `ε = 2⁻³⁸`. -/
noncomputable def ε1024 : ℝ := 1 / 2 ^ 38

/-- `W_tail = 2⁻⁷⁶`. -/
noncomputable def Wtail1024 : ℝ := 1 / 2 ^ 76

/-- `N₀ = 2³⁰`. -/
def N₀1024 : ℕ := 2 ^ 30

/-! ## The smoothing bound and the box tail -/

/-- **Smoothing on Falcon's leaves**: for `σ ≥ 1.277`, `ρ_{σ,c}(ℤ)` is `√(2π)σ` within the
relative error `2⁻³⁸`. -/
theorem gaussSum_mem_falcon {σ : ℝ} (c : ℝ) (hσ : 1277 / 1000 ≤ σ) :
    (1 - 1 / 2 ^ 38) * √(2 * Real.pi) * σ ≤ discreteGaussianSum σ c ∧
      discreteGaussianSum σ c ≤ (1 + 1 / 2 ^ 38) * √(2 * Real.pi) * σ := by
  have hσ0 : 0 < σ := by linarith
  obtain ⟨h1, h2⟩ := ThetaTail.discreteGaussianSum_mem σ c hσ0
  have ht := GaussTail.tail_le_falcon σ hσ
  have hc : 0 ≤ σ * √(2 * Real.pi) := by positivity
  constructor
  · calc (1 - 1 / 2 ^ 38) * √(2 * Real.pi) * σ = σ * √(2 * Real.pi) * (1 - 1 / 2 ^ 38) := by
          ring
      _ ≤ σ * √(2 * Real.pi) * (1 - ThetaTail.tail σ) := by gcongr
      _ ≤ _ := h1
  · calc discreteGaussianSum σ c ≤ σ * √(2 * Real.pi) * (1 + ThetaTail.tail σ) := h2
      _ ≤ σ * √(2 * Real.pi) * (1 + 1 / 2 ^ 38) := by gcongr
      _ = _ := by ring

/-- **The box tail**: `boxTail ≤ 2⁻³⁵²` (`P[|z − c| ≥ 41.5] ≤ 2(1 + 2⁻³⁶)·exp(−259)`). -/
theorem boxTail_le : boxTail ≤ ENNReal.ofReal (1 / 2 ^ 352) := by
  refine iSup_le fun σ => iSup_le fun hσ => iSup_le fun c => ?_
  have hσ1 : 1277 / 1000 ≤ σ := le_trans (by norm_num [σlo1024]) hσ.1
  have hσ0 : 0 < σ := by linarith
  refine (GaussTail.measure_abs_ge_falcon σ c boxY hσ1 (by norm_num [boxY])).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hs2 := pow_le_pow_left₀ hσ0.le hσ.2 2
  have hx : 259 ≤ boxY ^ 2 / (2 * σ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    norm_num [boxY, σmax1024] at hs2 ⊢
    linarith
  have h2 : (2 : ℝ) ^ 360 ≤ Real.exp 259 := by
    calc (2 : ℝ) ^ 360 = Real.exp (Real.log 2) ^ 360 := by rw [Real.exp_log two_pos]
      _ = Real.exp (360 * Real.log 2) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp 259 := Real.exp_le_exp.2 (by linarith [Real.log_two_lt_d9])
  have h3 : Real.exp (-(boxY ^ 2 / (2 * σ ^ 2))) ≤ ((2 : ℝ) ^ 360)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (h2.trans (Real.exp_le_exp.2 hx))
  have p360 : (2 : ℝ) ^ 360 = 2 ^ 180 * 2 ^ 180 := pow_add 2 180 180
  have p352 : (2 : ℝ) ^ 352 = 2 ^ 176 * 2 ^ 176 := pow_add 2 176 176
  calc 2 * (1 + 1 / 2 ^ 36) * Real.exp (-(boxY ^ 2 / (2 * σ ^ 2))) ≤
        2 * (1 + 1 / 2 ^ 36) * ((2 : ℝ) ^ 360)⁻¹ := by gcongr
    _ ≤ 1 / 2 ^ 352 := by rw [p360, p352]; norm_num

/-- `Tail414`'s box condition at the numerals: `η_W + 2048·boxTail ≤ η₁`. -/
theorem box1024 : ENNReal.ofReal ηW1024 + 2048 * boxTail ≤ ENNReal.ofReal η₁1024 := by
  have p340 : (2 : ℝ) ^ 340 = 2 ^ 170 * 2 ^ 170 := pow_add 2 170 170
  have p341 : (2 : ℝ) ^ 341 = 2 ^ 170 * 2 ^ 171 := pow_add 2 170 171
  have p352 : (2 : ℝ) ^ 352 = 2 ^ 176 * 2 ^ 176 := pow_add 2 176 176
  calc ENNReal.ofReal ηW1024 + 2048 * boxTail ≤
        ENNReal.ofReal ηW1024 + 2048 * ENNReal.ofReal (1 / 2 ^ 352) := by
        gcongr; exact boxTail_le
    _ = ENNReal.ofReal (ηW1024 + 2048 * (1 / 2 ^ 352)) := by
        rw [ENNReal.ofReal_add (by rw [ηW1024]; positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal η₁1024 :=
        ENNReal.ofReal_le_ofReal (by rw [ηW1024, η₁1024, p340, p341, p352]; norm_num)

/-- `Tail414`'s `W_tail` inequality at the numerals. -/
theorem wtail1024 : (√(2 * (Θ1024.Mq : ℝ) * Real.log (1 / (ηW1024 /
      (2 * 2048 * ((1 + ε1024) / (1 - ε1024)) ^ 2048)))) + √(Θ1024.Bq : ℝ)) ^ 2 ≤
    Wtail1024 := by
  have hM : (Θ1024.Mq : ℝ) = 1 / 2 ^ 110 := by norm_num [Θ1024]
  have hB : (Θ1024.Bq : ℝ) = 1 / 2 ^ 77 := by norm_num [Θ1024]
  rw [hM, hB]
  set κ := (1 + ε1024) / (1 - ε1024)
  have hκ0 : 0 < κ := by norm_num [κ, ε1024]
  have hκ : κ ≤ 2 := by norm_num [κ, ε1024]
  have hw : (0 : ℝ) < ηW1024 := by rw [ηW1024]; positivity
  have hL : Real.log (1 / (ηW1024 / (2 * 2048 * κ ^ 2048))) ≤ 8192 := by
    rw [one_div_div, Real.log_div (by positivity) hw.ne', Real.log_mul (by norm_num)
      (by positivity), Real.log_pow, ηW1024, one_div, Real.log_inv, Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 2048 by norm_num)
    have h2 := Real.log_le_sub_one_of_pos hκ0
    push_cast
    linarith [Real.log_two_lt_d9]
  have hX : √(2 * (1 / 2 ^ 110) * Real.log (1 / (ηW1024 / (2 * 2048 * κ ^ 2048)))) ≤
      √(1 / 2 ^ 77) / 4 := by
    have h16 : (√(1 / 2 ^ 77) / 4) ^ 2 = 1 / 2 ^ 77 / 16 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
    rw [Real.sqrt_le_left (by positivity), h16]
    calc 2 * (1 / 2 ^ 110) * Real.log (1 / (ηW1024 / (2 * 2048 * κ ^ 2048))) ≤
          2 * (1 / 2 ^ 110) * 8192 := by gcongr
      _ ≤ 1 / 2 ^ 77 / 16 := by norm_num
  calc (√(2 * (1 / 2 ^ 110) * Real.log (1 / (ηW1024 / (2 * 2048 * κ ^ 2048)))) +
        √(1 / 2 ^ 77)) ^ 2 ≤ (√(1 / 2 ^ 77) / 4 + √(1 / 2 ^ 77)) ^ 2 := by gcongr
    _ = 25 / 16 * √(1 / 2 ^ 77) ^ 2 := by ring
    _ ≤ Wtail1024 := by rw [Real.sq_sqrt (by positivity), Wtail1024]; norm_num

/-! ## `HBudget` and `Meaningful1024` -/

/-- `HBudget`'s `H2a` conjunct at `λ″ = 256` (order `509`). -/
theorem h2a1024 : (2 : ℝ) ^ 64 * Real.log ((1 - η₁1024) ^ (-508 : ℝ) *
      Real.exp (508 * κ₂ 509 σlo1024 * (Wtail1024 * σmax1024 ^ 2)) + η₁1024) ≤
    508 * Real.log ((1 + 1 / (4 * (N₀1024 : ℝ))) ^ N₀1024) := by
  have p340 : (2 : ℝ) ^ 340 = 2 ^ 170 * 2 ^ 170 := pow_add 2 170 170
  have hη0 : 0 < η₁1024 := by rw [η₁1024]; positivity
  have hη1 : η₁1024 ≤ 1 / 2 ^ 200 := by
    rw [η₁1024]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  set E := 508 * κ₂ 509 σlo1024 * (Wtail1024 * σmax1024 ^ 2)
  have hE0 : 0 ≤ E := by norm_num [E, κ₂, σlo1024, σmax1024, Wtail1024]
  have hE : E ≤ 1 / 2 ^ 58 := by norm_num [E, κ₂, σlo1024, σmax1024, Wtail1024]
  have hx := Real.exp_bound_div_one_sub_of_interval hE0 (hE.trans_lt (by norm_num))
  have hx' : Real.exp E ≤ 1 / (1 - 1 / 2 ^ 58) :=
    hx.trans (one_div_le_one_div_of_le (by linarith) (by linarith))
  have h0 : 0 ≤ 1 - η₁1024 := by linarith
  have h508 : 0 < 1 - 508 * η₁1024 := by linarith
  have hp : (1 - η₁1024) ^ (-508 : ℝ) ≤ 1 / (1 - 508 * η₁1024) := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -η₁1024 by linarith) 508
    rw [← sub_eq_add_neg] at hb
    rw [show (-508 : ℝ) = -((508 : ℕ) : ℝ) by norm_num, Real.rpow_neg h0, Real.rpow_natCast,
      inv_eq_one_div]
    exact one_div_le_one_div_of_le h508 (le_trans (le_of_eq (by push_cast; ring)) hb)
  have hy : (1 - η₁1024) ^ (-508 : ℝ) * Real.exp E + η₁1024 ≤
      1 / (1 - 508 * η₁1024) * (1 / (1 - 1 / 2 ^ 58)) + η₁1024 :=
    add_le_add (mul_le_mul hp hx' (Real.exp_pos E).le (one_div_pos.2 h508).le) le_rfl
  have hy0 : 0 < (1 - η₁1024) ^ (-508 : ℝ) * Real.exp E + η₁1024 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Real.rpow_nonneg h0 _) (Real.exp_pos E).le)
      hη0
  have hl := Real.log_le_sub_one_of_pos hy0
  have hN : (0 : ℝ) < 1 + 1 / (4 * (N₀1024 : ℝ)) := by positivity
  have hr := Real.one_sub_inv_le_log_of_pos hN
  rw [Real.log_pow]
  calc (2 : ℝ) ^ 64 * Real.log ((1 - η₁1024) ^ (-508 : ℝ) * Real.exp E + η₁1024) ≤
        2 ^ 64 * (1 / (1 - 508 * η₁1024) * (1 / (1 - 1 / 2 ^ 58)) + η₁1024 - 1) := by
        gcongr; linarith
    _ ≤ 508 * (N₀1024 * (1 - (1 + 1 / (4 * (N₀1024 : ℝ)))⁻¹)) := by
        simp only [η₁1024, p340, N₀1024]
        norm_num
    _ ≤ 508 * (N₀1024 * Real.log (1 + 1 / (4 * (N₀1024 : ℝ)))) := by gcongr

/-- `HBudget`'s `H2b` conjunct at `λ″ = 256` (order `511`) and `D = 2⁻⁶⁰`. -/
theorem h2b1024 : Real.exp (511 * 512 * ((2 : ℝ) ^ 64 * s1Att (1 / 2 ^ 60)) *
      ((1 / 2 + 1 / 2 ^ 19) / (3 / 10) ^ 2) / (2 * 510)) ≤
    (1 + 1 / (4 * (N₀1024 : ℝ))) ^ N₀1024 := by
  set F := 511 * 512 * ((2 : ℝ) ^ 64 * s1Att (1 / 2 ^ 60)) * ((1 / 2 + 1 / 2 ^ 19) / (3 / 10) ^ 2) /
    (2 * 510)
  have hF0 : 0 ≤ F := by norm_num [F, s1Att]
  have hF : F ≤ 1 / 8 := by norm_num [F, s1Att]
  have hN : (N₀1024 : ℝ) * (1 / (4 * N₀1024)) = 1 / 4 := by
    have : (N₀1024 : ℝ) ≠ 0 := by norm_num [N₀1024]
    field_simp
  have hb := one_add_mul_le_pow
    (show (-2 : ℝ) ≤ 1 / (4 * N₀1024) by linarith [show (0 : ℝ) ≤ 1 / (4 * N₀1024) by positivity])
    N₀1024
  calc Real.exp F ≤ 1 / (1 - F) :=
        Real.exp_bound_div_one_sub_of_interval hF0 (hF.trans_lt (by norm_num))
    _ ≤ 1 + N₀1024 * (1 / (4 * N₀1024)) := by
        rw [hN, div_le_iff₀ (by linarith)]
        linarith
    _ ≤ _ := hb

/-- **`HBudget`** at the numerals (`λ″ = 256`, `N₀ = 2³⁰`, `aSCert`, `εSCert`, `cS1024`,
`η₁ = 2⁻³⁴⁰`, `W_tail = 2⁻⁷⁶`, `D = 2⁻⁶⁰`). -/
theorem hbudget1024 :
    HBudget 256 N₀1024 aSCert εSCert cS1024 η₁1024 Wtail1024 (Θ1024.Dq : ℝ) := by
  have hD : (Θ1024.Dq : ℝ) = 1 / 2 ^ 60 := by norm_num [Θ1024]
  refine ⟨fun b => ?_, ⟨by rw [η₁1024]; positivity, ?_, ?_⟩, by rw [hD]; positivity,
    by rw [hD]; norm_num, ?_⟩
  · cases b <;> refine ⟨by norm_num [aSCert], ENNReal.ofReal_le_ofReal ?_⟩ <;>
      simp only [aSCert, εSCert] <;>
      rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos, ← Real.exp_mul,
        ← Real.exp_add, ← Real.exp_mul, Real.exp_le_exp] <;>
      norm_num <;>
      linarith [Real.log_two_gt_d9]
  · rw [η₁1024]
    exact (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by norm_num))
  · rw [show 1 - (2 * ((256 : ℕ) : ℝ) - 3) = -508 by norm_num,
      show 2 * ((256 : ℕ) : ℝ) - 3 - 1 = 508 by norm_num,
      show 2 * ((256 : ℕ) : ℝ) - 3 = 509 by norm_num]
    exact h2a1024
  · rw [hD, show 2 * ((256 : ℕ) : ℝ) - 1 = 511 by norm_num,
      show 2 * ((256 : ℕ) : ℝ) = 512 by norm_num, show (2 : ℝ) * (512 - 2) = 2 * 510 by norm_num]
    exact h2b1024

/-- **`Meaningful1024`** at `λ″ = 256`, `cS1024`, `η₁ = 2⁻³⁴⁰`. -/
theorem meaningful1024 : Meaningful1024 256 cS1024 η₁1024 := by
  have p272 : (2 : ℝ) ^ 272 = 2 ^ 136 * 2 ^ 136 := pow_add 2 136 136
  have p340 : (2 : ℝ) ^ 340 = 2 ^ 170 * 2 ^ 170 := pow_add 2 170 170
  have key : ∀ c : ℝ, 0 ≤ c → c ≤ 2 → ENNReal.ofReal c * ENNReal.ofReal (2 ^ 64 * η₁1024) ≤
      (2 : ℝ≥0∞) ^ (-(((256 : ℕ) : ℝ) + 16)) := by
    intro c hc0 hc2
    rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_ofNat 2,
      ENNReal.ofReal_rpow_of_pos two_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show -(((256 : ℕ) : ℝ) + 16) = -((272 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
      Real.rpow_natCast]
    calc c * (2 ^ 64 * η₁1024) ≤ 2 * (2 ^ 64 * η₁1024) := by
          gcongr
          rw [η₁1024]; positivity
      _ ≤ ((2 : ℝ) ^ 272)⁻¹ := by rw [η₁1024, p340, p272]; norm_num
  have h2 : ∀ r : ℝ, r ≤ 1 → (2 : ℝ) ^ r ≤ 2 := fun r hr =>
    (Real.rpow_le_rpow_of_exponent_le one_le_two hr).trans_eq (Real.rpow_one 2)
  refine ⟨by norm_num, by norm_num, fun b => ?_, fun b => ?_⟩
  · cases b
    · exact ENNReal.ofReal_le_ofReal (h2 _ (by norm_num))
    · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num))
  · cases b <;> exact key _ (by positivity) (h2 _ (by norm_num))

/-! ## The theorem -/

/-- **`HTail`** at the numerals: `tail414` with the smoothing bound, `wtail1024` and `box1024`. -/
theorem htail1024 : HTail.{u} (embedE (check64 Θ1024)) Wtail1024 η₁1024 :=
  tail414 (embedE (check64 Θ1024)) (linE (check64 Θ1024)) Θ1024.Dq Θ1024.Mq Θ1024.Bq ε1024 ηW1024
    Wtail1024 η₁1024 embedE_spec (hlin _) (check64_sound Θ1024) (by norm_num [Θ1024])
    (by norm_num [Θ1024]) (by rw [ηW1024]; positivity)
    (by rw [ηW1024]; exact (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by norm_num)))
    (by norm_num [ε1024]) (by norm_num [ε1024])
    (fun σ c hσ => gaussSum_mem_falcon c (le_trans (by norm_num [σlo1024]) hσ.1)) wtail1024
    box1024

/-- **The Falcon-1024 theorem at `2⁶⁴` signing attempts**: `Meaningful1024` and `Q64Target1024`
at `λ″ = 256`, `c_S = 2^(3/16)` / `2^(9/16)`, `η₁ = 2⁻³⁴⁰` and `check64 Θ1024`. -/
theorem q64Final1024 : Q64Final1024.{u} 256 cS1024 η₁1024 (check64 Θ1024) :=
  q64FromHyps 256 N₀1024 aSCert εSCert cS1024 η₁1024 Wtail1024 Θ1024.Dq Θ1024.Mq Θ1024.Bq
    (check64 Θ1024) (embedE (check64 Θ1024)) (linE (check64 Θ1024)) meaningful1024 embedE_spec
    hs1024 (hlin _) htail1024 (check64_sound Θ1024) hbudget1024

/-- **Non-vacuity of the worlds**: in `OracleComp (wspecU aux)` the ideal worlds of
`Q64Target1024` exist (`exec_sampler_worlds_exist1024`). -/
theorem worlds1024 {ιA : Type} {aux : OracleSpec.{0, 0} ιA} [OracleSpec.AnswerMeasure aux] :
    ∃ (implA : QueryImpl aux (OracleComp (wspecU aux)))
      (implE implM implF : QueryImpl (FalconGame.spec aux Falcon.CallP) (OracleComp (wspecU aux)))
      (sampI : Fx 64 → Fx 64 → OracleComp (wspecU aux) ℤ) (ub : ℕ → OracleComp (wspecU aux) ℕ),
      IdealWorlds falcon1024S implA implE implM implF sampI ub := by
  obtain ⟨implA, implE, implM, implF, sampI, ub, hAE, hAM, hAF, hE, hM, hF, hsamp, hI, hub⟩ :=
    exec_sampler_worlds_exist1024 (aux := aux)
  exact ⟨implA, implE, implM, implF, sampI, ub, ⟨hAE, hAM, hAF, hE, hM, hF, hsamp, hI, hub⟩⟩

end FalconPrecision.Q64
