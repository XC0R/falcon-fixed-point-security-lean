/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.Final1024
public import FalconPrecision.Q64.Tail512
public import FalconPrecision.Q64.R0_512
public import FalconPrecision.Q64.SamplerHS512
public import FalconPrecision.Q64.Check64Sound512

/-! # The Falcon-512 theorem at `2⁶⁴` signing attempts

`q64FromHyps512`: `Q64FromHyps512` for every parameter (`q64Assembly512` with `r0_512`, `r1_512`,
`r2a512`, `r2b512`). The numerals: Falcon-1024's `Θ1024`, `cS1024`, `ε1024 = 2⁻³⁸`,
`Wtail1024 = 2⁻⁷⁶`, `N₀1024 = 2³⁰`; `λ″ = 128`, `η₁ = 2⁻²¹²`, `η_W = 2⁻²¹³`; `HS512`'s `aSCert`,
`εSCert`. At them: the smoothing bound on `[σlo512, σmax512]` (`gaussSum_mem_falcon`),
`boxTail512 ≤ 2⁻³⁵²` (`boxTail512_le`), `Tail414_512`'s `W_tail` inequality (`wtail512`) and box
condition (`box512`), `HBudget512` (`hbudget512`), `Meaningful512` (`meaningful512`).
`q64Final512 : Q64Final512 128 cS1024 η₁512 (check64_512 Θ1024)`. `worlds512`: the ideal worlds
of the target exist together in `OracleComp (wspecU aux)`.

Not proved here: that any key passes `check64_512 Θ1024` (KAT acceptance is evidence), and what
`Q64Target512` does not cover (Target.lean's header). -/

@[expose] public section

open OracleSpec OracleComp MeasureTheory LatticeCrypto FalconPrecision.Exec FalconPrecision.Errors
open scoped ENNReal

universe u

namespace FalconPrecision.Q64

/-! ## The composition -/

/-- **`Q64FromHyps512`** for every value of every parameter. -/
theorem q64FromHyps512 (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞)
    (η₁ Wtail D M B : ℝ) (check64 : Check64_512) (E : CallEmbed512 check64)
    (Ln : Lin413_512 check64) :
    Q64FromHyps512.{u} lam N₀ aS εS cS η₁ Wtail D M B check64 E Ln := by
  intro hM hE hS hL hT hC hB
  have h3 : 3 ≤ lam := le_trans (by norm_num) hM.1
  exact ⟨hM, q64Assembly512 lam N₀ cS η₁ Wtail check64 E h3 hE
    ⟨r0_512 lam N₀ aS εS cS η₁ Wtail D check64 hS hB, r1_512 η₁ Wtail E hE hT,
      r2a512 lam N₀ aS εS cS η₁ Wtail D M B E Ln h3 hE hL hT hC hB,
      r2b512 lam N₀ aS εS cS η₁ Wtail D M B E Ln h3 hM.2.1 hE hL hC hB⟩⟩

/-! ## The numerals -/

/-- `η₁ = 2⁻²¹²`. -/
noncomputable def η₁512 : ℝ := 1 / 2 ^ 212

/-- `η_W = 2⁻²¹³`. -/
noncomputable def ηW512 : ℝ := 1 / 2 ^ 213

/-! ## The box tail -/

/-- **The box tail at Falcon-512**: `boxTail512 ≤ 2⁻³⁵²` (`P[|z − c| ≥ 41.5] ≤
2(1 + 2⁻³⁶)·exp(−259)` for `σ ∈ [σlo512, σmax512]`). -/
theorem boxTail512_le : boxTail512 ≤ ENNReal.ofReal (1 / 2 ^ 352) := by
  refine iSup_le fun σ => iSup_le fun hσ => iSup_le fun c => ?_
  have hσ1 : 1277 / 1000 ≤ σ := le_trans (by norm_num [σlo512]) hσ.1
  have hσ0 : 0 < σ := by linarith
  refine (GaussTail.measure_abs_ge_falcon σ c boxY hσ1 (by norm_num [boxY])).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hs2 := pow_le_pow_left₀ hσ0.le hσ.2 2
  have hx : 259 ≤ boxY ^ 2 / (2 * σ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    norm_num [boxY, σmax512] at hs2 ⊢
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

/-- `Tail414_512`'s box condition at the numerals: `η_W + 1024·boxTail512 ≤ η₁`. -/
theorem box512 :
    ENNReal.ofReal ηW512 + ((1024 : ℕ) : ℝ≥0∞) * boxTail512 ≤ ENNReal.ofReal η₁512 := by
  simp only [Nat.cast_ofNat]
  have p352 : (2 : ℝ) ^ 352 = 2 ^ 176 * 2 ^ 176 := pow_add 2 176 176
  calc ENNReal.ofReal ηW512 + 1024 * boxTail512 ≤
        ENNReal.ofReal ηW512 + 1024 * ENNReal.ofReal (1 / 2 ^ 352) := by
        gcongr; exact boxTail512_le
    _ = ENNReal.ofReal (ηW512 + 1024 * (1 / 2 ^ 352)) := by
        rw [ENNReal.ofReal_add (by rw [ηW512]; positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal η₁512 :=
        ENNReal.ofReal_le_ofReal (by rw [ηW512, η₁512, p352]; norm_num)

/-- `Tail414_512`'s `W_tail` inequality at the numerals (`1024` calls). -/
theorem wtail512 : (√(2 * (Θ1024.Mq : ℝ) * Real.log (1 / (ηW512 /
      (2 * ((1024 : ℕ) : ℝ) * ((1 + ε1024) / (1 - ε1024)) ^ 1024)))) + √(Θ1024.Bq : ℝ)) ^ 2 ≤
    Wtail1024 := by
  simp only [Nat.cast_ofNat]
  have hM : (Θ1024.Mq : ℝ) = 1 / 2 ^ 110 := by norm_num [Θ1024]
  have hB : (Θ1024.Bq : ℝ) = 1 / 2 ^ 77 := by norm_num [Θ1024]
  rw [hM, hB]
  set κ := (1 + ε1024) / (1 - ε1024)
  have hκ0 : 0 < κ := by norm_num [κ, ε1024]
  have hκ : κ ≤ 2 := by norm_num [κ, ε1024]
  have hw : (0 : ℝ) < ηW512 := by rw [ηW512]; positivity
  have hL : Real.log (1 / (ηW512 / (2 * 1024 * κ ^ 1024))) ≤ 8192 := by
    rw [one_div_div, Real.log_div (by positivity) hw.ne', Real.log_mul (by norm_num)
      (by positivity), Real.log_pow, ηW512, one_div, Real.log_inv, Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 1024 by norm_num)
    have h2 := Real.log_le_sub_one_of_pos hκ0
    push_cast
    linarith [Real.log_two_lt_d9]
  have hX : √(2 * (1 / 2 ^ 110) * Real.log (1 / (ηW512 / (2 * 1024 * κ ^ 1024)))) ≤
      √(1 / 2 ^ 77) / 4 := by
    have h16 : (√(1 / 2 ^ 77) / 4) ^ 2 = 1 / 2 ^ 77 / 16 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
    rw [Real.sqrt_le_left (by positivity), h16]
    calc 2 * (1 / 2 ^ 110) * Real.log (1 / (ηW512 / (2 * 1024 * κ ^ 1024))) ≤
          2 * (1 / 2 ^ 110) * 8192 := by gcongr
      _ ≤ 1 / 2 ^ 77 / 16 := by norm_num
  calc (√(2 * (1 / 2 ^ 110) * Real.log (1 / (ηW512 / (2 * 1024 * κ ^ 1024)))) +
        √(1 / 2 ^ 77)) ^ 2 ≤ (√(1 / 2 ^ 77) / 4 + √(1 / 2 ^ 77)) ^ 2 := by gcongr
    _ = 25 / 16 * √(1 / 2 ^ 77) ^ 2 := by ring
    _ ≤ Wtail1024 := by rw [Real.sq_sqrt (by positivity), Wtail1024]; norm_num

/-! ## `HTail512`, `HBudget512` and `Meaningful512` -/

/-- **`HTail512`** at the numerals: `tail414_512` with the smoothing bound, `wtail512` and
`box512`. -/
theorem htail512 : HTail512.{u} (embedE512 (check64_512 Θ1024)) Wtail1024 η₁512 :=
  tail414_512 (embedE512 (check64_512 Θ1024)) (linE512 (check64_512 Θ1024)) Θ1024.Dq Θ1024.Mq
    Θ1024.Bq ε1024 ηW512 Wtail1024 η₁512 embedE512_spec hlin512 (check64_sound512 Θ1024)
    (by norm_num [Θ1024]) (by norm_num [Θ1024]) (by rw [ηW512]; positivity)
    (by rw [ηW512]; exact (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by norm_num)))
    (by norm_num [ε1024]) (by norm_num [ε1024])
    (fun σ c hσ => gaussSum_mem_falcon c (le_trans (by norm_num [σlo512]) hσ.1)) wtail512
    box512

/-- `HBudget512`'s `H2a` conjunct at `λ″ = 128` (order `253`), `κ₂` at `σlo512`. -/
theorem h2a512 : (2 : ℝ) ^ 64 * Real.log ((1 - η₁512) ^ (-252 : ℝ) *
      Real.exp (252 * κ₂ 253 σlo512 * (Wtail1024 * σmax512 ^ 2)) + η₁512) ≤
    252 * Real.log ((1 + 1 / (4 * (N₀1024 : ℝ))) ^ N₀1024) := by
  have hη0 : 0 < η₁512 := by rw [η₁512]; positivity
  have hη1 : η₁512 ≤ 1 / 2 ^ 200 := by
    rw [η₁512]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  set E := 252 * κ₂ 253 σlo512 * (Wtail1024 * σmax512 ^ 2)
  have hE0 : 0 ≤ E := by norm_num [E, κ₂, σlo512, σmax512, Wtail1024]
  have hE : E ≤ 1 / 2 ^ 59 := by norm_num [E, κ₂, σlo512, σmax512, Wtail1024]
  have hx := Real.exp_bound_div_one_sub_of_interval hE0 (hE.trans_lt (by norm_num))
  have hx' : Real.exp E ≤ 1 / (1 - 1 / 2 ^ 59) :=
    hx.trans (one_div_le_one_div_of_le (by linarith) (by linarith))
  have h0 : 0 ≤ 1 - η₁512 := by linarith
  have h252 : 0 < 1 - 252 * η₁512 := by linarith
  have hp : (1 - η₁512) ^ (-252 : ℝ) ≤ 1 / (1 - 252 * η₁512) := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -η₁512 by linarith) 252
    rw [← sub_eq_add_neg] at hb
    rw [show (-252 : ℝ) = -((252 : ℕ) : ℝ) by norm_num, Real.rpow_neg h0, Real.rpow_natCast,
      inv_eq_one_div]
    exact one_div_le_one_div_of_le h252 (le_trans (le_of_eq (by push_cast; ring)) hb)
  have hy : (1 - η₁512) ^ (-252 : ℝ) * Real.exp E + η₁512 ≤
      1 / (1 - 252 * η₁512) * (1 / (1 - 1 / 2 ^ 59)) + η₁512 :=
    add_le_add (mul_le_mul hp hx' (Real.exp_pos E).le (one_div_pos.2 h252).le) le_rfl
  have hy0 : 0 < (1 - η₁512) ^ (-252 : ℝ) * Real.exp E + η₁512 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Real.rpow_nonneg h0 _) (Real.exp_pos E).le)
      hη0
  have hl := Real.log_le_sub_one_of_pos hy0
  have hN : (0 : ℝ) < 1 + 1 / (4 * (N₀1024 : ℝ)) := by positivity
  have hr := Real.one_sub_inv_le_log_of_pos hN
  rw [Real.log_pow]
  calc (2 : ℝ) ^ 64 * Real.log ((1 - η₁512) ^ (-252 : ℝ) * Real.exp E + η₁512) ≤
        2 ^ 64 * (1 / (1 - 252 * η₁512) * (1 / (1 - 1 / 2 ^ 59)) + η₁512 - 1) := by
        gcongr; linarith
    _ ≤ 252 * (N₀1024 * (1 - (1 + 1 / (4 * (N₀1024 : ℝ)))⁻¹)) := by
        simp only [η₁512, N₀1024]
        norm_num
    _ ≤ 252 * (N₀1024 * Real.log (1 + 1 / (4 * (N₀1024 : ℝ)))) := by gcongr

/-- `HBudget512`'s `H2b` conjunct at `λ″ = 128` (order `255`), `1024` calls, `D = 2⁻⁶⁰`. -/
theorem h2b512 : Real.exp (255 * 256 * ((2 : ℝ) ^ 64 * s1AttG 1024 (1 / 2 ^ 60)) *
      ((1 / 2 + 1 / 2 ^ 19) / (3 / 10) ^ 2) / (2 * 254)) ≤
    (1 + 1 / (4 * (N₀1024 : ℝ))) ^ N₀1024 := by
  set F := 255 * 256 * ((2 : ℝ) ^ 64 * s1AttG 1024 (1 / 2 ^ 60)) *
    ((1 / 2 + 1 / 2 ^ 19) / (3 / 10) ^ 2) / (2 * 254)
  have hF0 : 0 ≤ F := by norm_num [F, s1AttG]
  have hF : F ≤ 1 / 8 := by norm_num [F, s1AttG]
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

/-- **`HBudget512`** at the numerals (`λ″ = 128`, `N₀ = 2³⁰`, `aSCert`, `εSCert`, `cS1024`,
`η₁ = 2⁻²¹²`, `W_tail = 2⁻⁷⁶`, `D = 2⁻⁶⁰`; `1024·2⁶⁴` calls in H0). -/
theorem hbudget512 :
    HBudget512 128 N₀1024 aSCert εSCert cS1024 η₁512 Wtail1024 (Θ1024.Dq : ℝ) := by
  have hD : (Θ1024.Dq : ℝ) = 1 / 2 ^ 60 := by norm_num [Θ1024]
  refine ⟨fun b => ?_, ⟨by rw [η₁512]; positivity, ?_, ?_⟩, by rw [hD]; positivity,
    by rw [hD]; norm_num, ?_⟩
  · cases b <;> refine ⟨by norm_num [aSCert], ENNReal.ofReal_le_ofReal ?_⟩ <;>
      simp only [aSCert, εSCert] <;>
      rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos, ← Real.exp_mul,
        ← Real.exp_add, ← Real.exp_mul, Real.exp_le_exp] <;>
      norm_num <;>
      linarith [Real.log_two_gt_d9]
  · rw [η₁512]
    exact (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by norm_num))
  · rw [show 1 - (2 * ((128 : ℕ) : ℝ) - 3) = -252 by norm_num,
      show 2 * ((128 : ℕ) : ℝ) - 3 - 1 = 252 by norm_num,
      show 2 * ((128 : ℕ) : ℝ) - 3 = 253 by norm_num]
    exact h2a512
  · rw [hD, show 2 * ((128 : ℕ) : ℝ) - 1 = 255 by norm_num,
      show 2 * ((128 : ℕ) : ℝ) = 256 by norm_num, show (2 : ℝ) * (256 - 2) = 2 * 254 by norm_num]
    exact h2b512

/-- **`Meaningful512`** at `λ″ = 128`, `cS1024`, `η₁ = 2⁻²¹²`. -/
theorem meaningful512 : Meaningful512 128 cS1024 η₁512 := by
  have key : ∀ c : ℝ, 0 ≤ c → c ≤ 2 → ENNReal.ofReal c * ENNReal.ofReal (2 ^ 64 * η₁512) ≤
      (2 : ℝ≥0∞) ^ (-(((128 : ℕ) : ℝ) + 16)) := by
    intro c hc0 hc2
    rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_ofNat 2,
      ENNReal.ofReal_rpow_of_pos two_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show -(((128 : ℕ) : ℝ) + 16) = -((144 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
      Real.rpow_natCast]
    calc c * (2 ^ 64 * η₁512) ≤ 2 * (2 ^ 64 * η₁512) := by
          gcongr
          rw [η₁512]; positivity
      _ ≤ ((2 : ℝ) ^ 144)⁻¹ := by rw [η₁512]; norm_num
  have h2 : ∀ r : ℝ, r ≤ 1 → (2 : ℝ) ^ r ≤ 2 := fun r hr =>
    (Real.rpow_le_rpow_of_exponent_le one_le_two hr).trans_eq (Real.rpow_one 2)
  refine ⟨by norm_num, by norm_num, fun b => ?_, fun b => ?_⟩
  · cases b
    · exact ENNReal.ofReal_le_ofReal (h2 _ (by norm_num))
    · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num))
  · cases b <;> exact key _ (by positivity) (h2 _ (by norm_num))

/-! ## The theorem -/

/-- **The Falcon-512 theorem at `2⁶⁴` signing attempts**: `Meaningful512` and `Q64Target512` at
`λ″ = 128`, `c_S = 2^(3/16)` / `2^(9/16)`, `η₁ = 2⁻²¹²` and `check64_512 Θ1024`. -/
theorem q64Final512 : Q64Final512.{u} 128 cS1024 η₁512 (check64_512 Θ1024) :=
  q64Final512_of_fromHyps (q64FromHyps512 128 N₀1024 aSCert εSCert cS1024 η₁512 Wtail1024 Θ1024.Dq
    Θ1024.Mq Θ1024.Bq (check64_512 Θ1024) (embedE512 _) (linE512 _)) meaningful512
    embedE512_spec hs512 hlin512 htail512 (check64_sound512 Θ1024) hbudget512

/-- **Non-vacuity of the worlds**: in `OracleComp (wspecU aux)` the ideal worlds of
`Q64Target512` exist (`exec_sampler_worlds_exist`). -/
theorem worlds512 {ιA : Type} {aux : OracleSpec.{0, 0} ιA} [OracleSpec.AnswerMeasure aux] :
    ∃ (implA : QueryImpl aux (OracleComp (wspecU aux)))
      (implE implM implF : QueryImpl (FalconGame.spec aux Falcon.CallP) (OracleComp (wspecU aux)))
      (sampI : Fx 64 → Fx 64 → OracleComp (wspecU aux) ℤ) (ub : ℕ → OracleComp (wspecU aux) ℕ),
      IdealWorlds falcon512S implA implE implM implF sampI ub := by
  obtain ⟨implA, implE, implM, implF, sampI, ub, hAE, hAM, hAF, hE, hM, hF, hsamp, hI, hub⟩ :=
    exec_sampler_worlds_exist (aux := aux)
  exact ⟨implA, implE, implM, implF, sampI, ub, ⟨hAE, hAM, hAF, hE, hM, hF, hsamp, hI, hub⟩⟩

end FalconPrecision.Q64
