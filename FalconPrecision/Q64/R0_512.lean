/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.R0
public import FalconPrecision.Q64.Target512

/-! # `R0` at Falcon-512: `HS512` and `HBudget512`'s first conjunct give `H0_512`

`pathSum_embed64_512`: an experiment on `Key64G`s at Falcon-512 and its embedding make the same
number of signing attempts. `r0_512 : R0_512 …` for every value of every parameter: the executable
world factors through 0.6.0's SamplerZ oracle (`exec64G_eq`, `exec_factor`), at most `1024` SamplerZ
calls per attempt (`pathSum_execZ`), the sampler hop at `falcon512S` (`sampler_hopEpsG`) and the
threshold step (`thresh_general`). -/

@[expose] public section

open OracleSpec OracleComp MeasureTheory InformationTheory LatticeCrypto FalconPrecision.RenyiPath
  FalconPrecision.Errors.HopB FalconPrecision.Exec
open scoped ENNReal

universe u

namespace FalconPrecision.Q64

variable {ιA : Type} {aux : OracleSpec.{0, 0} ιA}

/-- **Embedding keeps the attempt count** at Falcon-512. -/
theorem pathSum_embed64_512 (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (check64 : Check64_512)
    {α : Type} {oe : OracleComp (specK64G 8 params512 falcon512S P n aux δq check64) α} {K : ℝ}
    (h : PathSum (wK64G 8 params512 falcon512S P n δq check64) oe K) :
    PathSum (wKS P n δq) (embed64G 8 params512 falcon512S P n δq check64 oe) K := by
  have h1 := pathSum_simulateQ_impl (embed64ImplG 8 params512 falcon512S P n δq check64)
    (w := wKS P n δq) (c := 1) zero_le_one (fun t => by
      rcases t with x | kc <;>
        exact pathSum_query _ (by simp only [one_mul, sub_nonneg]; exact le_of_eq rfl)) h
  rwa [one_mul] at h1

/-- **`R0` at Falcon-512**: `HS512` and `HBudget512`'s first conjunct give `H0_512`, for every
value of every parameter (`1024·K ≤ 1024·2⁶⁴` SamplerZ calls along every execution, `ε_S ≥ 0`
from `HS512`). -/
theorem r0_512 (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D : ℝ)
    (check64 : Check64_512) : R0_512.{u} lam N₀ aS εS cS η₁ Wtail D check64 := by
  intro hHS hB ιA aux _ m _ _ _ _ C hC δq K hK implA sampI hI ub hub α _ _ _ oe hoe s hs θ hθ
    hwin
  obtain ⟨ha2, hcS⟩ := hB.1 C.samp.base
  have ha : 1 < aS C.samp.base := by linarith
  have hε := eps_nonneg_of_HSG sminOk512 hHS C.samp hC.shiftRej ub hub ha
  have hN := pathSum_execZ C δq (pathSum_embed64_512 C.x C.xn δq check64 hoe)
  have e : ∀ samp : Fx 64 → Fx 64 → m ℤ,
      simulateQ (execImpl64G 8 params512 falcon512S C δq check64 implA samp) oe =
        simulateQ (implZP falcon512S implA samp)
          (simulateQ (execZ C δq) (embed64G 8 params512 falcon512S C.x C.xn δq check64 oe)) := by
    intro samp
    rw [exec64G_eq, ← execImplS_eq, ← implZ_eq]
    exact exec_factor C δq implA samp _
  rw [e] at hwin
  rw [e]
  have hhop := sampler_hopEpsG falcon512S ha hε C.samp implA ub sampI
    (hHS C.samp hC.shiftRej ub hub) hI _ hN hs
  have hK' : (1024 : ℝ) * K ≤ ((1024 : ℕ) : ℝ) * 2 ^ 64 := by
    have : (K : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hK
    push_cast
    linarith
  have hxy := (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right hK' hε))) _).trans hhop
  have hθ' : ENNReal.ofReal ((2 : ℝ) ^ (-((lam : ℝ) - 2))) ≤ θ := by
    rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]; exact hθ
  exact thresh_general θ ha (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos _) hcS hθ' hxy hwin

end FalconPrecision.Q64
