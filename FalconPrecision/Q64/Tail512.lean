/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.Tail
public import FalconPrecision.Q64.Reductions
public import FalconPrecision.Q64.Assembly
public import FalconPrecision.Q64.Target512

/-! # `Tail414`, `R1`, `R2a`, `R2b` and `Q64Assembly` at Falcon-512

The generic theorems at `L = 8`, `params512`, `falcon512S`, `Nc = 1024` SamplerZ calls per attempt
and stored leaves in `[σlo512, σmax512]`, for every value of every parameter:
`tail414_512 : Tail414_512 E Ln …` (`tail414G`, `1024 = 2^(8+2)`, `0 < σlo512`), `r1_512`
(`r1G`), `r2a512` (`r2aG`, `1.277 ≤ σlo512`), `r2b512` (`r2bG`), `q64Assembly512`
(`q64AssemblyG`). Their premises are proved elsewhere: `CallEmbedSpec512` (`embedE512_spec`),
`HLin512` (`hlin512`), `HCheck512` (`check64_sound512`), the hops of `Q64Assembly512` (`r0_512`
and the theorems here), and, at the numerals, the smoothing bound on `[σlo512, σmax512]`, the
`W_tail` and box conditions, `HTail512` and `HBudget512` (`Q64.Final512`). -/

@[expose] public section

open FalconPrecision.Exec
open scoped ENNReal

universe u

namespace FalconPrecision.Q64

variable {check64 : Check64_512}

/-- **`Tail414` at Falcon-512.** -/
theorem tail414_512 (E : CallEmbed512 check64) (Ln : Lin413_512 check64)
    (D M B ε ηW Wtail η₁ : ℝ) : Tail414_512.{u} E Ln D M B ε ηW Wtail η₁ :=
  tail414G 1024 σlo512 σmax512 E Ln D M B ε ηW Wtail η₁ (by norm_num) (by norm_num [σlo512])

/-- **`R1` at Falcon-512.** -/
theorem r1_512 (η₁ Wtail : ℝ) (E : CallEmbed512 check64) : R1_512.{u} η₁ Wtail E :=
  r1G 1024 η₁ Wtail E

/-- **`R2a` at Falcon-512.** -/
theorem r2a512 (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D M B : ℝ)
    (E : CallEmbed512 check64) (Ln : Lin413_512 check64) :
    R2a512.{u} lam N₀ aS εS cS η₁ Wtail D M B E Ln :=
  r2aG 1024 σlo512 σmax512 lam N₀ aS εS cS η₁ Wtail D M B E Ln (by norm_num [σlo512])

/-- **`R2b` at Falcon-512.** -/
theorem r2b512 (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D M B : ℝ)
    (E : CallEmbed512 check64) (Ln : Lin413_512 check64) :
    R2b512.{u} lam N₀ aS εS cS η₁ Wtail D M B E Ln :=
  r2bG 1024 σlo512 σmax512 lam N₀ aS εS cS η₁ Wtail D M B E Ln

/-- **The assembly at Falcon-512.** -/
theorem q64Assembly512 (lam N₀ : ℕ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail : ℝ)
    (check64 : Check64_512) (E : CallEmbed512 check64) :
    Q64Assembly512.{u} lam N₀ cS η₁ Wtail check64 E :=
  q64AssemblyG 1024 lam N₀ cS η₁ Wtail check64 E

end FalconPrecision.Q64
