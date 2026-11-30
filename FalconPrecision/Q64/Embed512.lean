/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.Embed
public import FalconPrecision.Q64.Target512

/-! # The call embedding at Falcon-512

`embedE512 check64 : CallEmbed512 check64` (`embedEG` at `L = 8`, `params512`, `falcon512S`) and
`embedE512_spec : CallEmbedSpec512 check64 (embedE512 check64)`: `embedE_specG` at `1024` calls per
attempt (`2^(8+2)`). -/

@[expose] public section

open FalconPrecision.Exec

namespace FalconPrecision.Q64

universe u

variable (check64 : Check64_512) in
/-- **The call embedding at Falcon-512**: `embedEG` at `L = 8`, `params512`, `falcon512S`. -/
noncomputable def embedE512 : CallEmbed512 check64 :=
  embedEG 8 params512 falcon512S check64

variable {check64 : Check64_512}

theorem embedE512_eq : embedE512 check64 = embedEG 8 params512 falcon512S check64 := rfl

/-- **The Falcon-512 call embedding meets its specifying hypotheses** (at most `1024` calls per
attempt). -/
theorem embedE512_spec : CallEmbedSpec512.{u} check64 (embedE512 check64) := by
  rw [embedE512_eq]
  exact embedE_specG (by norm_num)

end FalconPrecision.Q64
