/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.Check64Sound
public import FalconPrecision.Q64.Embed512

/-! # `HLin` and `HCheck` at Falcon-512

`sqLo512 ^ 2 < 512 < sqHi512 ^ 2` (`sqLo512_sq_lt`, `sqHi512_sq_gt`) and `sqLo512 < √512 < sqHi512`
(`sqLo512_lt_sqrt`, `sqrt_lt_sqHi512`). `linE512 check64 : Lin413_512 check64` (`linEG` at `L = 8`,
`params512`, `falcon512S`); `hlin512 : HLin512 (embedE512 check64) (linE512 check64)` for every
`check64` (`hlinG`); `check64_sound512 Θ : HCheck512 (embedE512 (check64_512 Θ))
(linE512 (check64_512 Θ)) Θ.Dq Θ.Mq Θ.Bq` for every `Θ` (`check64_soundG` at `σ512q`, `1024`
calls, `sqLo512`, `sqHi512`, stored leaves in `[σlo512, σmax512]`). That any key passes
`check64_512 Θ` is not proved. -/

@[expose] public section

open FalconPrecision.Exec

namespace FalconPrecision.Exec

/-- `sqLo512` is below `√512`: `sqLo512² < 512`. -/
theorem sqLo512_sq_lt : sqLo512 ^ 2 < 512 := by norm_num [sqLo512]

/-- `sqHi512` is above `√512`: `512 < sqHi512²`. -/
theorem sqHi512_sq_gt : 512 < sqHi512 ^ 2 := by norm_num [sqHi512]

theorem sqLo512_lt_sqrt : (sqLo512 : ℝ) < √512 := by
  rw [← Real.sqrt_sq (by norm_num [sqLo512] : (0 : ℝ) ≤ sqLo512)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by exact_mod_cast sqLo512_sq_lt)

theorem sqrt_lt_sqHi512 : √512 < (sqHi512 : ℝ) := by
  rw [← Real.sqrt_sq (by norm_num [sqHi512] : (0 : ℝ) ≤ sqHi512)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast sqHi512_sq_gt)

end FalconPrecision.Exec

namespace FalconPrecision.Q64

variable (check64 : Check64_512) in
/-- **Lemma 4.13's objects for the Falcon-512 call embedding**: `linEG` at `L = 8`, `params512`,
`falcon512S`. -/
noncomputable def linE512 : Lin413_512 check64 :=
  linEG 8 params512 falcon512S check64

variable {check64 : Check64_512}

theorem linE512_eq : linE512 check64 = linEG 8 params512 falcon512S check64 := rfl

/-- **`HLin` for the Falcon-512 call embedding** (H's Lemma 4.13), for every `check64`. -/
theorem hlin512 : HLin512 (embedE512 check64) (linE512 check64) := by
  rw [embedE512_eq, linE512_eq]
  exact hlinG check64

/-- **Soundness of `check64_512`**: for every `Θ`, all of `HCheck512` (`1024` calls, stored leaves
in `[σlo512, σmax512]`) for the Falcon-512 call embedding and Lemma 4.13's objects at `D = Dq`,
`M = Mq`, `B = Bq`. The numerals `Θ` are not restricted. That any key passes `check64_512 Θ` is
not proved. -/
theorem check64_sound512 (Θ : Params64) :
    HCheck512 (embedE512 (check64_512 Θ)) (linE512 (check64_512 Θ)) Θ.Dq Θ.Mq Θ.Bq := by
  rw [embedE512_eq, linE512_eq]
  unfold check64_512
  have e : (2 : ℚ) ^ (8 + 1) = 512 := by norm_num
  exact check64_soundG (S := params512) Θ rfl (by norm_num [σ512q]) (by norm_num)
    (by norm_num [sqLo512]) (e ▸ sqLo512_sq_lt.le) (by norm_num [sqHi512]) (e ▸ sqHi512_sq_gt.le)
    (by norm_num [falcon512S]) (by norm_num [falcon512S, params512]) (by norm_num [falcon512S])
    (by norm_num [σlo512, params512]) (by norm_num [σmax512])

end FalconPrecision.Q64
