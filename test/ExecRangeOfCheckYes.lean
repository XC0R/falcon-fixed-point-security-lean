import FalconPrecision.Exec.RangeOfCheckYes
import FalconPrecision.Exec.WordHopOfCheck

/-! `FalconPrecision.Exec.SignRangeP`, `RangeOfCheckYes`, `WordHopOfCheck`: the node bounds
`lamY512q`, `lamY1024q` and the side conditions `SideP` on small cases; the general and "Yes"
32.64 = 64.64 theorems and the `_of_check` word theorems depend only on the standard axioms. -/

open FalconPrecision.Exec

example : lamY512q 8 = 179 ∧ lamY512q 0 = 9923 / 10000 ∧ lamY1024q 9 = 614 ∧
    lamY1024q 8 = 999 / 1000 := by
  norm_num [lamY512q, lamY1024q]

example : ¬ SideP 0 1 0 1 1 fun _ => 0 := fun h => by
  have := h.bc
  norm_num at this

/--
info: 'FalconPrecision.Exec.signX_wordP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signX_wordP

/--
info: 'FalconPrecision.Exec.sign32_eq_sign64P' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sign32_eq_sign64P

/--
info: 'FalconPrecision.Exec.signMsgZ_32_64P' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signMsgZ_32_64P

/--
info: 'FalconPrecision.Exec.checkRange_of_sideP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms checkRange_of_sideP

/--
info: 'FalconPrecision.Exec.sign32_eq_sign64_of_checkP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sign32_eq_sign64_of_checkP

/--
info: 'FalconPrecision.Exec.signMsgZ_32_64_of_checkP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signMsgZ_32_64_of_checkP

/--
info: 'FalconPrecision.Exec.yes512_fallbacks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms yes512_fallbacks

/--
info: 'FalconPrecision.Exec.yes1024_fallbacks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms yes1024_fallbacks

/--
info: 'FalconPrecision.Exec.checkRange_of_yes512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms checkRange_of_yes512

/--
info: 'FalconPrecision.Exec.sign32_eq_sign64_yes512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sign32_eq_sign64_yes512

/--
info: 'FalconPrecision.Exec.signMsgZ_32_64_yes512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signMsgZ_32_64_yes512

/--
info: 'FalconPrecision.Exec.checkRange_of_yes1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms checkRange_of_yes1024

/--
info: 'FalconPrecision.Exec.signX_word_eq_64_yes1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signX_word_eq_64_yes1024

/--
info: 'FalconPrecision.Exec.signMsgZ_word_eq_64_yes1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signMsgZ_word_eq_64_yes1024

/--
info: 'FalconPrecision.Exec.checkRange_of_yesR1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms checkRange_of_yesR1024

/--
info: 'FalconPrecision.Exec.sign32_eq_sign64_yesR1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sign32_eq_sign64_yesR1024

/--
info: 'FalconPrecision.Exec.signMsgZ_32_64_yesR1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signMsgZ_32_64_yesR1024

/--
info: 'FalconPrecision.Exec.exec_word_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exec_word_of_check

/--
info: 'FalconPrecision.Exec.exec_word_of_check1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exec_word_of_check1024

/--
info: 'FalconPrecision.Exec.falcon512_exec_word_sampler_vs_true_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms falcon512_exec_word_sampler_vs_true_of_check

/--
info: 'FalconPrecision.Exec.falcon1024_exec_word_sampler_vs_true_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms falcon1024_exec_word_sampler_vs_true_of_check

/--
info: 'FalconPrecision.Exec.falcon1024_exec_word_sampler_vs_true256_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms falcon1024_exec_word_sampler_vs_true256_of_check
