import FalconPrecision.Exec.RangeOfCheck1024

/-! `FalconPrecision.Exec.RangeOfCheck`, `RangeOfCheck1024`: the threshold bounds `devU` and
`rangeU` on small cases; `checkRange` from `check` and the 32.64 = 64.64 corollaries depend only on
the standard axioms. -/

open FalconPrecision.Exec

example : devU 30 0 (fun _ => 1) 0 = 31 ∧ devU 30 0 (fun _ => 1) 1 = 129 ∧
    devU 30 (1 / 2) (fun _ => 0) 1 = 66 := by
  norm_num [devU]

example : rangeU 100 0 0 (fun _ => 1) 1 1 0 := by norm_num [rangeU, devU]

example : ¬ rangeU 15 0 0 (fun _ => 1) 1 1 0 := by norm_num [rangeU, devU]

/--
info: 'FalconPrecision.Exec.checkRange_of_checkP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms checkRange_of_checkP

/--
info: 'FalconPrecision.Exec.checkRange_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms checkRange_of_check

/--
info: 'FalconPrecision.Exec.sign32_eq_sign64_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sign32_eq_sign64_of_check

/--
info: 'FalconPrecision.Exec.signMsgZ_32_64_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signMsgZ_32_64_of_check

/--
info: 'FalconPrecision.Exec.checkRange_of_check1024' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms checkRange_of_check1024

/--
info: 'FalconPrecision.Exec.sign32_eq_sign64_1024_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sign32_eq_sign64_1024_of_check

/--
info: 'FalconPrecision.Exec.signMsgZ_32_64_1024_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signMsgZ_32_64_1024_of_check
