/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
import FalconPrecision.Q64.Target
import FalconPrecision.Exec.SignWitness1024

/-! The scopes of the `2⁶⁴` targets are inhabited, kernel-checked: one concrete choice `cScope`
(ties to even everywhere, scale-first, no words or range checks, `1/q` at 77 bits, `xn = 32`,
SamplerZ with shift rejection) satisfies `Q64.Scope1024` and `Q64.Scope512`. Its twiddle tables are
decided by kernel evaluation (`decide +kernel`), where 0.6.0/0.7.0 give them by `#eval` only (E7,
E24). Keys passing the checks are not constructed here: that rests on the `#eval` facts. -/

open FalconPrecision.Exec FalconPrecision.Q64

/-- The scope point: `cW1024` with `xn = 32` and SamplerZ with shift rejection. -/
def cScope : Choices := { Witness.cW1024 with xn := 32, samp := ⟨.plain, true, .b72⟩ }

theorem twOkN_halfEven_10 : twOkN .halfEven 10 = true := by decide +kernel

theorem twOk_halfEven : twOk .halfEven = true := by decide +kernel

theorem scope1024_cScope : Scope1024 cScope :=
  ⟨⟨by decide, twOkN_halfEven_10, rfl, rfl, fun _ h => nomatch h⟩, rfl, rfl, rfl, rfl⟩

theorem scope512_cScope : Scope512 cScope :=
  ⟨⟨by decide, twOk_halfEven, rfl, rfl, fun _ h => nomatch h⟩, rfl, rfl, rfl, rfl⟩

/--
info: 'scope1024_cScope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scope1024_cScope

/--
info: 'scope512_cScope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scope512_cScope
