import FalconPrecision.Exec.StoreReal

/-! `FalconPrecision.Exec.StoreReal`: `RMode.rdiv` on negated ties, `CTree.realB` and `expandDivB`
on size-4 keys (false for `floor`, and for ties up at `n = 1` through the final lowering, with
ties-to-even tables and nonzero divisors, so only the rounding premise fails; false for ties away
with a zero divisor), the tables of ties to even kernel-checked (`twConjN`, `decide +kernel`, at
64 and 96 fraction bits, levels `1..9`); the theorems depend only on the standard axioms. -/

open FalconPrecision.Exec

example : RMode.halfEven.rdiv (-3) 2 = -RMode.halfEven.rdiv 3 2 ∧
    RMode.halfAway.rdiv (-3) 2 = -RMode.halfAway.rdiv 3 2 ∧
    RMode.halfUp.rdiv (-3) 2 ≠ -RMode.halfUp.rdiv 3 2 ∧
    RMode.floor.rdiv (-1) 2 ≠ -RMode.floor.rdiv 1 2 := by decide

/-- A raw key of size 4. -/
def keyR4 : RawKey 2 :=
  ⟨fun i => [1, 2, 0, -1].getD i.1 0, fun i => [3, -1, 1, 0].getD i.1 0,
    fun i => [2, 0, -3, 1].getD i.1 0, fun i => [-1, 4, 1, 2].getD i.1 0⟩

/-- The zero raw key of size 4. -/
def keyR0 : RawKey 2 := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

example : (storeC ⟨.floor, .halfEven, .direct, .plain⟩ 0 keyR4).realB = false ∧
    expandDivB ⟨.floor, .halfEven, .direct, .plain⟩ 64 keyR4 = true := by decide +kernel

example : (storeC ⟨.halfUp, .halfEven, .direct, .plain⟩ 1 keyR4).realB = false ∧
    (expandC ⟨.halfUp, .halfEven, .direct, .plain⟩ 65 keyR4).realB = true ∧
    twConjN .halfEven 65 1 = true ∧
    expandDivB ⟨.halfUp, .halfEven, .direct, .plain⟩ 65 keyR4 = true := by decide +kernel

example : expandDivB ⟨.halfAway, .halfAway, .direct, .plain⟩ 64 keyR0 = false ∧
    (storeC ⟨.halfAway, .halfAway, .direct, .plain⟩ 0 keyR0).realB = false := by decide +kernel

example : expandDivB ⟨.halfEven, .halfEven, .direct, .ntru⟩ 64 keyR4 = true ∧
    twConjN .floor 64 1 = false := by decide +kernel

theorem twConjN_halfEven_64 : twConjN .halfEven 64 9 = true := by decide +kernel

theorem twConjN_halfEven_96 : twConjN .halfEven 96 9 = true := by decide +kernel

/-- `storeC_realB` for ties to even (operations and tables) at `n = 0` or `n = 32` and sizes up to
`2^10`: the tables are `twConjN_halfEven_64`, `twConjN_halfEven_96`; in direct division every
divisor nonzero (`expandDivB`) remains a premise. -/
theorem storeC_realB_halfEven (P : XChoices) (n : ℕ) {L : ℕ} (k : RawKey (L + 1)) (σq : ℚ)
    (hrm : P.rm = .halfEven) (hrc : P.rc = .halfEven) (hn : n = 0 ∨ n = 32) (hL : L ≤ 9)
    (hd : P.dm = .direct → expandDivB P (64 + n) k = true) : (storeC P n k σq).realB = true := by
  refine storeC_realB P n k σq (.inl hrm) ?_ hd
  rw [hrc]
  rcases hn with rfl | rfl
  · exact twConjN_mono twConjN_halfEven_64 hL
  · exact twConjN_mono twConjN_halfEven_96 hL

/--
info: 'FalconPrecision.Exec.RMode.rdiv_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RMode.rdiv_neg

/--
info: 'FalconPrecision.Exec.expandC_realB' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms expandC_realB

/--
info: 'FalconPrecision.Exec.storeC_realB' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms storeC_realB

/--
info: 'twConjN_halfEven_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twConjN_halfEven_64

/--
info: 'twConjN_halfEven_96' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twConjN_halfEven_96

/--
info: 'storeC_realB_halfEven' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms storeC_realB_halfEven
