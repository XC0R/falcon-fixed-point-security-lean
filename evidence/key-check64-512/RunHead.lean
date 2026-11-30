/-! Extended key check at Falcon-512 (run file fragment, not part of the package): the round-3 KAT
keys `lo ≤ i < hi` through `check64Fast512 Q64.Θ1024 P 32` (= `check64_512`,
`check64Fast512_eq`) at `P = ⟨halfEven, halfEven, direct, plain⟩`, and its parts on the same key
expansion (`acceptBG 8 σ512q falcon512S 1024 sqLo512 sqHi512 Q64.Θ1024 (keyDAG 8 σ512q P 32 k)`):
the conjuncts `k0`, `kd` (leaf ratio), `kmu` (µ) and `kr` (remainder), `S↑`, `γ*↑·S↑`, `s²`, `R↑`,
`(1 + s)²·R↑`, the leaf-ratio maximum (log₂) and the wall time of the check. `#eval` only. -/

open FalconPrecision.Exec FalconPrecision.Exec.Round3

def log2Q (x : ℚ) : Float :=
  if x ≤ 0 then -1000 else
  let a := x.num.natAbs
  let b := x.den
  let sa := a.log2 - 52
  let sb := b.log2 - 52
  Float.log2 (a >>> sa).toFloat + sa.toFloat - Float.log2 (b >>> sb).toFloat - sb.toFloat

def runKeys (lo hi : ℕ) : IO Unit := do
  let Θ := FalconPrecision.Q64.Θ1024
  let P : XChoices := ⟨.halfEven, .halfEven, .direct, .plain⟩
  for i in [lo:hi] do
    match (ofHex katSk[i]!).bind (decodeKey · 9) with
    | none => IO.println s!"key={i} decode=0"
    | some k =>
      let t0 ← IO.monoMsNow
      let v ← IO.lazyPure fun _ => check64Fast512 Θ P 32 k
      let t1 ← IO.monoMsNow
      let D := keyDAG 8 σ512q P 32 k
      let S := sUp D
      let R := rUpG 8 σ512q falcon512S 1024 sqLo512 sqHi512 Θ D
      IO.println (s!"key={i} check64_512={v} " ++
        s!"parts={acceptBG 8 σ512q falcon512S 1024 sqLo512 sqHi512 Θ D} k0={k0B Θ} " ++
        s!"kd={kdB Θ D} kmu={kmuB Θ D} kr={krBG 8 σ512q falcon512S 1024 sqLo512 sqHi512 Θ D} " ++
        s!"S={log2Q S} gS={log2Q (gammaUp Θ * S)} s2={log2Q (Θ.s ^ 2)} R={log2Q R} " ++
        s!"BL={log2Q ((1 + Θ.s) ^ 2 * R)} leaf={log2Q D.leaf.2} ms={t1 - t0}")
