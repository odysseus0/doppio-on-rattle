/-! `two.ndjson`, `imp.ndjson` and `addZero.ndjson` are exports of these theorems, with what they use of Lean's library
(Apache License 2.0). With Lean 4.37: `lean -o Example.olean Example.lean`, then
`LEAN_PATH=. leanexport Example -- two > two.ndjson`. `cut.ndjson` is the first 20,000 bytes of `two.ndjson`. -/
theorem two : 1 + 1 = 2 := rfl
theorem imp (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
theorem addZero (n : Nat) : 0 + n = n := by induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih
