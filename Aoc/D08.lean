import Aoc.Utils

def parse (s : String) : Option (String × Nat × Nat) := do
  let [seed, start, length] := s.trimAscii.lines.toList
  | failure
  (
    (← seed.dropPrefix? "Seed: ").toString,
    ← (← start.dropPrefix? "Password start: ").toNat?,
    ← (← length.dropPrefix? "Password length: ").toNat?,
  )

def extend (s : Array Char) (length : Nat) := do
  let mut s' := s
  let mut round := 1
  while s'.size < length do
    s' := s' ++ (s'.extract (round - 1) (round - 1 + round)).reverse
    round := round + 1
  some s'

def extend_lazy (s : Fin n → α) (hn : 2 ≤ n) (l r : Nat) (hr : r ≠ 0 ∧ 2 * r - 1 ≤ n) : Fin l → α :=
  if hl : l ≤ n then
    (s <| ·.castLE hl)
  else
    let s' (i : Fin (n + r)) :=
      if hi : i < n then
        s ⟨i, hi⟩
      else
        s ⟨r - 1 + (n + r - 1) - i, by grind⟩
    extend_lazy s' (Nat.le_add_right_of_le hn) l (r + 1) ⟨Nat.add_one_ne_zero r, by grind⟩

def solve (s : String) (offset : Nat) : Option String := do
  let (seed, start, length) ← parse s
  let start := start - 1 + offset
  let a := seed.chars.toArray
  if ha : 2 ≤ a.size then
    let s' := extend_lazy (a[·]) ha (start + length) 1 (by grind)
    List.finRange length |>.map (.natAdd start) |>.map s' |> String.ofList
  else
    none

example : solve "
Seed: abcde
Password start: 60
Password length: 8
" 0 = some "dceacbed" := by native_decide

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  IO.println (solve input 0)
  IO.println (solve input 100000000000000)
