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

def extend_lazy (s : Array α) (length : Nat) : Option ((n : Nat) × (Fin n → Option α)):= do
  let extend_once {n : Nat} (r : Nat) (f : Fin n → Option α) (i : Fin (n + r)) : Option α :=
    if h : i < n then f ⟨i, h⟩ else
      let i' := r - 1 + (n + r - 1) - i
      i'.toFin? n >>= f
      -- f ⟨i - n + (r - 1), by calc
      --   i - n + (r - 1) < (n + r) - n + (r - 1) := by simp_all only [not_lt, add_tsub_cancel_left, add_lt_add_iff_right]; rw [Nat.sub_lt_iff_lt_add' h]; exact i.prop
      --   _ = 2 * r - 1 := by simp_all only [not_lt, add_tsub_cancel_left]; exact Nat.self_add_sub_one r
      --   _ ≤ n := hr.2
      -- ⟩

  let mut nf : Sigma (Fin · → Option α) := ⟨s.size, (some <| s.toVector.get ·)⟩
  let mut round := 1
  while nf.1 < length do
    nf := ⟨_, extend_once round nf.2⟩
    round := round + 1
  some nf


def solve (s : String) (offset : Nat) : Option String := do
  let (seed, start, length) ← parse s
  let start := start + offset
  let ⟨n, s'⟩ ← extend_lazy seed.chars.toArray (start + length)
  (← (← (List.range' (start - 1) length |>.mapM (·.toFin? n))) |>.mapM s') |> String.ofList

example : solve "
Seed: abcde
Password start: 60
Password length: 8
" 0 = some "dceacbed" := by native_decide

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  IO.println (solve input 0)
  IO.println (solve input 100000000000000)
