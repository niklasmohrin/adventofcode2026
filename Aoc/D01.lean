import Std.Data.HashMap

def count [BEq α] [Hashable α] : List α → Std.HashMap α Nat :=
  let rec helper (m : Std.HashMap α Nat)
    | [] => m
    | x :: rest => helper (m.insert x (1 + m.getD x 0)) rest
  helper ∅

def solve (s : String) : Option (Nat × Nat) := do
  let a ← (s.trimAscii.lines.mapM String.Slice.toNat?).toList
  let c := count a
  let a' := c.iter.toArray.mergeSort (fun (_, v₁) (_, v₂) ↦ v₁ ≤ v₂)
  let top3 := ((a'.reverse.take 3).map Prod.fst).prod
  let bot3 := ((a'.take 3).map Prod.fst).prod
  (top3, bot3)

example : solve "57
57
55
57
76
78
57
45
43
78
43
76
43
78
57
45
57
76
43
43
76" = (186276, 193050) := by native_decide

def main : IO Unit := do
    let input ← (← IO.getStdin).readToEnd
    IO.println <| solve input
