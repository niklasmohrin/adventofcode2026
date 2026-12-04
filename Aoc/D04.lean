import Std.Data.HashSet

import Aoc.Utils
open Aoc.Utils (count)

def generates [BEq α] [Hashable α] (wildcard : α) (s : Fin n → α) (k : Fin n) : Bool :=
  n == 0 ∨ k.val > 0 ∧ (List.finRange k).all fun i =>
    let s_values := List.finRange n |>.filter (·.val.mod k == ↑i) |>.map s
    Std.HashSet.ofList s_values |>.erase wildcard |>.size ≤ 1

def generating_prefix_length (s : Array Char) : Nat :=
  List.finRange s.size |>.find? (generates '?' (s[·])) |>.map Fin.val |>.getD s.size

def solve₁ (s : String) : Nat :=
  s.trimAscii.lines.map (generating_prefix_length ·.chars.toArray) |>.toList.sum

example : solve₁ "rgbrgbrgbr" = 3 := by native_decide
example : solve₁ "?rv" = 2 := by native_decide
example : solve₁ "o??v???y" = 5 := by native_decide
example : solve₁ "??bg?v??" = 4 := by native_decide
example : solve₁ "??b?????" = 1 := by native_decide
example : solve₁ "???" = 1 := by native_decide

def solve₂ (s : String) : Nat :=
  generating_prefix_length (s.chars.filter (!Char.isWhitespace ·)).toArray

example : solve₂ "
rro??
?g
?g???
??r?????
??g?
??
yy?v?o
???v
b?g??
?y??v?or
????r?o
??
?????
?r??v?r
" = 16 := by native_decide

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  IO.println (solve₁ input)
  IO.println (solve₂ input)
