import Std.Data.HashMap

namespace Aoc.Utils

def count [BEq α] [Hashable α] : List α → Std.HashMap α Nat :=
  let rec helper (m : Std.HashMap α Nat)
    | [] => m
    | x :: rest => helper (m.insert x (1 + m.getD x 0)) rest
  helper ∅
