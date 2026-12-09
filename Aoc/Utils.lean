import Std.Data.HashMap
import Mathlib.Data.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

def Nat.toFin? (i n : Nat) : Option (Fin n) :=
  if h : i < n then some ⟨i, h⟩ else none

def List.replaceAll [BEq α] (l : List α) (a b : α) : List α :=
  l.map fun e => if e == a then b else e

namespace Aoc.Utils

def count [BEq α] [Hashable α] : List α → Std.HashMap α Nat :=
  let rec helper (m : Std.HashMap α Nat)
    | [] => m
    | x :: rest => helper (m.insert x (1 + m.getD x 0)) rest
  helper ∅

abbrev Grid (h w : Nat) α := Matrix (Fin h) (Fin w) α

def parse_grid (s : String) (f : Char → α) : Option ((h : Nat) × (w : Nat) × Grid h w α) :=
  let lines := s.trimAscii.lines.map (·.chars.toArray) |>.toArray
  let h := lines.size
  if _ : h = 0 then
    some ⟨0, 0, Matrix.of finZeroElim⟩
  else if hw : ∀ (y : Fin h), lines[y].size = lines[0].size then
    some ⟨h, lines[0].size, Matrix.of fun y x ↦ f (lines[y][x]'(by rw[hw y]; exact x.prop))⟩
  else
    none

namespace Gauss

abbrev Equation (n : Nat) := Vector Rat n × Rat

namespace Equation

def pop (e : Equation n) : Equation (n - 1) := (e.1.pop, e.2)

def reduce (h : n ≠ 0) (p q : Equation n) : Equation (n - 1) := (q - ((q.1[n-1] / p.1[n-1]) • p)).pop

def solve_last (h : n ≠ 0) (e : Equation n) (s : Fin (n - 1) → Rat) : Rat := (e.2 - (List.finRange (n - 1) |>.map fun i => e.1[i] * s i).sum) / e.1[n-1]

end Equation

def gaussian_elimination (system : Array (Equation n)) : Option (Vector Rat n) := do
  if h : n = 0 then
    if system.all (·.2 == 0) then
      some 0
    else
      none
  else
    if let some eq := system.find? (·.1[n-1] ≠ 0) then
      let s ← gaussian_elimination <| system.map (eq.reduce h) |>.filter (· ≠ 0)
      let sn := eq.solve_last h s.get
      some <| (s.push sn).cast <| Nat.succ_pred_eq_of_ne_zero h
    else
      let s ← gaussian_elimination (system.map .pop)
      some <| (s.push 0).cast <| Nat.succ_pred_eq_of_ne_zero h

example : gaussian_elimination #[
  (#v[2, 1, -1], 8),
  (#v[-3, -1, 2], -11),
  (#v[-2, 1, 2], -3),
] = some #v[2, 3, -1] := by native_decide

end Gauss
