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

abbrev Grid (h w : Nat) := Matrix (Fin h) (Fin w) Bool

def parse_grid (s : String) : Option ((h : Nat) × (w : Nat) × Grid h w) :=
  let lines := s.trimAscii.lines.map (·.chars.toArray) |>.toArray
  let h := lines.size
  if _ : h = 0 then
    some ⟨0, 0, Matrix.of finZeroElim⟩
  else if hw : ∀ (y : Fin h), lines[y].size = lines[0].size then
    some ⟨h, lines[0].size, Matrix.of fun y x ↦ decide (lines[y][x]'(by rw[hw y]; exact x.prop) = '#')⟩
  else
    none
