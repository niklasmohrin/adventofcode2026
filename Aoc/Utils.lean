module

public import Std.Data.HashMap
public import Mathlib.Data.Fin.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

public def Nat.toFin? (i n : Nat) : Option (Fin n) :=
  if h : i < n then some ⟨i, h⟩ else none

public def List.replaceAll [BEq α] (l : List α) (a b : α) : List α :=
  l.map fun e => if e == a then b else e

namespace Aoc.Utils

public def count [BEq α] [Hashable α] : List α → Std.HashMap α Nat :=
  let rec helper (m : Std.HashMap α Nat)
    | [] => m
    | x :: rest => helper (m.insert x (1 + m.getD x 0)) rest
  helper ∅

public abbrev Grid (h w : Nat) := Matrix (Fin h) (Fin w) Bool

public def parse_grid (s : String) : Option ((h : Nat) × (w : Nat) × Grid h w) :=
  let lines := s.trimAscii.lines.map (·.chars.toArray) |>.toArray
  let h := lines.size
  if _ : h = 0 then
    some ⟨0, 0, Matrix.of finZeroElim⟩
  else if hw : ∀ (y : Fin h), lines[y].size = lines[0].size then
    some ⟨h, lines[0].size, Matrix.of fun y x ↦ decide (lines[y][x]'(by rw[hw y]; exact x.prop) = '#')⟩
  else
    none
