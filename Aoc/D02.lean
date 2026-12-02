import Aoc.Utils
open Aoc.Utils (count)

inductive Color where
  | red
  | orange
  | yellow
  | green
  | blue
  | violet
  deriving Ord, DecidableEq, Hashable

def Color.order : Array Color := #[.red, .orange, .yellow, .green, .blue, .violet]
def Color.index := Color.order.idxOf
def Color.count := Color.order.size

def Color.from_char : Char → Option Color
  | 'r' => some .red
  | 'o' => some .orange
  | 'y' => some .yellow
  | 'g' => some .green
  | 'b' => some .blue
  | 'v' => some .violet
  | _ => none

def Color.steps_to (c₁ c₂ : Color) : Nat :=
  ((Color.count + c₂.index - (c₁.index + 1)).mod Color.count) + 1

def total_distance (program : List Color) : Nat :=
  program.foldl (fun (cur, acc) c ↦ (c, acc + cur.steps_to c)) (.red, 0) |>.snd

def solve₁ (s : String) : Option Nat := do
  let parsed ← s.trimAscii.copy.toList.mapM Color.from_char
  total_distance parsed

example : solve₁ "roygbv" = some 11 := by native_decide
example : solve₁ "vbgyor" = some 30 := by native_decide
example : solve₁ "vvvvvv" = some 35 := by native_decide

theorem List.erase_length_lt_of_mem [BEq α] [LawfulBEq α] (l : List α) (he : e ∈ l) : (l.erase e).length < l.length := by
  rw[length_erase_of_mem he]
  apply Nat.sub_one_lt
  rw[Nat.ne_zero_iff_zero_lt]
  exact length_pos_of_mem he

def best_permutation_distance (program : List Color) : Nat :=
  let count := count program
  let rec helper cur (remaining : List Color) acc :=
    if h : remaining = [] then
      acc
    else
      let next := remaining.maxOn cur.steps_to h
      have := remaining.erase_length_lt_of_mem (e := next) List.maxOn_mem
      helper next (remaining.erase next) <| acc + cur.steps_to next + (Color.count * (count.getD next 0  - 1))
  termination_by remaining.length
  helper Color.red count.keys 0

def solve₂ (s : String) : Option Nat := do
  let parsed ← s.trimAscii.copy.toList.mapM Color.from_char
  best_permutation_distance parsed

example : solve₂ "rybryb" = some 32 := by native_decide
example : solve₂ "vrvbvg" = some 33 := by native_decide
example : solve₂ "groovyyoyo" = some 55 := by native_decide
example : solve₂ "roygbvroygbvroygbv" = some 103 := by native_decide

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  IO.println (solve₁ input)
  IO.println (solve₂ input)
