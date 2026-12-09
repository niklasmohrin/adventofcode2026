import Mathlib.Data.Fin.Basic
import Mathlib.Data.Vector.Defs

import Aoc.Utils
open Aoc.Utils (Grid parse_grid)

def count_squares (g : Grid h w Bool) (spans_square : (Fin w × Fin h) → (Fin w × Fin h) → Bool) : Nat :=
  let support := ((List.finRange h).flatMap fun y ↦ (List.finRange w).filterMap fun x ↦ if g y x then some (x, y) else none)
  (support.map (fun c₁ ↦ support.countP (fun c₂ ↦ spans_square c₁ c₂))).sum

def solve₁ (s : String) : Option Nat := do
  let ⟨_, _, g⟩ ← parse_grid s (· == '#')
  -- Points are ends of diagonal
  count_squares g fun (x₁, y₁) (x₂, y₂) ↦ x₁ < x₂ ∧ y₁ < y₂ ∧ (x₂ - x₁ : Nat) = y₂ - y₁ ∧ g y₁ x₁ ∧ g y₁ x₂ ∧ g y₂ x₁ ∧ g y₂ x₂

def solve₂ (s : String) : Option Nat := do
  let ⟨h, w, g⟩ ← parse_grid s (· == '#')
  -- Points are ends of side that, in clockwise direction, points to rightmost vertex
  -- (with tie braking towards vertical side, if square is axis-aligned)
  count_squares g fun (x₁, y₁) (x₂, y₂) ↦ x₁ ≤ x₂ ∧ y₁ < y₂ ∧ (
    let dx : Int := x₂ - x₁
    let dy : Int := y₂ - y₁

    let p₁ := #v[(x₁ : Int), y₁]
    let p₂ := p₁ + #v[dx, dy]
    let p₃ := p₂ + #v[-dy, dx]
    let p₄ := p₃ + #v[-dx, -dy]

    [p₁, p₂, p₃, p₄].all (fun p ↦ (do
      let x ← (← p[0].toNat?).toFin? w
      let y ← (← p[1].toNat?).toFin? h
      g y x
    ).getD false)
  )

section part1_examples

example : solve₁ "
#...#
.....
.....
.....
#...#
" = some 1 := by native_decide

example : solve₁ "
.#..#
.....
.....
.#..#
.....
" = some 1 := by native_decide

example : solve₁ "
.....
.....
.##..
.##..
.....
" = some 1 := by native_decide

example : solve₁ "
#.###
.##.#
##.##
.#.#.
.##.#
" = some 1 := by native_decide

example : solve₁ "
#..#
.##.
.##.
#..#
" = some 2 := by native_decide

example : solve₁ "
#...#
.....
..#.#
.....
#.#.#
" = some 2 := by native_decide

example : solve₁ "
#...#..
.......
..#...#
.......
#...#..
.......
..#...#
" = some 2 := by native_decide

example : solve₁ "
.##..
.##.#
.....
#.##.
..##.
" = some 2 := by native_decide

example : solve₁ "
#.#.#
.....
#.#.#
.....
#.#.#
" = some 5 := by native_decide

example : solve₁ "
#####
#####
#####
#####
#####
" = some 30 := by native_decide

end part1_examples

section part2_examples

example : solve₂ "
#...#
.....
.....
.....
#...#
" = some 1 := by native_decide

example : solve₂ "
.#...
....#
.....
#....
...#.
" = some 1 := by native_decide

example : solve₂ "
..#..
.....
#...#
.....
..#..
" = some 1 := by native_decide

example : solve₂ "
....#..
.......
#......
.......
......#
.......
..#....
" = some 1 := by native_decide

example : solve₂ "
#..#..#
.......
.......
#..#..#
.......
.......
#..#..#
" = some 6 := by native_decide

example : solve₂ "
..#....
....#..
.#....#
...#...
#....#.
..#....
....#..
" = some 6 := by native_decide

example : solve₂ "
#.###
.##.#
##.##
.#.#.
.##.#
" = some 5 := by native_decide

example : solve₂ "
#######
#######
#######
#######
#######
#######
#######
" = some 196 := by native_decide

end part2_examples

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  IO.println (solve₁ input)
  IO.println (solve₂ input)
