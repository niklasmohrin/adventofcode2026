import Std.Data.HashMap
import Std.Data.HashSet
import Mathlib.Data.List.Defs

import Aoc.Utils

open Std (HashMap HashSet)

def parse (s : String) : Option ((n : Nat) × (Vector (HashSet (Fin n)) n)) := do
  let mut adj : HashMap Nat (HashSet Nat) := ∅
  for line in s.trimAscii.lines do
    let [u, vs] := (line.split '-').toList
    | failure
    let u := (← u.toNat?) - 1
    let vs ← ((vs.split ',').mapM (·.toNat?)).map (· - 1) |>.toHashSet
    adj := adj.insertIfNew u ∅ |>.modify u fun a => a ∪ vs
    for v in vs do
      adj := adj.insertIfNew v ∅ |>.modify v fun a => a.insert u
  let n := (← adj.keys.max?) + 1
  some ⟨
    n,
    ← Vector.ofFnM fun u => adj.getD u ∅ |>.iter.mapM (·.toFin? n) |>.toHashSet,
  ⟩

def solve (s : String) (known_coordinates : Vector (Int × Int) 3) (coordinate_query : Nat) : Option (Nat × Int × Int) := do
  let ⟨n, g⟩ ← parse s
  let corners := List.finRange n |>.filter (g[·].size == 2)

  let follow_border (corner dir : Fin n) : Option (List (Fin n)) :=
    let rec helper (u v : Fin n) (seen : List (Fin n))
    | 0 => some seen
    | fuel + 1 => do
      if g[v].size == 2 then
        some seen
      else
        let w ← g[v].iter.find? (fun w => w != u && g[w].size <= 3)
        helper v w (w :: seen) fuel
    helper corner dir [dir, corner] n |>.map .reverse
  let find_coords (origin x1 : Fin n) := do
    let x_axis ← follow_border origin x1
    let y_axis ← follow_border origin (← g[origin].iter.find? (· ≠ x1))
    let axis_coords := (∅ : HashMap (Fin n) (Int × Int))
      |>.insertMany (x_axis.mapIdx fun i p => (p, ((i : Int), 0)))
      |>.insertMany (y_axis.mapIdx fun i p => (p, (0, (i : Int))))
    let rec bfs (boundary : HashSet (Fin n)) (coords : HashMap (Fin n) (Int × Int)) : Nat → _
    | 0 => coords
    | fuel + 1 =>
      if boundary.isEmpty then
        coords
      else
        let boundary' := (boundary.iter.flatMap fun u => ((g.get u).filter (!coords.contains ·)).iter).toHashSet
        let coords' :=  coords.insertMany (boundary'.iter.map fun u =>
          (u, ((g.get u).iter.filterMap coords.get?).fold
            (fun a b : Int × Int => (max a.1 b.1, max a.2 b.2)) (0, 0)))
        bfs boundary' coords' fuel
    let inner ← g[x1].iter.find? (g[·].size == 4)
    let coords := bfs {inner} axis_coords n
    some coords

  corners.iter.findSome? fun origin => g[origin].iter.findSome? fun x1 => do
    let coords ← find_coords origin x1
    let diffs ← known_coordinates.mapIdxM fun i p => do return p - (← coords.get? (← i.toFin? n))
    let diffs := diffs.toList.dedup
    let [d] := diffs | failure
    let sol₂ := (← coords.get? (← (coordinate_query - 1).toFin? n)) + d

    let side_length : Int := coords.size.sqrt + 1
    let sol₁ ← List.finRange n |>.find? (coords.get? · == some (side_length / 2, side_length / 2))

    (sol₁.val + 1, sol₂)

example : solve "
7-8
6-9,8
1-4,6
5-7,6,2
9-2,4
3-1
8-3
" ⟨#[(11, 20), (10, 22), (12, 20)], rfl⟩ 7 = some (6, 12, 22) := by native_decide

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  IO.println <| solve input ⟨#[(47, 30), (29, 59), (56, 35)], rfl⟩ 2026
