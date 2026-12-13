import Std.Data.HashMap
import Batteries.Data.UnionFind
import Mathlib.Data.List.Defs
import Aoc.Utils

open Std (HashMap Queue)
open Batteries (UnionFind)
open Aoc.Utils (Grid parse_grid)

inductive Dir where
  | top
  | bot
  | left
  | right
  deriving DecidableEq

def Dir.list := [Dir.top, .bot, .left, .right]

def Dir.vec
  | Dir.top => (0, -1)
  | Dir.bot => (0, 1)
  | Dir.left => (-1, 0)
  | Dir.right => (1, 0)

def Dir.opp : Dir → Dir
  | .top => .bot
  | .bot => .top
  | .left => .right
  | .right => .left

inductive Cell where
  | blocked
  | tb
  | lr
  | rb
  | lb
  | tr
  | tl
  deriving Repr, DecidableEq

namespace Cell

def list := [blocked, tb, lr, rb, lb, tr, tl]

def print_time : Cell → Nat
  | blocked => 0
  | tb => 2
  | lr => 3
  | rb => 5
  | lb => 7
  | tr => 11
  | tl => 13

def dirs : Cell → List Dir
  | blocked => []
  | tb => [.top, .bot]
  | lr => [.left, .right]
  | rb => [.right, .bot]
  | lb => [.left, .bot]
  | tr => [.top, .right]
  | tl => [.top, .left]

def is_compatible (d : Dir) (c c' : Cell) := decide (d ∈ c.dirs ↔ d.opp ∈ c'.dirs)

end Cell

def Grid' := HashMap (Int × Int) Cell

inductive Error where
  | no_fuel
  | contradiction
  | disjoint

def candidates (g : Grid') (x y : Int) :=
  Cell.list.filter fun c => c != .blocked && Dir.list.all fun d =>
      g.get? ((x, y) + d.vec) |>.map (c.is_compatible d) |>.getD true

def check_forced (g : Grid') (x y : Int) : Except Error (Option Cell) := do
  if g.contains (x, y) then
    return none
  match candidates g x y with
  | [] => .error .contradiction
  | [c] => .ok c
  | _ => .ok none

def solve (s : String) : Option (Nat × Nat) := do
  let ⟨h, w, g⟩ ← parse_grid s fun c => match c with
    | '#' => some Cell.blocked
    | '|' => some .tb
    | '-' => some .lr
    | 'F' => some .rb
    | '7' => some .lb
    | 'L' => some .tr
    | 'J' => some .tl
    | _ => none

  let all_coords := List.finRange h |>.flatMap fun y => List.finRange w |>.map fun x => (x, y)
  let to_index := fun (x, y) => (y * w + x).toNat?.get!

  if h₀ : h == 0 || w == 0 then some 0 else
    have hh : 0 < h := by simp at h₀; omega
    have hw : 0 < w := by simp at h₀; omega

    let mut g : Grid' := .ofList <| all_coords.filterMap fun (x, y) => (g y x).map ((x, y), ·)
    g := g.insertMany <| List.range h |>.flatMap fun y => [((-1, ↑y), .blocked), ((↑w, ↑y), .blocked)]
    g := g.insertMany <| List.range w |>.flatMap fun x => [((↑x, -1), .blocked), ((↑x, ↑h), .blocked)]
    let target_size := h * w + (2 * h) + (2 * w)

    let set_cell (g : Grid') (coord : Int × Int) (c : Cell) (uf : UnionFind) :=
        let uf := c.dirs.foldl (fun uf d =>
              let neigh := (coord + d.vec)
              if g.contains neigh then
                uf.union! (to_index coord) (to_index neigh)
              else
                uf
            ) uf
        let g := g.insert coord c
        (g, uf)

    let rec deduce_forced (g : Grid') (uf : UnionFind) (q : Queue (Int × Int))
    | 0 => Except.error Error.no_fuel
    | fuel + 1 => do
      if let some ((x, y), q') := q.dequeue? then
        if let some c := (← check_forced g x y) then
          let (uf, comps) := c.dirs.foldl (fun (uf, comps) d =>
            let (uf, comp) := uf.findD (to_index ((x, y) + d.vec))
            (uf, comp :: comps)
          ) (uf, [])
          if comps.dedup.length == 1 && g.size + 1 < target_size then
            .error .disjoint
          else
            let (g, uf) := set_cell g (x, y) c uf
            deduce_forced g uf (q'.enqueueAll <| Dir.list.map ((x, y) + ·.vec)) fuel
        else
          deduce_forced g uf q' fuel
      else
        Except.ok (g, uf)

    let queue : Queue (Int × Int) := Queue.empty.enqueueAll <| all_coords.map fun (x, y) => (↑x, ↑y)
    let mut uf := (h * w).repeat .push UnionFind.empty
    uf := g.iter.fold (fun uf (coords, c) => c.dirs.foldl (fun uf d =>
      let neigh := coords + d.vec
      if g.contains neigh then
        uf.union! (to_index coords) (to_index neigh)
      else
        uf
    ) uf) uf
    (g, uf) ← Except.toOption <| deduce_forced g uf queue (h * w * h * w)

    let print_times g : List Nat := all_coords.filterMap fun (x, y) =>
      g.get? (↑x, ↑y) |>.map (fun c => (1 + x * 1000 + y) * c.print_time)
    let s₁ := (print_times g).sum

    let rec deduce_guessed (g : Grid') (uf : UnionFind)
    | 0 => Except.error Error.no_fuel
    | fuel + 1 => do
      let queue : Queue (Int × Int) := Queue.empty.enqueueAll <| all_coords.map fun (x, y) => (↑x, ↑y)
      let (g, uf) ← deduce_forced g uf queue ((h * w)^2)

      if let some (x, y) := all_coords.find? (fun ((x, y) : Fin w × Fin h) => !g.contains (↑x, ↑y)) then
        -- Branch on the cell
        let res ← candidates g x y |>.findSomeM? fun c => do
          let (g, uf) := set_cell g (x, y) c uf
          let q : Queue (Int × Int) := Queue.empty.enqueueAll <| Dir.list.map fun (d : Dir) => ((↑x : Int), (↑y : Int)) + d.vec
          let res := deduce_guessed g uf fuel
          match res with
          | .ok (g, uf) => .ok (some (g, uf))
          | .error .no_fuel => .error Error.no_fuel
          | .error .disjoint | .error .contradiction => .ok none
        res.elim (.error .contradiction) .ok
      else
        .ok (g, uf)

    (g, uf) ← Except.toOption <| deduce_guessed g uf ((h * w)^3)
    let s₂ := (print_times g).sum

    some (s₁, s₂)

example : solve "
F-7
|#|
L-J
" = some (50104, 50104) := by native_decide

example : solve "
...#..
......
F...F.
L..7..
......
...#..
" = some (290521, 662985) := by native_decide

example : solve "
..........
.|.F..|...
..|....-..
...L.F-..J
L...#...-.
.....-...|
..7#L..|..
|.........
..||..-.-.
..........
" = some (1853455, 2663193) := by native_decide

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  IO.println (solve input)
