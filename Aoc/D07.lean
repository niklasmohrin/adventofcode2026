import Std.Data.HashMap
import Std.Data.HashSet

import Mathlib.Algebra.Notation.Prod
import Mathlib.Data.List.Defs

import Aoc.Utils

open Std (HashMap HashSet)

abbrev Vec := Int × Int

inductive Instruction where
  | is_at (p : Vec)
  | is_from (d : Vec) (e : String)
  | is_between (e₁ e₂ : String)
  deriving Repr

section not_good_enough

namespace Instruction

partial def resolve (name : String) (ins : HashMap String Instruction) : Option (Vec × HashMap String Instruction) := do
  match (← ins.get? name) with
  | .is_at p => some (p, ins)
  | .is_from d e =>
    let (ep, ins) ← Instruction.resolve e ins
    let p := ep + d
    some (p, ins.insert name (.is_at p))
  | .is_between e₁ e₂ =>
    let (p₁, ins) ← Instruction.resolve e₁ ins
    let (p₂, ins) ← Instruction.resolve e₂ ins
    let p := (p₁ + p₂).map (· / 2) (· / 2)
    some (p, ins.insert name (.is_at p))

def parse (s : String) : Option (List (String × Instruction)) :=
  let parse_vec v : Option Vec := do
    let [x, y] := (v.split ',').toList
    | failure
    some (← (x.dropPrefix '+').toInt?, ← (y.dropPrefix '+').toInt?)

  Std.IterM.toList <| s.trimAscii.lines.mapM fun line => do match (line.split ' ').toStringList with
  | [name, "is", "at", p] => (name, Instruction.is_at (← parse_vec p))
  | [name, "is", d, "from", e] => (name, Instruction.is_from (← parse_vec d) e)
  | [name, "is", "between", e₁, "and", e₂] => (name, Instruction.is_between e₁ e₂)
  | _ => none

def learn (ins : List (String × Instruction)) (known : HashMap String Vec) : Option (String × Vec) :=
  ins.iter.findSome? fun (name, ins) => match ins with
  | is_at p => if !known.contains name then some (name, p) else none
  | is_from d e => match (known.get? name, known.get? e) with
   | (none, some v) => some (name, v + d)
   | (some v, none) => some (e, v - d)
   | _ => none
  | is_between e₁ e₂ => match (known.get? name, known.get? e₁, known.get? e₂) with
    | (some v₀, some v₁, none) => some (e₂, v₀ + (v₀ - v₁))
    | (some v₀, none, some v₂) => some (e₁, v₀ + (v₀ - v₂))
    | (none, some v₁, some v₂) => some (name, (v₁ + v₂).map (· / 2) (· / 2))
    | _ => none

end Instruction

open Instruction in
def solve₁ (s query : String) : Option Vec := do
  let ins ← parse s
  let (s₁, _) ← resolve query (.ofList ins)
  s₁

example : solve₁ "
A is at 10606,13707
B is +17,-161 from A
C is -91,+60 from D
E is at 10379,13888
G is +0,-0 from H
SHOVEL is between F and C
F is at 9960,13817
D is between E and B
" "SHOVEL" = some (10185, 13797) := by native_decide

open Instruction in
def solve₂ (s query : String) : Option Vec := do
  let ins ← parse s

  let mut known : HashMap String Vec := ∅
  while let some (name, val) := learn ins known do
    known := known.insert name val

  known.get? query

example : solve₂ "
A is at 0,0
B is at 1,1
B is between A and C
" "C" = some (2, 2) := by native_decide

end not_good_enough

open Aoc.Utils.Gauss in
def solve₃ (s query : String) : Option (Rat × Rat) := do
  let ins ← Instruction.parse s
  let names := List.dedup <| ins.flatMap fun (name, i) => match i with
  | .is_at _ => [name]
  | .is_from _ e => [name, e]
  | .is_between e₁ e₂ => [name, e₁, e₂]
  let var := HashMap.ofList <| names.mapIdx fun i name => (name, i)
  let n := var.size

  let system : List (Equation (2 * n)) := ins.flatMap fun (name, i) => match i with
  | .is_at p => [
    (Vector.ofFn (if · == 0 + 2 * var.get! name then 1 else 0), p.1),
    (Vector.ofFn (if · == 1 + 2 * var.get! name then 1 else 0), p.2),
  ]
  | .is_from d e => [
    (Vector.ofFn fun i => if i == 0 + 2 * var.get! name then 1 else if i == 0 + 2 * var.get! e then -1 else 0, d.1),
    (Vector.ofFn fun i => if i == 1 + 2 * var.get! name then 1 else if i == 1 + 2 * var.get! e then -1 else 0, d.2),
  ]
  | .is_between e₁ e₂ => [
    (Vector.ofFn fun i => if i == 0 + 2 * var.get! name then -2 else if i == 0 + 2 * var.get! e₁ ∨ i == 0 + 2 * var.get! e₂ then 1 else 0, 0),
    (Vector.ofFn fun i => if i == 1 + 2 * var.get! name then -2 else if i == 1 + 2 * var.get! e₁ ∨ i == 1 + 2 * var.get! e₂ then 1 else 0, 0),
  ]

  let sol ← gaussian_elimination system.toArray
  some (sol[2 * (var.get! query)]!, sol[1 + 2 * (var.get! query)]!)

example : solve₃ "
A is at 0,0
B is between A and C
B is 10,20 from A
" "C" = some (20, 40) := by native_decide

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  IO.println (solve₁ input "SHOVEL")
  IO.println (solve₃ input "X")
