import Std.Data.HashSet
import Mathlib.Data.Nat.Digits.Defs
import Aoc.Utils

inductive Button where
  | push (a : Nat)
  | mul (a : Nat)
  | div (a : Nat)
  | replace (a b : Nat)
  | octal
  | backspace
  deriving Repr

namespace Button

def parse (s : String.Slice) : Option Button := do
  let s ← s.dropPrefix? '['
  let s ← s.dropSuffix? ']'
  if let some d := s.toNat? then
    some <| .push d
  else if let some rest := s.dropPrefix? '*' then
    some <| .mul (← rest.toNat?)
  else if let some rest := s.dropPrefix? '/' then
    some <| .div (← rest.toNat?)
  else if let #[s₁, s₂] := (s.split "->").toArray then
    some <| .replace (← s₁.toNat?) (← s₂.toNat?)
  else if s == "oct" then
    some .octal
  else if s == "bksp" then
    some .backspace
  else
    none

def apply (b : Button) (n : Nat) : Nat := match b with
  | .push a => n * 10 + a
  | .mul a => n * a
  | .div a => n / a
  | .replace a b => (if n == 0 then [0] else Nat.digits 10 n) |>.replaceAll a b |> Nat.ofDigits 10
  | .octal => Nat.digits 8 n |> Nat.ofDigits 10
  | .backspace => n / 10

end Button

def solve (s : String) : Option (Nat × Nat) := do
  let buttons ← ((s.trimAscii.split ' ').mapM Button.parse).toList

  let step (reachable : Std.HashSet Nat) := Std.HashSet.ofList <| buttons.flatMap fun b => (reachable.iter.map b.apply).toList
  let bfs (starts : Std.HashSet Nat) n := Nat.repeat (fun s => s.union (step s)) n starts

  let step' (reachable : Std.HashSet Nat) := step reachable |>.filter (· < 10000)
  let rec bfs' (starts : Std.HashSet Nat)
    | 0 => starts
    | n + 1 =>
      let next := step' starts
      if (next.diff starts).isEmpty then
        starts
      else
        bfs' (starts.union next) n

  (
    bfs {0} 3 |>.toList.sum,
    bfs' {0} 10000 |>.toList.sum,
  )

example : solve "[9] [*9] [/2] [1->9] [oct] [bksp]" = some (4268, 35332647) := by native_decide
example : solve "[1]" = some (0 + 1 + 11 + 111, 0 + 1 + 11 + 111 + 1111) := by native_decide
example : solve "[0->1]" = some (0 + 1, 0 + 1) := by native_decide

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  IO.println (solve input)
