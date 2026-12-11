module

import Silmaril.Logic.Lem.Recursion.NatMatch.Examples
meta import Silmaril.Logic.Lem.Recursion.NatMatch.Examples
import Silmaril.Logic.Lem.Recursion.NatMatch.Retained
meta import Silmaril.Logic.Lem.Recursion.NatMatch.Retained
meta import Lean.Util.CollectAxioms

/-! # Standard links, scoped operators and negative checks for both selections -/

namespace Silmaril.Logic.Lem.Recursion.NatMatch.Tests
open Core

private def text {ss} (_ : Shallow.Parsed ss) : String := (ss.headD ("", "")).2

private def num :=
  let body := text Examples.Power.files
  let body := body.replace "let (/) = natDiv"
    "class (NumDivision 'a) val (/) : 'a -> 'a -> 'a end
instance (NumDivision nat) let (/) = natDiv end"
  body.replace "let (mod) = natMod"
    "class (NumRemainder 'a) val (mod) : 'a -> 'a -> 'a end
instance (NumRemainder nat) let (mod) = natMod end"

private def lists := text Examples.Replicate.files

private def probe (t : Surface.Target) (src : String) : Option (List Nat) := do
  let .ok d := Standard.linkSources t [("num.lem", src), ("list.lem", lists)] | none
  let p ← Shallow.value? d.development ["Num", "gen_pow_aux"] ⟨1, Kind.square.type⟩
  let r ← Shallow.value? d.development ["List", "replicate"] ⟨1, Kind.repeat.type⟩
  let pow : (Nat → Nat → Nat) → Nat → Nat → Nat → Nat := p.apply (fun _ => ⟨Nat, 0⟩)
  let copies : Nat → Bool → List Bool := r.apply (fun _ => ⟨Bool, false⟩)
  guard (copies 0 true == [] && copies 3 false == [false, false, false])
  let ex := d.development.files.extension
  let q ← retained? ["Num","gen_pow_aux"] .square ex
  let _ ← retained? ["List","replicate"] .repeat ex
  guard ((retained? ["Num","gen_pow_aux"] .repeat ex).isNone &&
    (retained? ["List","gen_pow_aux"] .square ex).isNone)
  let test := fun (f : (Nat → Nat → Nat) → Nat → Nat → Nat → Nat) =>
    (List.range 6).map (f (fun a b => 10 * a + b) 1 2)
  let _ := d.development.world.types
  let observed := test (q.program.value d.development.world.runtime (fun _ => ⟨Nat,0⟩))
  guard (test pow == observed)
  return observed

-- Order and parenthesization matter. The changed remainder is safe
-- for descent, but must affect the actual recursive call.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  probe t num == some [1, 12, 32, 142, 252, 362] &&
    (probe t (num.replace "let (mod) = natMod" "let (mod) = natDiv")).map (·.take 3) == some [1, 12, 142]

private def fails (t : Surface.Target) (file src msg : String) : Bool :=
  match Standard.linkSources t [(file, src)] with
  | .ok _ => false
  | .error e => e.message.contains msg

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let bad := "cannot certify"
  [("let (/) = natDiv", "let (/) = natMod"), ("e / 2", "e / 1"), ("e / 2", "e / 0"),
   ("e / 2", "e' / 2"), ("(mul b b) e''", "(mul b b) e"), ("(mul b b)", "(mul b a)"),
   ("else mul a b", "else mul b a"), ("1 -> mul a b", "1 -> mul b a")].all
    (fun (x, y) => fails t "num.lem" (num.replace x y) bad) &&
  fails t "num.lem" (num.replace "e' + 2" "e' + 1") "disjoint" &&
  fails t "list.lem" (lists.replace "n' + 1" "n' + 2") "disjoint" &&
  fails t "list.lem" (lists.replace "replicate n' x" "replicate n x") bad &&
  fails t "list.lem" (lists.replace "0 -> []" "0 -> [x]") bad &&
  fails t "other.lem" (lists.replace "val replicate" "let (::) x xs = xs\nval replicate") bad

run_elab do
  for n in [``Origin.install_eq, ``Origin.retained, ``Program.value_map, ``Installed.map,
      ``installedAt, ``retained?, ``Installed.replicate] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Silmaril.Logic.Lem.Recursion.NatMatch.Tests
