module

public import NativeFields
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Thms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Kernel evaluation of the statements returned by the two readers

The replay supplies the selected target and the literal fields in
NativeFields. The source link is arbitrary. A matching expression
certificate connects an observation to its named source assertion.
-/

namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open scoped Shallow
open Core NativeFields
variable {D : TypeModel} {ss : Elaboration.Sources} (d : Standard.Linked target ss)
  {k : Elaboration.Key} (q : Shallow.NamedClaim d.development k) {xs : Fields}
set_option maxRecDepth 16384

private def isa := target == .isabelle

namespace Boolean

private theorem values : booleans.map ((table isa).truth? (@Library.Boolean.model D)) =
    List.replicate 22 (some true) := by lem_rfl

public theorem checked_claim (hit : xs ∈ booleans) (accepted : ((reader d).observe? q xs).isSome) : q.Holds :=
  (reader d).holds_of_batch q hit accepted values

end Boolean

namespace Order
open ToIsabelle.Basic.Order
variable (e : X D ≃ carrier.{0}.val)

private noncomputable def results : List Bool :=
  let test := fun x l m g => caseOrdering l m g (e (e.symm (ULift.up x)))
  let patterns := [test .lt true true false, test .eq true true false, test .gt false false true]
  [test .lt true false false, test .eq false true false, test .gt false false true] ++ patterns ++ patterns

private theorem kernel : ordering.map ((table isa).truth? (model e)) = (results e).map some := by lem_rfl
private theorem values : ordering.map ((table isa).truth? (model e)) = List.replicate 9 (some true) := by
  rw [kernel]
  simp only [results, e.apply_symm_apply]
  rfl

public theorem checked_claim (L : Inputs d.development.world)
    (hit : xs ∈ ordering) (accepted : ((reader d L).observe? q xs).isSome) : q.Holds :=
  (reader d L).holds_of_batch q hit accepted (values L.view)

end Order

namespace Options
variable (e : X D ≃ Option Bool)
private noncomputable def results : List Bool :=
  let n := e.symm none
  let j := fun x => e.symm (some x)
  let eq := fun x y => e x == e y
  let isJust := fun x => if isa then !(eq x n) else (e x).isSome
  let isNothing := fun x => if isa then eq x n else (e x).isNone
  let test := fun d f x (b : Bool) => (e x).elim d f == b
  let map := fun x => e.symm ((e x).map Bool.not)
  let bind := fun x f => e.symm ((e x).bind (e ∘ f))
  let three := fun f => [eq (f n) n, eq (f (j true)) (j false), eq (f (j false)) (j true)]
  [eq n n, !(eq (j true) n), !(eq (j false) (j true)), eq (j false) (j false),
   test true Bool.not n true, test false Bool.not n false,
   test true Bool.not (j true) false, test true Bool.not (j false) true,
   isJust (j true), !(isJust n), !(isNothing (j true)), isNothing n,
   test true id n true, test false id n false, test true id (j true) true, test true id (j false) false] ++
    three map ++ three (fun x => bind x (fun b => j (!b))) ++ [eq (bind (j false) (fun _ => n)) n]

private theorem kernel : options.map ((table isa).truth? (model e)) = (results e).map some := by lem_rfl
private theorem values : options.map ((table isa).truth? (model e)) = List.replicate 23 (some true) := by
  rw [kernel]
  simp only [results, e.apply_symm_apply, Function.comp_def]
  rfl

public theorem checked_claim (L : Inputs d.development.world)
    (hit : xs ∈ options) (accepted : ((reader d L).observe? q xs).isSome) : q.Holds :=
  (reader d L).holds_of_batch q hit accepted (values L.view)

/-- Check the slice of the actual maybe_3 kernel term. The unused
map, bind and tag tests require no branch equations. -/
private theorem maybe_slice (v : Instances D fragment) :
    (options[6]?.bind fun xs => (read (table isa) (xs.take 4) .bool xs).map fun term =>
      let s := Equation.slice Ground.symbolEq (steps e v isa) (Lem.ToHOL.refs term)
      (xs[3]?, s.1, s.2)) =
    some (some "maybe_3", [ref .absent, ref .present, ref .equiv] ++
      (if isa then [ref .neg, ref .present] else [ref .present, ref .neg]),
      [if isa then lastStep e v else firstStep e v]) := by lem_rfl

end Options

run_elab do
  for decl in [``Boolean.checked_claim, ``Order.checked_claim, ``Options.checked_claim, ``Options.maybe_slice] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax}"

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
