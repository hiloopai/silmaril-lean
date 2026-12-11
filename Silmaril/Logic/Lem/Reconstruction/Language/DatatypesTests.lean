module

import Silmaril.Logic.Lem.Reconstruction.Language.DatatypesThms
import Silmaril.Logic.Lem.Reconstruction.Language.DatatypesRead
import Silmaril.Logic.Lem.Surface.Defs
meta import Silmaril.Logic.Lem.Surface.Defs
meta import Silmaril.Logic.Lem.Reconstruction.Language.DatatypesRead
import all Silmaril.Logic.Lem.Datatype.Source.Check
import all Silmaril.Logic.Lem.Datatype.Source.Types.Check

/-! # Forming a group that cannot have a pointed inductive model -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Datatypes.Tests
open Core Elaboration

private def scope : Scope := {path := ["Demo"], visible := Numeric.Source.initial, adapted := true}
private def name (x : String) : Surface.Name := ⟨default, x⟩

private def loop : Surface.TypeDef :=
  ⟨name "loop", [], none, .variant [(name "Loop", [⟨default, .app ⟨name "loop", []⟩ []⟩])]⟩

set_option maxRecDepth 20000 in
private def checked : Group {} scope [loop] :=
  (read? {} scope [loop]).get (by decide +kernel)

private def X : Instance [loop] 0 := ⟨⟨loop, .head _⟩, Fin.elim0, Fin.elim0⟩

example : checked.publish.values.lookup ["Demo", "Loop"] =
    some ⟨0, .arr (X.parent scope.path) (X.parent scope.path)⟩ := by
  change some ((checked.ctor X.d ⟨0, by decide +kernel⟩).binding.specialize Datatype.Adapter.anchor).scheme = _
  let b : Ty 0 := (checked.ctor X.d ⟨0, by decide +kernel⟩).binding.body.erase Datatype.Adapter.anchor
  have eq : b = (X.parent scope.path).arr (X.parent scope.path) := by unfold b; decide +kernel
  exact congrArg (fun t => some (⟨0, t⟩ : Scheme)) eq

private theorem named (E) (h : Datatype.Source.DeclaresAll scope.path (environment scope [loop]) [loop] E) :
    E.visible.lookup ["loop"] = some ((Datatype.Source.profile []).nominal scope.path "loop") := by
  cases h with
  | cons first rest =>
    cases rest
    cases first with
    | variant => rfl
    | «opaque» _ bad => cases bad
    | «abbrev» _ bad _ _ => cases bad
    | record _ bad _ => cases bad

private theorem field_self {E} {k : (Datatype.Source.profile []).Ty}
    (seen : E.visible.lookup ["loop"] = some ((Datatype.Source.profile []).nominal scope.path "loop"))
    (h : Datatype.Source.Forms E (Datatype.Source.profile []) (.app ⟨name "loop", []⟩ [])
      (.ty k)) : (k.erase Fin.elim0).subst Fin.elim0 = X.parent scope.path := by
  cases h with
  | app lookup _ ok =>
    change E.visible.lookup ["loop"] = _ at lookup
    cases Option.some.inj (seen.symm.trans lookup)
    change ((Datatype.Source.Arg.expand ((Datatype.Source.profile []).nominal scope.path "loop")
      ([] : List (Datatype.Source.Arg (Datatype.Source.profile []))) (by decide +kernel)).erase Fin.elim0).subst
      Fin.elim0 = X.parent scope.path
    decide +kernel

/-- This refutes every typing of the original field, including typings
other than the one found by the reader. -/
example {D : TypeModel} (a : Group {} scope [loop]) (I : Inputs D) (V : Valuation D a.publish) :
    ¬ a.Means I V := by
  apply a.no_loop X I V Fin.elim0 (by decide +kernel)
  intro i
  have eq : i = (⟨0, by decide +kernel⟩ : X.Tag) := @Subsingleton.elim (Fin 1) _ i 0
  subst i
  refine ⟨⟨0, by decide +kernel⟩, ?_⟩
  exact field_self (named _ a.declared) ((a.ctor X.d ⟨0, by decide +kernel⟩).formed ⟨0, by decide +kernel⟩).2

/-- Keep parse failure distinct from rejection at type formation. -/
private def summary (src : String) : Option (Option (List String × List String × List String)) := do
  let f ← (Surface.parseFileNamed "demo.lem" src).toOption
  let [⟨_, .types ds⟩] := f.decls | none
  return (read? {} scope ds).map fun a =>
    ((a.publish.values.map fun x => x.1.getLastD ""),
     ((Numeric.Class.signatures a.publish.numeric).map fun x => x.1.getLastD ""), a.pub.metadata)

#guard summary "type loop = | Loop of loop" == some (some (["Loop"], [], []))
#guard summary "type loop = | Loop of missing" == some none
#guard summary "type loop = | Loop | Loop of loop" == some none
#guard summary "type fan 'a = Stop | Children of ('a -> fan (list 'a))" ==
  some (some (["Stop", "Children"], [], []))
#guard summary "type token = | X and box ''n = | B of vector token ''n" == some (some (["X"], ["B"], []))
#guard summary "type pair = <| left : bool; right : bool |>" == some (some ([], [], ["left", "right"]))

end Silmaril.Logic.Lem.Reconstruction.Language.Datatypes.Tests
