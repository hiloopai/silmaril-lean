module

public import Silmaril.Logic.Lem.Development.Examples.Composition.Defs
import Silmaril.Proofs.Logic.Lem.Development.Composition

/-! # Reusing a shallow proof and counterexample over open imports -/

public section

namespace Silmaril.Logic.Lem.Development.Examples.Composition

open Core
open Shallow.Examples (project yes no yes_holds no_false)

theorem refs : (ToHOL.binding residual.body).refs = [cond, cond] :=
  Proofs.refs

theorem atoms : (ToHOL.layout residual.body).types = [] :=
  Proofs.atoms

theorem admitted : runtime start ∈ imported.admitted := ⟨rfl, fun _ hp => hp.elim⟩

theorem every_carrier (I : TypeModel) : generic start I ∈ imported.admitted :=
  ⟨rfl, fun _ hp => hp.elim⟩

theorem represents (N : Interpretation start.frag) (h : N ∈ imported.admitted) :
    CoversInstances residual (runtime start) N :=
  Proofs.represents N h

attribute [local irreducible] project

theorem yes_valid : (plain.room env).Entails ∅ (assertion yes.claim) :=
  (native_open_iff yes imported noBatch admitted represents).mp yes_holds

theorem no_invalid : ¬(plain.room env).Entails ∅ (assertion no.claim) :=
  fun h => no_false (native_of_valid no imported admitted h)

end Silmaril.Logic.Lem.Development.Examples.Composition
