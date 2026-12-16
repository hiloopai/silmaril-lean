module

import Silmaril.SSA.IndexedParallel.Thms
import Silmaril.SSA.IndexedLambdaSSA.Institution.Signatures

/-! # Simple-type signatures and indexed parallel syntax together -/

namespace Silmaril.SSA.IndexedParallel.ProfileClient

open CategoryTheory Silmaril.Isotope
open LetIter.ProofRelevant.Semantics
open IndexedProducts (Profile)
open IndexedLambdaSSA.Signatures (Sign equivalence reindex)

universe u v w
variable (ν : Type w) [DecidableEq ν] (p q : Profile)
  {α ε : Type u} [Subtyping (Ty α)] [TypeModel.{u, v} (Ty α)] [Bot ε]

def simpleCompare :
    reindex p (institution ν p) ≅
      ((equivalence p α ε).trans (equivalence q α ε).symm).functor ⋙
        reindex q (institution ν q) :=
  Profiles.between ν p (equivalence p α ε) q (equivalence q α ε)

theorem simpleRoundTrip (X : Sign p α ε) :
    let E := equivalence p α ε
    (Profiles.forward ν p E).hom.app X ≫ (Profiles.backward ν p E).hom.app (E.functor.obj X) =
      (reindex p (institution ν p)).map (E.unit.app X) :=
  Profiles.roundTrip ν p (equivalence p α ε) X

theorem simpleNativeRoundTrip (Y : Silmaril.Isotope.Institution.InstrSig (Ty α) ε) :
    let E := equivalence p α ε
    (Profiles.backward ν p E).hom.app Y ≫ (Profiles.forward ν p E).hom.app (E.inverse.obj Y) =
      (LetParIter.Institution.inst ν).map (E.counitInv.app Y) :=
  Profiles.nativeRoundTrip ν p (equivalence p α ε) Y

namespace Example

open Silmaril.Isotope.Institution (InstrSig)
open IndexedProducts (Shape)

/-- Three arguments and a tagged answer in a mixed primitive signature. -/
def input : Shape .mixed Unit := .prod (.indexed (.inr rfl)) (fun _ : Fin 3 => .atom ())
def output : Shape .mixed Unit := .sum (.binary (by decide)) (fun _ => .atom ())

def raw : Sign .mixed Unit Bool :=
  @InstrSig.mk _ _ Unit ⟨fun _ => input, fun _ => output⟩ ⟨fun _ => true⟩

def bit : Ty Unit := .base ()
abbrev normal := (equivalence .mixed Unit Bool).functor.obj raw

example : normal.hasTy.src () = bit.product (bit.product bit) := rfl
example : normal.hasTy.trg () = bit.coprod bit := rfl
example : normal.hasEff.eff () = true := rfl

/-- At arity three quotation nests two binary products. The source is recovered up to
an isomorphism of signatures, without asserting equality of raw types. -/
example : raw ≅ (equivalence .mixed Unit Bool).inverse.obj normal :=
  (equivalence .mixed Unit Bool).unitIso.app raw

end Example
end Silmaril.SSA.IndexedParallel.ProfileClient
