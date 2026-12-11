module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Replication
public import Silmaril.Logic.Lem.Library.Word.Bodies.Digits
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Replication
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

/-! # Sign padding and shifts with the original List and Word functions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Elaboration Shallow

set_option maxRecDepth 60000
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)

theorem replicate_iff (g : Replicate) : replicateStep s t g = g ↔ g = List.replicate :=
  Proofs.replicate_iff s t g

theorem replicate_fixed : replicateStep s t (replicateBits s t) = replicateBits s t :=
  Proofs.replicate_fixed s t

theorem replicate_eq : replicateBits s t = List.replicate :=
  (replicate_iff s t _).mp (replicate_fixed s t)

def replicateKey := ["List","replicate"]
def replicateNames (k : Key) : Option (Entry (single ⟨0,replicateTy⟩)) :=
  if k = replicateKey then some ⟨_,.fresh⟩ else none

theorem replicateNames_eq {k c} (h : replicateNames k = some c) : k = replicateKey := by
  by_contra bad
  simp [replicateNames, bad] at h

def replicateModel (base : TypeModel) (g : Replicate) : @Model (Scalar.types base) (single ⟨0,replicateTy⟩)
  | _, .fresh, _ => g

def replicateCertificate : Primitives (Compiled.withCleanBitSeq s t).world where
  frag := single ⟨0,replicateTy⟩
  symbolEq := Single.symbolEq _
  names := replicateNames
  fresh _ _ h := by rw [replicateNames_eq h]; lem_rfl
  unique _ _ _ h g := (replicateNames_eq h).trans (replicateNames_eq g).symm
  reference := (Compiled.withCleanBitSeq s t).types.symm ▸ replicateModel base List.replicate
  implementation := (Compiled.withCleanBitSeq s t).types.symm ▸ replicateModel base (replicateBits s t)
  correct := by rw [replicate_eq]
  abstractModel := fun [_] a _ δ => (a.body.denote δ).point

def withReplicate :=
  (Compiled.withCleanBitSeq s t).batch replicateNames (replicateModel base (replicateBits s t)) (Single.symbolEq _)

theorem withReplicate_install :
    (withReplicate s t).world = (Compiled.withCleanBitSeq s t).world.install (replicateCertificate s t) := rfl

/-- Specialize the structural comparison to the scalar nat carrier. -/
@[inline] def natEq : Body (withReplicate s t).world.frag ⟨0,.arr .nat (.arr .nat .bool)⟩ :=
  (withReplicate s t).orderEq .nat

def eqNat : Nat → Nat → Bool := (withReplicate s t).eval (natEq s t)

theorem eqNat_eq (n m : Nat) : eqNat s t n m = (n == m) := by
  rw [← eqNatural_eq s t n m]; lem_rfl

def padSite := (withReplicate s t).publish ["Num","natEq"] (natEq s t)

def padNames : Namespace := (visible false).overlay (.table ["Word"]
  [("=",["Num","natEq"]), ("replicate", replicateKey), ("boolListFrombitSeqAux",["Word","boolListFrombitSeqAux"])] [] {})

abbrev Pad := Nat → Bool → List Bool → List Bool
abbrev padTy := Ty.arr .nat (.arr .bool (bits.arr bits))
def padBinding := (binding? Text.boolListFrombitSeqAux "boolListFrombitSeqAux").get (by lem_rfl)

@[inline] def padTerm := (success (functional (padSite s t) padNames padBinding padTy) (by lem_rfl)).val
def padStep : Pad → Pad := (padSite s t).eval (padTerm s t)

/-- Each recursive call consumes a cons. Even at the empty list we
evaluate the compiled clause to obtain the required sign padding. -/
@[inline] def padBody : Body (padSite s t).world.frag ⟨0,padTy⟩ :=
  let w := (padSite s t).world
  let iter : Body w.frag ⟨0,(padTy.arr padTy).arr padTy⟩ :=
    .lam (.lam (.lam (.lam (.app (.app (.app
      (.app (.app (.app ((Core.Lists.foldr .bool padTy).map w.lists)
        (.lam (.var 4))) (.app (.var 3) (.lam (.lam (.lam (.var 0)))))) (.var 0))
      (.var 2)) (.var 1)) (.var 0)))))
  .app iter (padTerm s t)

def pad : Pad := (padSite s t).eval (padBody s t)

def withPad := (padSite s t).publish ["Word","boolListFrombitSeqAux"] (padBody s t)

@[inline] def toListBody := (success ((withPad s t).check
  ((binding? Text.boolListFrombitSeq "boolListFrombitSeq").get (by lem_rfl))
  (.arr .nat (seq.arr bits)) false padNames) (by lem_rfl)).val

def toList : Nat → Den base seq → List Bool := (withPad s t).eval (toListBody s t)

@[inline] def shlBody := (success ((padSite s t).check
  ((binding? Text.bitSeqShiftLeft "bitSeqShiftLeft").get (by lem_rfl))
  (seq.arr (.arr .nat seq)) false padNames) (by lem_rfl)).val

def shl : Den base seq → Nat → Den base seq := (padSite s t).eval (shlBody s t)

@[inline] def shrBody := (success ((padSite s t).check
  ((binding? Text.bitSeqLogicalShiftRight "bitSeqLogicalShiftRight").get (by lem_rfl))
  (seq.arr (.arr .nat seq)) false padNames) (by lem_rfl)).val

def shr : Den base seq → Nat → Den base seq := (padSite s t).eval (shrBody s t)

end Silmaril.Logic.Lem.Library.Word.Bodies
