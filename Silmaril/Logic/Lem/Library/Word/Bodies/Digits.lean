module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Natural
public import Silmaril.Logic.Lem.Library.Word.SequenceLaws
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Natural
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

/-! # The unique solution of Word.boolListFromNatural and its publication -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Elaboration Shallow
set_option maxRecDepth 60000

variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)

theorem eqNatural_eq (n m : Nat) : eqNatural s t n m = (n == m) :=
  Proofs.eqNatural_eq s t n m

theorem digitStep_eq (f : Digits) (a : List Bool) (n : Nat) : digitStep s t f a n =
    if n = 0 then a.reverse else f ((n % 2 == 1) :: a) (n / 2) :=
  Proofs.digitStep_eq s t f a n

theorem extract_fixed : digitStep s t (extract s t) = extract s t :=
  Proofs.extract_fixed s t

theorem digitStep_iff (f : Digits) :
    digitStep s t f = f ↔ f = (fun a n => a.reverse ++ BitSeq.digits n) :=
  Proofs.digitStep_iff s t f

theorem extract_eq : extract s t = (fun a n => a.reverse ++ BitSeq.digits n) :=
  (digitStep_iff s t _).mp (extract_fixed s t)

def digitKey := ["Word","boolListFromNatural"]
def digitNames (k : Key) : Option (Entry (single ⟨0,digitsTy⟩)) :=
  if k = digitKey then some ⟨_, .fresh⟩ else none

theorem digitNames_eq {k c} (h : digitNames k = some c) : k = digitKey := by
  by_contra bad
  simp [digitNames, bad] at h

def digitModel (base : TypeModel) (f : Digits) : @Model (Scalar.types base) (single ⟨0,digitsTy⟩)
  | _, .fresh, _ => f

/-- The implementation runs the checked functional. Its independent
reference satisfies precisely the source equation at all arguments. -/
def digitCertificate : Primitives (naturalSite s t).world where
  frag := single ⟨0,digitsTy⟩
  symbolEq := Single.symbolEq _
  names := digitNames
  fresh _ _ h := by rw [digitNames_eq h]; lem_rfl
  unique _ _ _ h g := (digitNames_eq h).trans (digitNames_eq g).symm
  reference := (naturalSite s t).types.symm ▸ digitModel base (fun a n => a.reverse ++ BitSeq.digits n)
  implementation := (naturalSite s t).types.symm ▸ digitModel base (extract s t)
  correct := by rw [extract_eq]
  abstractModel := fun [_] a _ δ => (a.body.denote δ).point

def withDigits := (naturalSite s t).batch digitNames (digitModel base (extract s t)) (Single.symbolEq _)

theorem withDigits_install : (withDigits s t).world = (naturalSite s t).world.install (digitCertificate s t) := rfl

end Silmaril.Logic.Lem.Library.Word.Bodies
