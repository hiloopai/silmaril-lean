module

public import Silmaril.SSA.DataImplementation.Reduct.Thms

/-! # Interpreting source base types literally at their images -/

@[expose] public section

namespace SSA.Ref.DataImplementation.Image

open Nom ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  (F : Image S T) (J : Model 𝔸 T W)

abbrev carrier (X : S.Base) := J.ty (F.base X)

abbrev read (A : S.Ty) : J.ty (F.ty A) ≃ TyDen (F.carrier J) A :=
  decode (F := F) (fun _ => .refl _) A

def pureOp (p : S.POp) (x : TyDen (F.carrier J) (S.psrc p)) :
    TyDen (F.carrier J) (S.ptrg p) :=
  F.read J (S.ptrg p) (J.val (F.pop p) ((), (F.read J (S.psrc p)).symm x))

noncomputable abbrev pullback (C : Calls F J) : Machine 𝔸 (actSigOf S (F.carrier J)) W :=
  pull J.M (implementation (fun _ => .refl _) C)

/-- The port packages a scheduler even in a sequential model. A source
choice implementing precisely the target choice suffices to build one. -/
structure Choice (C : Calls F J) where
  ch : (actSigOf S (F.carrier J)).Act
  fixed : ∀ π : FinPerm 𝔸, π • ch = ch
  reply : (actSigOf T J.base).R J.sched.ch ≃ (actSigOf S (F.carrier J)).R ch
  equivariant : ∀ (π : FinPerm 𝔸) x, reply (π • x) = π • reply x
  retained : implementation (fun _ => .refl _) C ch =
    recode reply (J.act J.sched.ch.kind J.sched.ch.arg)

end SSA.Ref.DataImplementation.Image
