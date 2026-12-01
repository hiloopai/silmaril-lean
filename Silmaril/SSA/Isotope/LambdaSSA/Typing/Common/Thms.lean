module

public import Silmaril.SSA.Isotope.LambdaSSA.Typing.Common.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.CommonTyping

/-! # Exact typing of the common local types of two derivations -/

public section

universe u v

namespace Silmaril.Isotope.LambdaSSA

variable {κ : Type u} {Φ : Type v} [HasTy Φ (Ty κ)]

@[simp] theorem commonType_self (A : Ty κ) : commonType A A = A :=
  Proofs.SSA.Isotope.LambdaSSA.CommonTyping.commonType_self A

@[simp] theorem commonContext_self (Γ : List (Ty κ)) : commonContext Γ Γ = Γ :=
  Proofs.SSA.Isotope.LambdaSSA.CommonTyping.commonContext_self Γ

/-- A variable or label lookup common to both contexts retains its position. -/
theorem common_lookup {Γ Δ : List (Ty κ)} {i : Nat} {A B : Ty κ}
    (h : At Γ i A) (k : At Δ i B) : At (commonContext Γ Δ) i (commonType A B) :=
  Proofs.SSA.Isotope.LambdaSSA.CommonTyping.common_lookup h k

/-- The internal labels and outward exits refine separately. Both internal
families have the written arity. -/
theorem commonContext_labels {n : Nat} (R S : Fin n → Ty κ) (L K : LCtx (Ty κ)) :
    commonContext (List.ofFn R ++ L) (List.ofFn S ++ K) =
      List.ofFn (fun i => commonType (R i) (S i)) ++ commonContext L K :=
  Proofs.SSA.Isotope.LambdaSSA.CommonTyping.commonContext_labels R S L K

/-- Two exact typings of the same written term admit a common exact typing.
Intermediate lets and cases may have distinct types in the original typings. -/
theorem Tm.HasType.common {Γ Δ : VCtx (Ty κ)} {a : Tm Φ} {A B : Ty κ}
    (left : Tm.HasType Γ a A) (right : Tm.HasType Δ a B) :
    Tm.HasType (commonContext Γ Δ) a (commonType A B) :=
  Proofs.SSA.Isotope.LambdaSSA.CommonTyping.term left right

/-- Two exact typings of the same written region admit a common exact typing.
CFG label families refine pointwise, including in nested entries and rows. -/
theorem Region.HasType.common {Γ Δ : VCtx (Ty κ)} {L K : LCtx (Ty κ)} {r : Region Φ}
    (left : Region.HasType Γ r L) (right : Region.HasType Δ r K) :
    Region.HasType (commonContext Γ Δ) r (commonContext L K) :=
  Proofs.SSA.Isotope.LambdaSSA.CommonTyping.region left right

end Silmaril.Isotope.LambdaSSA
