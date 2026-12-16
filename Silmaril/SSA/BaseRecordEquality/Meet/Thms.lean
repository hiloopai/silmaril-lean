module

public import Silmaril.SSA.BaseRecordEquality.Meet.Defs
import Silmaril.Proofs.SSA.BaseRecordEquality.Meet

/-!
# Label equality over an observable cover

New derivations for Neel Krishnaswami's *ssa-v2*, base §§4.1 and 4.11.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRecordEquality

open Ref Nom SepAlg BaseRuleRepair

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy}
  {L : LTyR I Γ l} {M N : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}
  {A : S.Ty}

/-- The two sets may overlap. Precision of their union suffices. -/
theorem cover_of_precise {P Q : Assn I Γ}
    (h : ∀ γ, (((P.or Q).wk (A := .unit)).fam γ).Determinate) :
    ObservableCover P Q :=
  Proofs.cover_of_precise h

/-- The larger domain can vary with the environment, including the argument.
No footprint precision is required. -/
theorem cover_of_comparable {P Q : Assn I Γ}
    (h : ∀ γ, Q.sat γ ⊆ P.sat γ ∨ P.sat γ ⊆ Q.sat γ) : ObservableCover P Q :=
  Proofs.cover_of_comparable h

/-- Equality after encoding reflects back along a typed left inverse.
Only the two encodings are substituted. All uses of the client equations
stay in the original value context. -/
theorem cancel_encoding {j : S.LTy} {K : LTyR I Γ j}
    {enc : RTm I Γ k (.lab j)} {dec : RTm I Γ j (.lab k)}
    (ht : Der Sg E (.lab .part L t M)) (hu : Der Sg E (.lab .part L u M))
    (he : Der Sg E (.lab .part M enc K)) (hd : Der Sg E (.lab .part K dec M))
    (hi : Der Sg E (.eqLab M (.slet enc dec) .stoup M))
    (a : Der Sg E (.lab .part L (enc.ssubst t) K))
    (b : Der Sg E (.lab .part L (enc.ssubst u) K))
    (eq : Der Sg E (.eqLab L (enc.ssubst t) (enc.ssubst u) K)) :
    Der Sg E (.eqLab L t u M) :=
  Proofs.cancel_encoding ht hu he hd hi a b eq

/-- Reassemble equations for the two projections in the original value context. -/
theorem record_ext {j : S.LTy} {K : LTyR I Γ j} {v w : RTm I Γ l (.lab (.prod k j))}
    (ht : Der Sg E (.lab .part L v ((M.prod K).set .none)))
    (hu : Der Sg E (.lab .part L w ((M.prod K).set .none)))
    (d : Der Sg E (.eqLab L (.fst v) (.fst w) M))
    (e : Der Sg E (.eqLab L (.snd v) (.snd w) K)) :
    Der Sg E (.eqLab L v w (.prod M K)) :=
  Proofs.record_ext ht hu d e

/-- Forgetting output grades commutes with meet. -/
theorem set_none_meet (M N : LTyR I Γ k) :
    (M.set .none).meet (N.set .none) = (M.meet N).set .none :=
  Proofs.set_none_meet M N

/-- Meet in the original calculus with an observable cover at each entry.
No weakening of the clients, restriction on replacement, support test,
or substitution law for effects is needed. -/
theorem meet_covered (h : Covered M N)
    (d : TypedEquation Sg E L t u M) (e : TypedEquation Sg E L t u N) :
    TypedEquation Sg E L t u (M.meet N) :=
  Proofs.meet_covered h d e

end SSA.BaseRecordEquality
