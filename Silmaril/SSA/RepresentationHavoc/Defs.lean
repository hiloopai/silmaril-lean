module

public import Silmaril.SSA.Krishnaswami.Ref.Judge.Thms
public import Silmaril.SSA.Krishnaswami.Ref.GhostLaws.Thms

/-!
# Representation havoc in Neel Krishnaswami's λ_lab

New semantic transport for private extensions of an owned heap. See
[the source notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
`notes/lab-assertions.md` §§4.9 and 7 of the pinned development.
-/

@[expose] public section

namespace SSA.Ref.RepresentationHavoc

open Nom SepAlg
noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
    {I : Model 𝔸 S W} {Γ : Ctx S} {A : S.Ty}

/-- Exit through the original stoup after exhaling and inhaling the private part.
The result value and the public part of the heap are retained. -/
def eta (Q : Assn I Γ) (A : S.Ty) : RTm I Γ (.arr A) (.lab (.arr A)) :=
  .lam (.havoc Q.wk (.exit (.var .z)))

/-- A successful, fault-free, nondivergent prefix with one nominal outcome,
representable without private names. This does not assert absence of blocked branches. -/
def Returns {X : Type} [Nominal 𝔸 X] (I : Model 𝔸 S W) (r : I.T X) (u : W)
    (x : X) (v : W) : Prop :=
  I.M.OutIs r u {Res.mk ∅ (x, v)}

/-- Local simulation of a source prefix by a target prefix. The public state
is shared with the source. The extra resource may change, independently of
the arbitrary ambient frame. No comparison between two implementations occurs here. -/
def Tracks {X : Type} [Nominal 𝔸 X] (I : Model 𝔸 S W) (P Q : Set W) (R : X → Set W)
    (src tgt : I.T X) : Prop :=
  ∀ h ∈ P, ∀ b ∈ Q, ∀ f u v, Join h f u → Join u b v →
    ∃ x h' b' u' v', h' ∈ R x ∧ b' ∈ Q ∧ Join h' f u' ∧ Join u' b' v' ∧
      Returns I src u x u' ∧ Returns I tgt v x v'

/-- Pointwise lifting to intrinsically typed regions with one value-carrying exit. -/
def Implements (P Q : Assn I Γ) (L : LTyR I Γ (.arr A))
    (src tgt : RTm I Γ (.arr A) .reg) : Prop :=
  ∀ γ, Tracks I (P.sat γ) (Q.sat γ) (L.at γ) (src.den γ) (tgt.den γ)

end
end SSA.Ref.RepresentationHavoc
