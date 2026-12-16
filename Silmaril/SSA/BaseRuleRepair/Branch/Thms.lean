module

public import Silmaril.SSA.RuleCorrespondence.Control
import Silmaril.Proofs.SSA.BaseRuleRepair.Branch

/-!
# Rewriting the scrutinee of a typed case

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.5, 4.11 and proof §1.9.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair

open Ref Nom BaseStructure

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l : S.LTy}
  {L : LTyR I Γ l}

variable {m : Mode} {P : Assn I Γ} {A B : S.Ty} {v w : Tm S .pure Γ (.sum A B)}
  {r : RTm I (A :: Γ) l .reg} {s : RTm I (B :: Γ) l .reg} {ε δ : E.E Γ}

/-- A scrutinee equality only on the current domain preserves mode and effect
and yields the equation. The typing need not end in the case rule. -/
theorem change_case (eq : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ)
    (d : Der Sg E (.reg m L (.case v r s) P ε)) :
    Der Sg E (.reg m L (.case w r s) P ε) ∧ Der Sg E (.eqReg L (.case v r s) (.case w r s) P) :=
  Proofs.change_case eq d

/-- Select the left branch from the §4.1 endpoint typings and the scrutinee equality. -/
theorem branch_left {x : Tm S .pure Γ A} (eq : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val (.inl x) γ)
    (d : Der Sg E (.reg .part L (.case v r s) P ε)) (ht : Der Sg E (.reg .part L (r.subst₁ x) P δ)) :
    Der Sg E (.eqReg L (.case v r s) (r.subst₁ x) P) :=
  Proofs.branch_left eq d ht

/-- Symmetric branch selection. -/
theorem branch_right {x : Tm S .pure Γ B} (eq : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val (.inr x) γ)
    (d : Der Sg E (.reg .part L (.case v r s) P ε)) (ht : Der Sg E (.reg .part L (s.subst₁ x) P δ)) :
    Der Sg E (.eqReg L (.case v r s) (s.subst₁ x) P) :=
  Proofs.branch_right eq d ht

end SSA.BaseRuleRepair
