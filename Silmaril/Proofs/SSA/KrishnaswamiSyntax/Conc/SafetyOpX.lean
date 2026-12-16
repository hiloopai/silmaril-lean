module

public import Silmaril.SSA.KrishnaswamiSyntax.Conc.SafetyOpX.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/SafetyOpX.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 S W}

namespace SafeRel

variable {T : ThrModel I} (R : SafeRel T)

theorem proof_opXAt_lift_iff {f : S.EOp} (sp : Spec I f) (fr : Prop) :
    R.OpXAt (sp.lift T) fr ↔ R.OpAt sp fr := by
  constructor
  · intro h Γ l Post v e F γ d hd hc
    have key := h (Post := Post) (sp.liftAnn (T := T)) v e (F := F) (F' := F.wk) (γ := γ) (d := d)
      trivial hd
      (fun x => by rw [Spec.lift_takeAt, Spec.lift_putAt, star_emp, emp_star])
      (fun x hx => by rw [Spec.lift_postAt]; exact hc x hx)
    rwa [Spec.lift_preAt] at key
  · intro h Γ l Post a v e F F' γ d _ hd hex hc
    refine h v e hd fun x hx => ValidAt.mono ?_ (hc x hx)
    have hF : (F.wk.star Assn.emp).sat (γ, x) ⊆
        ((Assn.emp : CAssn T (S.etrg f :: Γ)).star F').sat (γ, x) := hex x
    rw [star_emp, emp_star] at hF
    rintro p ⟨p₁, p₂, h₁, h₂, hj⟩
    exact ⟨p₁, p₂, h₁, hF h₂, hj⟩

end SafeRel

end Ref

end SSA.Interpreted
