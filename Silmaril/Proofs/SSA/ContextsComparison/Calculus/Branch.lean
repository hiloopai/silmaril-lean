module

public import Silmaril.SSA.ContextsComparison.Derived.Thms
public import Silmaril.SSA.ConcurrentSyntax.Thms

/-! # Guarded branch elimination in Neel Krishnaswami’s concurrent §4.11 -/

public section

namespace SSA.ContextsComparison.Calculus.Proofs

open Nom Ref SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k m : S.LTy} {L : LTyR T.parts Γ l} {b : Bool}
  {A B : S.Ty} {P : CAssn T Γ} {ε : 𝓔.E Γ}

local notation "D" => CDer Sg 𝓔 Ax

variable (cl : CLaw.SubstClosed 𝓔 Ax)
include cl

omit cl in
private theorem ignore {C : S.Ty} (r : CTm T (A :: Γ) l .reg) (u : Tm S .pure Γ C) :
    (r.ren Ren.wk.lift).subst ((Subst.id Γ).cons u).lift = r := by
  rw [← CTm.subst_ofRen, CTm.subst_subst, ← Subst.lift_ofRen, ← Subst.lift_comp,
    Subst.wk_comp_cons, Subst.lift_id, ConcurrentSyntax.subst_id]

/-- A forced left branch needs only the live arm's ordinary case
typing. The other arm is arbitrary. -/
theorem branch {v : Tm S .pure Γ (.sum A B)} {u : Tm S .pure Γ A}
    {r : CTm T (A :: Γ) l .reg} (s : CTm T (B :: Γ) l .reg)
    (eq : ∀ γ, (P.sat γ).Nonempty → I.val v γ = .inl (I.val u γ))
    (live : D (.reg .part L.wk r (P.wk.and (Assn.inlTop v)) (𝓔.wk ε))) :
    D (.eqReg b L (.case v r s) (r.subst₁ u) P) := by
  have typed (w : Tm S .pure Γ (.sum A B))
      (left : ∀ γ, (P.sat γ).Nonempty → I.val w γ = .inl (I.val u γ)) :
      D (.reg .part L (.case w r s) P (𝓔.join ε 𝓔.one)) := by
    apply CDer.case
    · apply CDer.conseq .part live
      rintro ⟨γ, x⟩ p ⟨hp, hx⟩
      change T.parts.val w γ = .inl x at hx
      refine ⟨hp, ?_⟩
      change T.parts.val v γ = .inl x
      rw [T.val_eq] at hx ⊢
      exact (eq γ ⟨p, hp⟩).trans ((left γ ⟨p, hp⟩).symm.trans hx)
    · rw [𝓔.wk_one]
      apply CDer.conseq .part (.bot .part)
      rintro ⟨γ, x⟩ p ⟨hp, hx⟩
      change T.parts.val w γ = .inr x at hx
      rw [T.val_eq, left γ ⟨p, hp⟩] at hx
      cases hx
  have subst := live.subst cl ((Subst.id Γ).cons u)
  change D (.reg .part (L.wk.substS ((Subst.id Γ).cons u)) (r.subst₁ u)
    ((P.wk.and (Assn.inlTop v)).substS ((Subst.id Γ).cons u)) _) at subst
  rw [LTyR.substS_wk_cons, LTyR.substS_id] at subst
  have hit := CDer.conseq (P' := P) .part subst (by
    intro γ p hp
    change p ∈ (P.wk.and (Assn.inlTop v)).sat (T.parts.substEnv ((Subst.id Γ).cons u) γ)
    rw [Model.substEnv_cons, Model.substEnv_id]
    refine ⟨hp, ?_⟩
    change T.parts.val v γ = .inl (T.parts.val u γ)
    rw [T.val_eq, T.val_eq, eq γ ⟨p, hp⟩])
  let c : CTm T (.sum A B :: Γ) l .reg := .case (.var .z) (r.ren Ren.wk.lift) (s.ren Ren.wk.lift)
  have plug (w : Tm S .pure Γ (.sum A B)) : c.subst₁ w = .case w r s := by
    simp only [c, CTm.subst₁, CTm.subst, ignore, Tm.subst, Subst.cons, Tm.up_pure]
  have hv := typed v eq
  have hu := typed (.inl u) (fun _ _ => by simp only [Model.val])
  have e := CDer.rewrite (b := b) (v := v) (w := .inl u) c (by simpa only [Model.val] using eq)
    ((plug v).symm ▸ hv) ((plug (.inl u)).symm ▸ hu)
  rw [plug, plug] at e
  exact .transReg e (.sumBetaL hu hit)

end SSA.ContextsComparison.Calculus.Proofs
