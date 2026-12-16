module

public import Silmaril.SSA.ModelPurity.Defs

/-!
Neel Krishnaswami's logical-predicate proof (*SSA v2*, §8.12).
The joint induction here proves both directions on pure syntax in a plain model.
-/

public section

namespace Silmaril.SSA.ModelPurity.Proofs

open _root_.SSA EEC CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Model (Pres)
open PureInterp (left right)

universe v u

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
    {S : Sig} {N : Model V} (I : PureInterp S N)

theorem fundamental : {Γ : EEC.Ctx S} → {Δ : Stoup S} → {Q : CTy S.Base} →
    (t : Cmp S Γ Δ Q) → (h : t.isPure = true) →
    Pres (I.stpCodeD Δ) (I.codeD Q) (I.cmp t h) ∧
      Pres (N := N.dual) (I.codeL Q) (I.stpCodeL Δ) (I.cmp t h)
  | _, _, _, .let_ _ s, h => by
    obtain ⟨d, l⟩ := fundamental s (right h)
    exact ⟨d.reidx _, l.reidx _⟩
  | _, _, _, .letpair _ s, h => by
    obtain ⟨d, l⟩ := fundamental s (right h)
    exact ⟨(d.reidx _).reidx _, (l.reidx _).reidx _⟩
  | _, _, _, .case _ s t, h => by
    obtain ⟨d, l⟩ := fundamental s (right (left h))
    obtain ⟨e, m⟩ := fundamental t (right h)
    exact ⟨Pres.lift_case _ d e, Pres.lift_case _ l m⟩
  | _, _, _, .abort v, h => ⟨Pres.of_zero (I.val v h) _, Pres.of_zero (I.val v h) _⟩
  | _, _, _, .stoup, _ => ⟨Pres.id _ _, Pres.id (N := N.dual) _ _⟩
  | _, _, _, .slet s t, h => by
    obtain ⟨d, l⟩ := fundamental s (left h)
    obtain ⟨e, m⟩ := fundamental t (right h)
    exact ⟨d.comp e, m.comp l⟩
  | _, _, _, .star, _ => ⟨Pres.id _ _, Pres.triv _⟩
  | _, _, _, .letstar s t, h => by
    obtain ⟨d, l⟩ := fundamental s (left h)
    obtain ⟨e, m⟩ := fundamental t (right h)
    exact ⟨d.comp e, m.comp l⟩
  | _, _, _, .tens _ t, h => by
    obtain ⟨d, l⟩ := fundamental t (right h)
    exact ⟨d.comp (Pres.inn _), Pres.comp (N := N.dual) (Pres.ev _) l⟩
  | _, _, _, .lettens s t, h => by
    obtain ⟨d, l⟩ := fundamental s (left h)
    obtain ⟨e, m⟩ := fundamental t (right h)
    exact ⟨d.comp e.cocur, m.cur.comp l⟩
  | _, _, _, .lam t, h => by
    obtain ⟨d, l⟩ := fundamental t h
    exact ⟨d.cur, l.cocur⟩
  | _, _, _, .app t _, h => by
    obtain ⟨d, l⟩ := fundamental t (left h)
    exact ⟨d.comp (Pres.ev _), Pres.comp (N := N.dual) (Pres.inn _) l⟩
  | _, _, _, .pair s t, h => by
    obtain ⟨d, l⟩ := fundamental s (left h)
    obtain ⟨e, m⟩ := fundamental t (right h)
    exact ⟨d.pair e, l.copair m⟩
  | _, _, _, .fst t, h => by
    obtain ⟨d, l⟩ := fundamental t h
    exact ⟨d.comp (Pres.pfst _ _ _), Pres.comp (N := N.dual) (Pres.cinl _ _ _) l⟩
  | _, _, _, .snd t, h => by
    obtain ⟨d, l⟩ := fundamental t h
    exact ⟨d.comp (Pres.psnd _ _ _), Pres.comp (N := N.dual) (Pres.cinr _ _ _) l⟩
  | _, _, _, .top, _ => ⟨Pres.triv _, Pres.init (N := N.dual) _ _⟩
  | _, _, _, .inl t, h => by
    obtain ⟨d, l⟩ := fundamental t h
    exact ⟨d.comp (Pres.cinl _ _ _), Pres.comp (N := N.dual) (Pres.pfst _ _ _) l⟩
  | _, _, _, .inr t, h => by
    obtain ⟨d, l⟩ := fundamental t h
    exact ⟨d.comp (Pres.cinr _ _ _), Pres.comp (N := N.dual) (Pres.psnd _ _ _) l⟩
  | _, _, _, .match_ s t u, h => by
    obtain ⟨d, l⟩ := fundamental s (left (left h))
    obtain ⟨e, m⟩ := fundamental t (right (left h))
    obtain ⟨f, n⟩ := fundamental u (right h)
    exact ⟨d.comp (e.copair f), (m.pair n).comp l⟩
  | _, _, _, .absurd t, h => by
    obtain ⟨d, l⟩ := fundamental t h
    exact ⟨d.comp (Pres.init _ _), Pres.comp (N := N.dual) (Pres.triv _) l⟩
  | _, _, _, .lapp .., h => Bool.noConfusion h
  | _, _, _, .opd .., h => Bool.noConfusion h
  | _, _, _, .opl .., h => Bool.noConfusion h
  | _, _, _, .iter .., h => Bool.noConfusion h
  | _, _, _, .fix .., h => Bool.noConfusion h

theorem pres_of_pure {A B Γ : V} {X Y : N.Obj}
    {cX : Model.Copow N N.I A X} {cY : Model.Copow N N.I B Y}
    {kX : Model.Code N X} {kY : Model.Code N Y}
    (gX : cX.Good kX) (gY : cY.Good kY) {f : Γ ⟶ N.hom X Y}
    (h : ∃ w, Model.toK cX cY f = N.Kd.pure w) : Pres kX kY f := by
  obtain ⟨w, hw⟩ := h
  have eq : f = cX.cocur (w ≫ cY.inn) := by
    rw [← Model.ofK_toK cX cY f, hw, Model.ofK, Model.Copow.phiInv]
    change cX.cocur (N.comp (w ≫ N.inn B N.I) (N.cocur _)) = _
    rw [N.inn_cocur', lift_snd_assoc]
  constructor
  intro Z σ p hp
  obtain ⟨a, rfl⟩ := gX.char p hp
  rw [eq, cX.comp_inn_cocur, ← Category.assoc]
  exact gY.gen _

end Silmaril.SSA.ModelPurity.Proofs
