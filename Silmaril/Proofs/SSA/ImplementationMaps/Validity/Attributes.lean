module

public import Silmaril.SSA.ImplementationMaps.Validity.Defs
import Silmaril.Proofs.SSA.ImplementationMaps.Validity.Locality

/-! Global action attributes versus attributes on a framed precondition. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom Machine SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {F : Syntax I} {U V : Specs I} {E D : EffAlg I} {G : Effects F E D}
  (keep : F.body I.sched.ch.kind = none) (f : S.EOp)

theorem reduct_readOnly : (reduct F keep).ReadOnly f ↔
    ∀ a w, Accepts I.M (F.code ⟨f, a⟩) w → I.M.RoOut (F.code ⟨f, a⟩) w := by
  constructor
  · intro h a w k
    obtain ⟨x, hx⟩ := h a w _ (collapse_some.mpr ⟨k, rfl⟩)
    obtain ⟨hm, hu⟩ := Set.eq_singleton_iff_unique_mem.mp hx
    exact ⟨k.1, .inr ⟨x, hm, k.2.1, hu⟩⟩
  · intro h a w O hs
    obtain ⟨k, rfl⟩ := collapse_some.mp hs
    rcases (h a w k).2 with hv | ⟨x, hx, _, hu⟩
    · exact (k.2.1 hv.1).elim
    exact ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨hx, hu⟩⟩

theorem reduct_deterministic : (reduct F keep).Deterministic f ↔
    ∀ a w, Accepts I.M (F.code ⟨f, a⟩) w → I.M.OneOut (F.code ⟨f, a⟩) w := by
  constructor
  · intro h a w k
    obtain ⟨o, ho⟩ := k.2.2
    exact ⟨k.1, .inr ⟨o, ho, k.2.1, fun y hy =>
      h a w _ (collapse_some.mpr ⟨k, rfl⟩) y hy o ho⟩⟩
  · intro h a w O hs x hx y hy
    obtain ⟨k, rfl⟩ := collapse_some.mp hs
    rcases (h a w k).2 with hv | ⟨o, _, _, hu⟩
    · exact (k.2.1 hv.1).elim
    exact (hu x hx).trans (hu y hy).symm

private theorem attr {t : Body I f} (hb : F.body f = some t)
    (H : Actions G U V) (K : Logic F) (m : ValidModel V) (a : I.ty (S.esrc f))
    (b : I.ty (U.sp f).G) {π : Pred} (hp : E.pred π (E.act f (input U f))) :
    I.M.Psi π (supp (𝔸 := 𝔸) ((((), a), b) : I.env [(U.sp f).G, S.esrc f]))
      (F.code ⟨f, a⟩) ((contract F keep (U.sp f)).pre a b) := by
  have hd := H.typed hb (input U f) (.var .z)
  have ht := Der.sound m.equivariant m.noInvent m.w1 m.w2 m.specs m.axioms hd (((), a), b)
  have k : (D.fx (G.send (E.act f (input U f)))).has π := by
    cases π <;> exact (G.pred _ _).mpr hp
  rw [← instance_den K U hb a b]
  exact (ht.2 π k).1

private theorem kept_observation (hb : F.body f = none) (a : I.ty (S.esrc f)) {w O}
    (hs : (reduct F keep).mach.step ⟨f, a⟩ w = some O) : I.mach.step ⟨f, a⟩ w = some O := by
  have ec : F.code ⟨f, a⟩ = I.act f a := by simp only [Syntax.code, hb]; rfl
  change collapse I.M (F.code ⟨f, a⟩) w = some O at hs
  rw [ec] at hs
  obtain ⟨_, _, o, ho⟩ := (collapse_some.mp hs).1
  obtain ⟨A, ha, hx⟩ := exitsTo_op_iff.mp ho
  have e := Option.some.inj ((collapse_op ha ⟨o, hx⟩).symm.trans hs)
  exact e ▸ ha

theorem typed_readOnly (H : Actions G U V) (K : Logic F) (m : ValidModel V)
    (cover : (F.body f).isSome → Covers F keep U f) (hp : E.pred .ro (E.act f (input U f))) :
    (reduct F keep).ReadOnly f := by
  cases hb : F.body f with
  | none =>
    exact fun a w O step => E.ro_act _ _ hp a w O (kept_observation keep f hb a step)
  | some t =>
    apply (reduct_readOnly keep f).mpr
    intro a w hs
    obtain ⟨b, h, g, hh, hj⟩ := cover (by simp [hb]) a w hs
    exact attr keep f hb H K m a b hp h hh g w hj

theorem typed_deterministic (H : Actions G U V) (K : Logic F) (m : ValidModel V)
    (cover : (F.body f).isSome → Covers F keep U f) (hp : E.pred .det (E.act f (input U f))) :
    (reduct F keep).Deterministic f := by
  cases hb : F.body f with
  | none =>
    exact fun a w O step => E.det_act _ _ hp a w O (kept_observation keep f hb a step)
  | some t =>
    apply (reduct_deterministic keep f).mpr
    intro a w hs
    obtain ⟨b, h, g, hh, hj⟩ := cover (by simp [hb]) a w hs
    exact attr keep f hb H K m a b hp h hh g w hj

end SSA.Ref.ImplementationMaps.Proofs
