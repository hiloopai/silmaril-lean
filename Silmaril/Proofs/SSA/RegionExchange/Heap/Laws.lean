module

public import Silmaril.SSA.RegionExchange.Thms
public import Silmaril.SSA.AssertionPowerset.HeapRules.Thms

@[expose] public section

namespace Silmaril.SSA.RegionExchange.Proofs

open _root_.SSA AssertionPowerset AssertionPowerset.HeapTheory
variable (D : Data) [DecidableEq D.Loc] {Γ : Ctx D.sig} {A : D.sig.Ty} {L : D.sig.LTy}

private theorem returns (v : Tm D.sig .pure Γ A) (γ : D.spec.Env Γ)
    {z : D.spec.Exit (.arr A)} (val : D.spec.interp.interpP v γ = z) :
    Relation.EqvGen Spec.Step (⟨.app .stoup v, γ, .unit⟩ : D.spec.Point (.arr A))
      ⟨(LTm.stoup : Lbl D.sig [] _ _), .unit, z⟩ := by
  subst z
  let ρ : Ren ([] : Ctx D.sig) Γ := fun _ x => nomatch x
  exact .trans _ _ _ (.rel _ _ (.app .stoup v)) (.rel _ _ (.ren ρ .stoup))

private theorem front {f : Kind} (v : Tm D.sig .pure Γ (D.sig.esrc f))
    (t : Reg D.sig (D.sig.etrg f :: Γ) L) (γ : D.spec.Env Γ)
    {a : D.Input f} {k : D.Output f → D.spec.Point L}
    (val : D.spec.interp.interpP v γ = a)
    (h : ∀ x, Relation.EqvGen Spec.Step ⟨t, (γ, x), .unit⟩ (k x)) :
    Front D ⟨.op f v t, γ, .unit⟩ f a k := by
  subst a
  exact .change (.refl _) (.op v t) h

theorem heap_primitive {f g : Kind} (h : f.independent g) : Primitive D.spec (Law D) f g := by
  apply RegionExchange.primitive_of_schema
  intro a b e d
  let m (x : D.Output f) (y : D.Output g) : D.spec.Point (Results (S := D.sig) f g) :=
    ⟨(LTm.stoup : Lbl D.sig [] _ _), .unit, (x, y)⟩
  unfold calls reversed
  refine Law.commute m e d h (front D _ _ _ ?_ (fun _ => .refl _)) ?_
    (front D _ _ _ ?_ (fun _ => .refl _)) ?_
  · simp only [Interp.interpP, Interp.var]; rfl
  · intro x
    refine front D _ _ _ (by simp only [Interp.interpP, Interp.var]; rfl) (fun y => ?_)
    refine returns D _ _ ?_
    simp only [Interp.interpP, Interp.var]
    rfl
  · simp only [Interp.interpP, Interp.var]; rfl
  · intro y
    refine front D _ _ _ (by simp only [Interp.interpP, Interp.var]; rfl) (fun x => ?_)
    refine returns D _ _ ?_
    simp only [Interp.interpP, Interp.var]
    rfl

end Silmaril.SSA.RegionExchange.Proofs
