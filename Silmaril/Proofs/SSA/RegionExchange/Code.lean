module

public import Silmaril.SSA.RegionExchange.Defs
public import Silmaril.SSA.Krishnaswami.Trans.Dispatch.Thms

/-! Administrative equality at a point. To calculate with composition across
different contexts we identify points only if *every* typing of either gives
an equation in the intensional calculus. No comparison of behaviours is used. -/

@[expose] public section

namespace Silmaril.SSA.RegionExchange.Proofs

open _root_.SSA AssertionPowerset AssertionPowerset.Spec SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ Δ : Ctx S} {L M N : S.LTy} {P : S.CTy} {A B : S.Ty}
    {γ : C.Env Γ} {x : C.Arg P} {U V : Set H}
    {Q : Post H (C.Exit L)} {K : Post H (C.Exit M)}

def Admin (p q : C.Point L) : Prop :=
  ∀ (G : C.Schemas) U Q, p.der U Q ∨ q.der U Q → C.EqDer G false true p q U Q

namespace Admin

variable {p q r : C.Point L}

theorem refl (p : C.Point L) : Admin p p :=
  fun _ _ _ d => .refl (d.elim id id)

theorem symm (e : Admin p q) : Admin q p :=
  fun G U Q d => .symm (e G U Q d.symm)

theorem trans (e : Admin p q) (f : Admin q r) : Admin p r := by
  rintro G U Q (d | d)
  · have h := e G U Q (.inl d)
    exact .trans h (f G U Q (.inl (eqder_typed h).2))
  · have h := f G U Q (.inr d)
    exact .trans (e G U Q (.inr (eqder_typed h).1)) h

end Admin

/-- Sets allow us to leave a composite unrepresented when its tail is
not expressible as an object-language label. -/
abbrev Code (C : Spec H S) (L : S.LTy) := Set (C.Point L)

def cls (p : C.Point L) : Code C L := {q | Admin p q}

def atC (t : LTm S Γ L P) (γ : C.Env Γ) (x : C.Arg P) : Code C L :=
  cls ⟨t, γ, x⟩

theorem cls_eq {p q : C.Point L} : cls p = cls q ↔ Admin p q := by
  constructor
  · intro e
    change q ∈ cls p
    rw [e]
    exact Admin.refl q
  · intro e
    exact Set.ext fun _ => ⟨e.symm.trans, e.trans⟩

theorem step {p q : C.Point L} (h : Step p q) : cls p = cls q :=
  cls_eq.mpr fun _ U Q d => .step h (d.elim id (step_der h U Q).mpr)

def TypedAt (a : Code C L) (U : Set H) (Q : Post H (C.Exit L)) : Prop :=
  ∃ p, a = cls p ∧ p.der U Q

def E (G : C.Schemas) (a b : Code C L) (U : Set H) (Q : Post H (C.Exit L)) : Prop :=
  ∃ p q, a = cls p ∧ b = cls q ∧ C.EqDer G false true p q U Q

theorem typed_cls {p : C.Point L} : TypedAt (cls p) U Q ↔ p.der U Q := by
  constructor
  · rintro ⟨q, e, d⟩
    exact (eqder_typed (cls_eq.mp e C.noSchemas U Q (.inr d))).1
  · exact fun d => ⟨p, rfl, d⟩

theorem eq_cls {p q : C.Point L} : E G (cls p) (cls q) U Q ↔ C.EqDer G false true p q U Q := by
  constructor
  · rintro ⟨a, b, e, f, h⟩
    obtain ⟨da, db⟩ := eqder_typed h
    exact .trans (cls_eq.mp e G U Q (.inr da)) (.trans h (.symm (cls_eq.mp f G U Q (.inr db))))
  · exact fun h => ⟨p, q, rfl, rfl, h⟩

variable {a b c : Code C L}

theorem TypedAt.frame (d : TypedAt a U Q) (F : Set H) :
    TypedAt a (star U F) (fun x => star (Q x) F) := by
  obtain ⟨p, rfl, dp⟩ := d
  exact typed_cls.mpr (frame_free dp F)

theorem TypedAt.conseq {R : Post H (C.Exit L)} (d : TypedAt a U Q) (h : V ⊆ U) (k : Q ≤ R) :
    TypedAt a V R := by
  obtain ⟨p, rfl, dp⟩ := d
  exact typed_cls.mpr (.conseq dp h k)

namespace E

theorem refl (d : TypedAt a U Q) : E G a a U Q := by
  obtain ⟨p, rfl, dp⟩ := d
  exact eq_cls.mpr (.refl dp)

theorem symm (e : E G a b U Q) : E G b a U Q := by
  obtain ⟨p, q, rfl, rfl, h⟩ := e
  exact eq_cls.mpr (.symm h)

theorem trans (e : E G a b U Q) (f : E G b c U Q) : E G a c U Q := by
  obtain ⟨p, q, rfl, rfl, h⟩ := e
  obtain ⟨z, r, hz, rfl, hzr⟩ := f
  exact eq_cls.mpr (.trans h (eq_cls.mp ⟨z, r, hz, rfl, hzr⟩))

theorem conseq (e : E G a b U Q) (h : V ⊆ U) : E G a b V Q := by
  obtain ⟨p, q, rfl, rfl, d⟩ := e
  exact eq_cls.mpr (.conseq d h le_rfl)

theorem frame (e : E G a b U Q) (F : Set H) :
    E G a b (star U F) (fun x => star (Q x) F) := by
  obtain ⟨p, q, rfl, rfl, d⟩ := e
  exact eq_cls.mpr (.frame F rfl d)

end E

theorem at_ren (ρ : Ren Γ Δ) (t : LTm S Γ L P) (δ : C.Env Δ) (x : C.Arg P) :
    atC (t.ren ρ) δ x = atC t (C.interp.ren ρ δ) x := step (.ren ρ t)

theorem at_wk (t : LTm S Γ L P) (γ : C.Env Γ) (b : C.Exit (.arr B)) (x : C.Arg P) :
    atC (C := C) (t.wk (B := B)) (γ, b) x = atC t γ x := by
  rw [LTm.wk, at_ren, Interp.ren_wk]
  rfl

theorem at_lam (r : Reg S (A :: Γ) L) (γ : C.Env Γ) (a : C.Exit (.arr A)) :
    atC (.lam r) γ a = atC (C := C) r (γ, a) .unit := step (.lam r)

theorem at_app (t : Lbl S Γ L (.arr A)) (v : Tm S .pure Γ A) (γ : C.Env Γ) :
    atC (.app t v) γ .unit = atC t γ (C.interp.interpP v γ) := step (.app t v)

theorem at_dispatch (t : Lbl S Γ L M) (v : Tm S .pure Γ M.erase) (γ : C.Env Γ) :
    atC (LTm.dispatch M v t) γ .unit = atC t γ (C.interp.interpP v γ) := by
  induction M generalizing Γ with
  | arr A => exact at_app t v γ
  | top => exact (C.interp.interpP v γ).elim
  | prod M N ih jh =>
    unfold LTm.dispatch
    cases hv : C.interp.interpP v γ with
    | inl a =>
      refine (step (.caseL _ _ _ hv)).trans ((ih _ _ _).trans ?_)
      simp only [Interp.interpP, Interp.var]
      change atC (C := C) (.fst (t.wk (B := M.erase))) (γ, a) a = _
      exact (step (.fst t.wk)).trans (at_wk (B := M.erase) t γ a (.inl a))
    | inr b =>
      refine (step (.caseR _ _ _ hv)).trans ((jh _ _ _).trans ?_)
      simp only [Interp.interpP, Interp.var]
      change atC (C := C) (.snd (t.wk (B := N.erase))) (γ, b) b = _
      exact (step (.snd t.wk)).trans (at_wk (B := N.erase) t γ b (.inr b))

end Silmaril.SSA.RegionExchange.Proofs
