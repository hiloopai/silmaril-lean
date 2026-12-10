module

public import Silmaril.Logic.Lem.Core.Defs

public section

namespace Silmaril.Logic.Lem.Core.Proofs

variable {F G H : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n}

theorem map_id (t : Term F Γ a) : t.map (Hom.id F) = t := by
  induction t <;> simp only [Term.map, *] <;> rfl

theorem map_comp (f : Hom F G) (g : Hom G H) (t : Term F Γ a) :
    t.map (f.comp g) = (t.map f).map g := by
  induction t <;> simp only [Term.map, *] <;> rfl

theorem erase_map (f : Hom F G) (t : Term F Γ a) : (t.map f).erase = t.erase.map f := by
  induction t <;> simp only [Term.map, Linked.map, Term.erase, *]

theorem eval_map [TypeModel] (f : Hom F G) (M : Model G) (δ : TyEnv n) (t : Term F Γ a) (ρ : Env δ Γ) :
    (t.map f).eval M δ ρ = t.eval (M.reduct f) δ ρ := by
  induction t <;> simp only [Term.map, Term.eval, *] <;> rfl

theorem typed_of_map (f : Hom F G) (l : Linked F n d) (h : HasType G Γ (l.map f) a) :
    HasType F Γ l a := by
  induction l generalizing a with
  | var i => cases h; exact .var i
  | global r => cases h; exact .global r
  | bool b => cases h; exact .bool b
  | lam _ _ ih => cases h with | lam hb => exact .lam (ih hb)
  | app _ _ ihf ihx => cases h with | app hf hx => exact .app (ihf hf) (ihx hx)

private theorem ref_map_injective (f : Hom F G) (hf : ∀ s, Function.Injective (f s)) :
    Function.Injective (Ref.map (n := n) f) := by
  rintro ⟨s, x, σ⟩ ⟨t, y, τ⟩ h
  have e : s = t := congrArg Ref.scheme h
  subst t
  simp only [Ref.map, Ref.mk.injEq, heq_eq_eq, true_and] at h
  rw [hf s h.1, h.2]

theorem linked_map_injective (f : Hom F G) (hf : ∀ s, Function.Injective (f s)) :
    Function.Injective (Linked.map (n := n) (d := d) f) := by
  intro t u e
  induction t <;> cases u <;> simp only [Linked.map, reduceCtorEq] at e
  case var.var => exact congrArg Linked.var (Linked.var.inj e)
  case global.global => exact congrArg Linked.global (ref_map_injective f hf (Linked.global.inj e))
  case bool.bool => exact congrArg Linked.bool (Linked.bool.inj e)
  case lam.lam a t ih b u =>
    obtain ⟨rfl, h⟩ := Linked.lam.inj e
    exact congrArg (Linked.lam a) (ih h)
  case app.app _ _ ihf ihx _ _ =>
    obtain ⟨h, k⟩ := Linked.app.inj e
    rw [ihf h, ihx k]

end Silmaril.Logic.Lem.Core.Proofs
