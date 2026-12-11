module

public import Silmaril.Logic.Lem.Pattern.Optional.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Optional.Proofs

open Core

variable (o : Optional) {I : TypeModel} (h : o.decl.Realizes I)
  {n d : Nat} {Γ : Ctx n d} (δ : TyEnv n) (a b : Ty n)

theorem cases_empty (ρ : Env δ Γ) (v : Val δ b) (f : Val δ a → Val δ b) :
    (o.casesOp a b).eval h.model δ ρ v f (o.emptyValue h δ a) = v := by
  change o.decl.cases _ (h.unpack (h.pack _)) = _
  erw [h.unpack_pack]
  rfl

theorem cases_wrap (ρ : Env δ Γ) (v : Val δ b) (f : Val δ a → Val δ b) (y : Val δ a) :
    (o.casesOp a b).eval h.model δ ρ v f (o.wrap h δ a y) = f y := by
  change o.decl.cases _ (h.unpack (h.pack _)) = _
  erw [h.unpack_pack]
  rfl

theorem cases (x : Val δ (o.ty a)) : x = o.emptyValue h δ a ∨ ∃ y, x = o.wrap h δ a y := by
  erw [← h.pack_unpack x]
  generalize h.unpack x = t
  cases t with
  | mk label children =>
    obtain ⟨i, p⟩ := label
    rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
    · left
      change h.pack (o.decl.node (0 : Fin 2) p children) = h.pack (o.decl.node _ _ _)
      apply congrArg h.pack
      apply o.decl.node_inj.mpr
      exact ⟨funext fun i => i.elim0, funext fun i => i.elim0⟩
    · right
      refine ⟨p (0 : Fin 1), ?_⟩
      change h.pack (o.decl.node (1 : Fin 2) p children) = h.pack (o.decl.node _ _ _)
      apply congrArg h.pack
      apply o.decl.node_inj.mpr
      exact ⟨funext fun i => Fin.cases rfl (fun j => j.elim0) i, funext fun i => i.elim0⟩

variable {F : Fragment} {M : @Model I F} (A : Includes M h.model)
  (ρ : Env δ Γ) (u : Term F Γ (o.ty a))

private theorem test_eval (tag : Bool) :
    (o.test h a A tag u).eval M δ ρ =
      (o.casesOp a .bool).eval h.model δ ρ (!tag) (fun _ => tag) (u.eval M δ ρ) := by
  simp only [test, Term.eval, Includes.eval]

theorem empty_law :
    (o.test h a A false u).eval M δ ρ = true ↔
      u.eval M δ ρ = ((o.absent a).map A.hom).value M δ := by
  simp only [test_eval, Term.value, Includes.eval]
  change _ ↔ u.eval M δ ρ = o.emptyValue h δ a
  constructor
  · intro ht
    rcases cases o h δ a (u.eval M δ ρ) with he | ⟨y, he⟩
    · exact he
    · erw [he, cases_wrap] at ht; cases ht
  · intro he
    erw [he, cases_empty]; rfl

theorem present_law (otherwise : Default F a) (y : Val δ a) :
    (Shape.ctor ((o.present a).map A.hom)).rel M δ (u.eval M δ ρ) y ↔
      (o.test h a A true u).eval M δ ρ = true ∧ (o.select h a A otherwise u).eval M δ ρ = y := by
  simp only [Shape.rel, Term.value, test_eval, select, Term.eval, Includes.eval]
  change u.eval M δ ρ = o.wrap h δ a y ↔ _
  constructor
  · intro he
    erw [he, cases_wrap, cases_wrap]; exact ⟨rfl, rfl⟩
  · rintro ⟨ht, hy⟩
    rcases cases o h δ a (u.eval M δ ρ) with he | ⟨v, he⟩
    · erw [he, cases_empty] at ht; cases ht
    · erw [he, cases_wrap] at hy
      exact he.trans (congrArg _ hy)

variable {obs : @Observations I} (ok : o.Tracks h (obs := obs))

include ok in
theorem bits_empty : observe δ (o.ty a) (o.emptyValue h δ a) = Bits.zero := by
  change @Observations.named I obs o.decl.head Fin.elim0 _ _ _ = _
  erw [ok]
  change o.bits _ (h.unpack (h.pack _)) = _
  erw [h.unpack_pack]
  rfl

include ok in
theorem bits_present (y : Val δ a) :
    observe δ (o.ty a) (o.wrap h δ a y) = Bits.node true (observe δ a y) Bits.zero := by
  change @Observations.named I obs o.decl.head Fin.elim0 _ _ _ = _
  erw [ok]
  change o.bits _ (h.unpack (h.pack _)) = _
  erw [h.unpack_pack]
  rfl

include ok in
theorem empty_route (x : Val δ (o.ty a)) (hx : observe δ (o.ty a) x [] = false) :
    x = ((o.absent a).map A.hom).value M δ := by
  rcases cases o h δ a x with e | ⟨y, e⟩
  · simp only [Term.value, Includes.eval]; exact e
  · rw [e, bits_present o h δ a ok] at hx
    cases hx

include ok in
theorem present_route (x : Val δ (o.ty a)) (hx : observe δ (o.ty a) x [] = true) :
    ∃ y, x = ((o.present a).map A.hom).value M δ y ∧
      ∀ p, observe δ a y p = observe δ (o.ty a) x (false :: p) := by
  rcases cases o h δ a x with e | ⟨y, e⟩
  · rw [e, bits_empty o h δ a ok] at hx
    cases hx
  · refine ⟨y, ?_, ?_⟩
    · simp only [Term.value, Includes.eval]; exact e
    · rw [e, bits_present o h δ a ok]
      exact fun _ => rfl

end Silmaril.Logic.Lem.Pattern.Optional.Proofs
