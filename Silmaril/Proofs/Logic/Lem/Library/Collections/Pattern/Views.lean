module

public import Silmaril.Logic.Lem.Library.Collections.Pattern.Terms
public import Silmaril.Logic.Lem.Library.Collections.Catalog.Thms

/-! # Membership and uniqueness laws for Set pattern heads -/

namespace Silmaril.Logic.Lem.Library.Collections.Patterns.Proofs
open Core Pattern

variable {D : TypeModel} {lib : Supply D} {F : Fragment} {M : Model F}
  {h : Carriers D} (k : Kit h lib M)
  {n d : Nat} {Γ : Ctx n d} {a b : Ty n} (δ : TyEnv n) (ρ : Env δ Γ)

private theorem value_eq {o : Op} {v : o.Value D} (e : lib o = some v) (u : (lib o).isSome) :
    (lib o).get u = v := Option.some.inj ((Option.some_get u).trans e)

public theorem empty_eval :
    h.elts δ a ((k.empty a).eval M δ ρ) = ∅ := by
  simp only [Kit.empty, Term.eval]
  erw [k.imports.eval]
  change h.elts δ a ((lib .empty).get (by rw [k.laws.empty]; rfl) (fun _ => a.denote δ)) = ∅
  erw [value_eq (v := (h.executable .hol none .empty).get rfl) k.laws.empty]
  exact h.empty_eq .hol none (fun _ => a.denote δ)

public theorem make_eval (x : Val δ a) :
    h.elts δ a ((k.make a).value M δ x) = {x} := by
  simp only [Kit.make, Term.value, Term.eval]
  erw [k.imports.eval]
  let env : Env δ (Ctx.push Fin.elim0 a) := Env.push (fun i => i.elim0) x
  change h.elts δ a ((lib .insert).get (by rw [k.laws.insert]; rfl) (fun _ => a.denote δ) x ((k.empty a).eval M δ env)) = {x}
  erw [value_eq k.laws.insert]
  erw [h.insert_eq, empty_eval]
  exact Set.union_empty _

public theorem dispatch (s : Term F Γ (set a)) (e : Term F Γ b) (one : Term F Γ (.arr a b))
    (many : Term F Γ b) :
    (k.dispatch s e one many).eval M δ ρ =
      Sets.cases (h.elts δ a (s.eval M δ ρ)) (e.eval M δ ρ) (one.eval M δ ρ) (many.eval M δ ρ) := by
  simp only [Kit.dispatch, Term.eval]
  erw [k.imports.eval]
  change (lib .cases).get (by rw [k.laws.cases]; rfl) (fun i => (args₂ a b i).denote δ) _ _ _ _ = _
  erw [value_eq k.laws.cases]
  rfl

private theorem injective : Function.Injective (h.elts δ a) :=
  fun _ _ eq => by simpa only [Carriers.encode_elts] using congrArg (h.encode δ a) eq

public theorem is_empty (s : Term F Γ (set a)) :
    (k.test false s).eval M δ ρ = true ↔ h.elts δ a (s.eval M δ ρ) = ∅ := by
  rw [Kit.test, dispatch]
  change Sets.cases _ true (fun _ => false) false = true ↔ _
  unfold Sets.cases
  split <;> simp_all

public theorem empty_test (s : Term F Γ (set a)) :
    (k.test false s).eval M δ ρ = true ↔ s.eval M δ ρ = (k.empty a).value M δ := by
  rw [is_empty, ← (injective (h := h) (a := a) δ).eq_iff]
  unfold Term.value
  rw [empty_eval]

private theorem split_singleton {α : Type} (u : Set α) (x off : α) :
    (Sets.cases u false (fun _ => true) false = true ∧ Sets.cases u off id off = x) ↔ u = {x} := by
  by_cases e : u = ∅
  · subst u
    simp [Sets.cases_empty]
  by_cases s : ∃ y, u = {y}
  · obtain ⟨y, rfl⟩ := s
    simp [Sets.cases_singleton]
  · rw [Sets.cases_many _ _ _ e s]
    exact ⟨fun h => Bool.noConfusion h.1, fun h => (s ⟨x, h⟩).elim⟩

public theorem is_singleton (s : Term F Γ (set a)) (off : Term F Γ a) (x : Val δ a) :
    ((k.test true s).eval M δ ρ = true ∧ (k.pick s off).eval M δ ρ = x) ↔
      h.elts δ a (s.eval M δ ρ) = {x} := by
  rw [Kit.test, Kit.pick, dispatch, dispatch]
  exact split_singleton _ x (off.eval M δ ρ)

public theorem singleton_test (s : Term F Γ (set a)) (off : Term F Γ a) (x : Val δ a) :
    s.eval M δ ρ = (k.make a).value M δ x ↔
      (k.test true s).eval M δ ρ = true ∧ (k.pick s off).eval M δ ρ = x := by
  rw [is_singleton, ← (injective (h := h) (a := a) δ).eq_iff, make_eval]

end Silmaril.Logic.Lem.Library.Collections.Patterns.Proofs
