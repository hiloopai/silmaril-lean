module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Names.Thms

public section

/-! # Structural well-formedness of accepted type sections: size, supertype order, kinds -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

theorem ebind_ok' {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

/-! ## `canonTable` gives every type a class -/

theorem canonStep_size (st : CanonSt) (g : BRecType) :
    (canonStep st g).tbl.size = st.tbl.size + g.size := by
  simp [canonStep]

theorem foldl_canonStep_size (gs : List BRecType) (st : CanonSt) :
    (gs.foldl canonStep st).tbl.size = st.tbl.size + (gs.map (·.size)).sum := by
  induction gs generalizing st with
  | nil => simp
  | cons g gs ih => simp [List.foldl, ih, canonStep_size]; omega

theorem flat_length (gs : List BRecType) :
    (gs.flatMap fun g => g.toList.map (·.2)).length = (gs.map (·.size)).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [ih]

theorem ofGroups_canonSize (gs : List BRecType) :
    (TypeEnv.ofGroups gs).canon.size = (TypeEnv.ofGroups gs).types.size := by
  simp [TypeEnv.ofGroups, canonTable, foldl_canonStep_size]

/-! ## Supertypes come earlier and have the same kind -/

theorem coreSuperOk_kind {E : TypeEnv} {s t : BSubType} (h : coreSuperOk E s t = true) :
    compKind s.typ = compKind t.typ := by
  rcases s with ⟨st, _, _, _, _⟩
  rcases t with ⟨tt, _, _, _, _⟩
  cases st <;> cases tt <;> simp_all [coreSuperOk, compKind]

/-- What `checkTypeDef` establishes about a supertype. -/
theorem checkTypeDef_super {E : TypeEnv} {stop x : Nat} {s : BSubType}
    (h : checkTypeDef E stop x s = .ok ()) :
    ∀ y, s.supertype = some y → y < x ∧ ∃ t, E.types[y]? = some t ∧
      compKind s.typ = compKind t.typ := by
  intro y hy
  by_cases h1 : (subIdx s).all (· < stop) = true
  · by_cases hlt : y < x
    · refine ⟨hlt, ?_⟩
      cases ht : E.types[y]? with
      | none =>
        simp [checkTypeDef, h1, hy, hlt, ht, throw, throwThe, MonadExceptOf.throw, bind,
          Except.bind] at h
      | some t =>
        refine ⟨t, rfl, coreSuperOk_kind (E := E) ?_⟩
        cases hc : coreSuperOk E s t
        · simp [checkTypeDef, h1, hy, hlt, ht, hc, throw, throwThe, MonadExceptOf.throw, bind,
            Except.bind] at h
        · rfl
    · simp [checkTypeDef, h1, hy, hlt, throw, throwThe, MonadExceptOf.throw, bind,
        Except.bind] at h
  · simp [checkTypeDef, h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- The supertype facts, for a type's position in the list it was checked in. -/
@[expose] def SuperFacts (E : TypeEnv) (x : Nat) (s : BSubType) : Prop :=
  ∀ y, s.supertype = some y → y < x ∧ ∃ t, E.types[y]? = some t ∧ compKind s.typ = compKind t.typ

theorem checkMembers_super {E : TypeEnv} {stop : Nat} :
    ∀ {x₀ : Nat} {ss : List BSubType}, checkMembers E stop x₀ ss = .ok () →
      ∀ j s, ss[j]? = some s → SuperFacts E (x₀ + j) s
  | _, [], _, j, s, hs => by simp at hs
  | x₀, s₀ :: ss, h, j, s, hs => by
    obtain ⟨u, h₁, h₂⟩ := ebind_ok' h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hs; subst hs
      exact checkTypeDef_super (by cases u; exact h₁)
    | succ j =>
      simp only [List.getElem?_cons_succ] at hs
      have := checkMembers_super h₂ j s hs
      rwa [show x₀ + 1 + j = x₀ + (j + 1) by omega] at this

theorem checkGroups_members {E : TypeEnv} {base : Nat} {g : BRecType} {gs : List BRecType}
    (h : checkGroups E base (g :: gs) = .ok ()) :
    checkMembers E (base + g.size) base (g.toList.map (·.2)) = .ok () ∧
      checkGroups E (base + g.size) gs = .ok () := by
  simp only [checkGroups] at h
  obtain ⟨u, h₁, h⟩ := ebind_ok' h
  refine ⟨by cases u; exact h₁, ?_⟩
  by_cases hd : checkRecGroupDescriptors base (g.map (·.2)) = true
  · simpa [hd, pure, Except.pure, bind, Except.bind] using h
  · simp [hd, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem checkGroups_super {E : TypeEnv} :
    ∀ {base : Nat} {gs : List BRecType}, checkGroups E base gs = .ok () →
      ∀ i s, (gs.flatMap fun g => g.toList.map (·.2))[i]? = some s → SuperFacts E (base + i) s
  | _, [], _, i, s, hs => by simp at hs
  | base, g :: gs, h, i, s, hs => by
    obtain ⟨hm, hr⟩ := checkGroups_members h
    rw [List.flatMap_cons, List.getElem?_append] at hs
    split at hs
    · exact checkMembers_super hm i s hs
    · rename_i hi
      have := checkGroups_super hr (i - g.size) s (by simpa using hs)
      simp only [List.length_map, Array.length_toList] at hi
      rwa [show base + g.size + (i - g.size) = base + i by omega] at this

theorem ofGroups_types_get (gs : List BRecType) (x : Nat) :
    (TypeEnv.ofGroups (gs.map eraseRec)).types[x]? =
      ((gs.map eraseRec).flatMap fun g => g.toList.map (·.2))[x]? := by
  simp only [TypeEnv.ofGroups, map_eraseRec_idem, List.getElem?_toArray]

/-- The three structural fields of `Wf`, from accepted type definitions. -/
theorem typeDefs_wf_parts {gs : List BRecType} (h : checkTypeDefs (gs.map eraseRec) = .ok ()) :
    let E := TypeEnv.ofGroups gs
    E.canon.size = E.types.size ∧ (∀ x s, E.sup? x = some s → s < x) ∧
      (∀ x s, E.sup? x = some s → E.kindOf s = E.kindOf x) := by
  intro E
  have hE : E = TypeEnv.ofGroups (gs.map eraseRec) := (ofGroups_eraseRec gs).symm
  have hg := checkGroups_super (E := TypeEnv.ofGroups (gs.map eraseRec)) (base := 0) h
  have facts : ∀ x s, E.sup? x = some s → ∃ t, E.types[x]? = some t ∧ t.supertype = some s ∧
      SuperFacts E x t := by
    intro x s hs
    simp only [TypeEnv.sup?] at hs
    cases ht : E.types[x]? with
    | none => simp [ht] at hs
    | some t =>
      rw [ht] at hs
      refine ⟨t, rfl, hs, ?_⟩
      have := hg x t (by rw [← ofGroups_types_get, ← hE]; exact ht)
      rw [← hE] at this; simpa using this
  refine ⟨ofGroups_canonSize gs, fun x s hs => ?_, fun x s hs => ?_⟩
  · obtain ⟨t, -, hst, hf⟩ := facts x s hs
    exact (hf s hst).1
  · obtain ⟨t, ht, hst, hf⟩ := facts x s hs
    obtain ⟨-, t', ht', hk⟩ := hf s hst
    simp [TypeEnv.kindOf, ht, ht', hk]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
