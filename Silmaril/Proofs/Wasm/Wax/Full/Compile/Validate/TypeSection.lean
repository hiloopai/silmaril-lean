module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSection.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Types.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Names.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Obligations.Thms

public section

/-! # The type-section checker decides `TypeSectionOk` -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

/-- `TypeDefOk` with the extension leaves as their `Bool` checkers. -/
theorem typeDefOk_iff_checks {E : TypeEnv} {stop x : Nat} {s : BSubType} :
    TypeDefOk E stop x s ↔ (subIdx s).all (· < stop) = true ∧
      (∀ y, s.supertype = some y → y < x ∧ ∃ t, E.types[y]? = some t ∧ coreSuperOk E s t = true) ∧
      checkContDef E.types s = true ∧ checkSuperExt E.types E.defSub s = true := by
  rw [checkContDef_iff, checkSuperExt_iff, List.all_eq_true]
  constructor
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨fun y hy => by simpa using a y hy, fun y hy => ⟨b y hy, c y hy⟩, d, e⟩
  · rintro ⟨a, bc, d, e⟩
    exact ⟨fun y hy => by simpa using a y hy, fun y hy => (bc y hy).1,
      fun y hy => (bc y hy).2, d, e⟩

theorem checkTypeDef_ok_iff {E : TypeEnv} {stop x : Nat} {s : BSubType} :
    checkTypeDef E stop x s = .ok () ↔ TypeDefOk E stop x s := by
  rw [typeDefOk_iff_checks]
  unfold checkTypeDef
  by_cases h1 : (subIdx s).all (· < stop) = true
  · by_cases hc : checkContDef E.types s = true <;>
    by_cases he : checkSuperExt E.types E.defSub s = true <;>
    · cases hs : s.supertype with
      | none =>
        simp [h1, hc, he, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
          Except.pure]
      | some y =>
        by_cases hlt : y < x
        · cases ht : E.types[y]? with
          | none =>
            simp [h1, hc, he, hlt, ht, throw, throwThe, MonadExceptOf.throw, bind,
              Except.bind]
          | some t =>
            by_cases hco : coreSuperOk E s t = true <;>
            simp [h1, hc, he, hlt, ht, hco, throw, throwThe, MonadExceptOf.throw, bind,
              Except.bind, pure, Except.pure]
        · simp [h1, hc, he, hlt, throw, throwThe, MonadExceptOf.throw, bind,
            Except.bind]
  · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

theorem checkMembers_ok_iff {E : TypeEnv} {stop : Nat} :
    ∀ {x : Nat} {ss : List BSubType}, checkMembers E stop x ss = .ok () ↔
      ∀ j (h : j < ss.length), TypeDefOk E stop (x + j) ss[j]
  | _, [] => by simp [checkMembers]
  | x, s :: ss => by
    have ih := checkMembers_ok_iff (E := E) (stop := stop) (x := x + 1) (ss := ss)
    have hd := checkTypeDef_ok_iff (E := E) (stop := stop) (x := x) (s := s)
    simp only [checkMembers]
    constructor
    · intro h
      cases h₁ : checkTypeDef E stop x s with
      | error e => rw [h₁] at h; cases h
      | ok u =>
        rw [h₁] at h
        cases u
        intro j hj
        cases j with
        | zero => exact hd.1 h₁
        | succ j =>
          have := ih.1 h j (by simpa using hj)
          simpa [show x + (j + 1) = x + 1 + j by omega] using this
    · intro h
      rw [hd.2 (h 0 (by simp))]
      exact ih.2 fun j hj => by
        have := h (j + 1) (by simpa using hj)
        simp only [List.getElem_cons_succ] at this
        rwa [show x + 1 + j = x + (j + 1) by omega]

theorem checkGroups_ok_iff {E : TypeEnv} :
    ∀ {base : Nat} {gs : List BRecType}, checkGroups E base gs = .ok () ↔ GroupsOk E base gs
  | _, [] => by simp [checkGroups, GroupsOk]
  | base, g :: gs => by
    have ih := checkGroups_ok_iff (E := E) (base := base + g.size) (gs := gs)
    have hm := checkMembers_ok_iff (E := E) (stop := base + g.size) (x := base)
      (ss := g.toList.map (·.2))
    simp only [checkGroups, GroupsOk]
    have hm' : checkMembers E (base + g.size) base (g.toList.map (·.2)) = .ok () ↔
        ∀ j (h : j < g.size), TypeDefOk E (base + g.size) (base + j) g[j].2 := by
      rw [hm]; simp
    rw [← hm', ← checkRecGroupDescriptors_iff, ← ih]
    cases h₁ : checkMembers E (base + g.size) base (g.toList.map (·.2)) with
    | error e => simp [bind, Except.bind]
    | ok u =>
      cases u
      by_cases hd : checkRecGroupDescriptors base (g.map (·.2)) = true
      · simp [hd, bind, Except.bind]
      · simp [hd, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

theorem checkTypes_ok_iff (gs : List BRecType) : checkTypes gs = .ok () ↔ TypeSectionOk gs := by
  rw [checkTypes_eq_checkTypeDefs, checkTypeDefs, checkGroups_ok_iff, TypeSectionOk,
    ofGroups_eraseRec]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
