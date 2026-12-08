module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeDefs.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Types.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Thms

public section

/-! # Declarative type-definition rules: checker proofs -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeDefs

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

theorem typeDefOk_iff {E : TypeEnv} {stop x : Nat} {s : BSubType} :
    TypeDefOk E stop x s ↔ (∀ y ∈ subIdx s, y < stop) ∧
      (∀ y, s.supertype = some y → y < x ∧ ∃ t, E.types[y]? = some t ∧ coreSuperOk E s t = true) ∧
      ContDefOk E.types s ∧ SuperExtOk E.types E.defSub s :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

theorem checkTypeDef_ok_iff {E : TypeEnv} {stop x : Nat} {s : BSubType} :
    checkTypeDef E stop x s = .ok () ↔ TypeDefOk E stop x s := by
  rw [typeDefOk_iff, ← checkContDef_iff, ← checkSuperExt_iff]
  have hb : (∀ y ∈ subIdx s, y < stop) ↔ ((subIdx s).all (· < stop) = true) := by
    simp [List.all_eq_true]
  rw [hb]
  unfold checkTypeDef
  cases h1 : (subIdx s).all (· < stop) <;>
  cases h2 : checkContDef E.types s <;> cases h3 : checkSuperExt E.types E.defSub s <;>
  cases hs : s.supertype <;>
  simp_all [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  all_goals
    split
    · split <;> (try split) <;> simp_all
    · simp_all
      try (intro h; omega)

theorem checkMembers_ok_iff {E : TypeEnv} {stop : Nat} :
    ∀ (x : Nat) (ss : List BSubType), checkMembers E stop x ss = .ok () ↔
      ∀ i (h : i < ss.length), TypeDefOk E stop (x + i) ss[i]
  | x, [] => by simp [checkMembers]
  | x, s :: ss => by
    have ih := checkMembers_ok_iff (E := E) (stop := stop) (x + 1) ss
    have hd := checkTypeDef_ok_iff (E := E) (stop := stop) (x := x) (s := s)
    simp only [checkMembers, bind, Except.bind]
    cases h : checkTypeDef E stop x s with
    | error e =>
      simp only [reduceCtorEq, false_iff]
      intro hall
      have h0 : TypeDefOk E stop (x + 0) (s :: ss)[0] := hall 0 (by simp)
      have := hd.mpr (by simpa using h0)
      rw [h] at this; cases this
    | ok u =>
      cases u
      rw [ih]
      have h0 := hd.mp h
      constructor
      · intro hr i hi
        cases i with
        | zero => simpa using h0
        | succ i =>
          have := hr i (by simp at hi; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
      · intro hr i hi
        have := hr (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

theorem checkGroups_ok_iff {E : TypeEnv} :
    ∀ (base : Nat) (gs : List BRecType), checkGroups E base gs = .ok () ↔ GroupsOk E base gs
  | base, [] => by simp [checkGroups, GroupsOk]
  | base, g :: gs => by
    have ih := checkGroups_ok_iff (E := E) (base + g.size) gs
    have hm := checkMembers_ok_iff (E := E) (stop := base + g.size) base (g.toList.map (·.2))
    have hd := checkRecGroupDescriptors_iff (base := base) (g := g.map (·.2))
    have hmem : (∀ (i : Nat) (h : i < (g.toList.map (·.2)).length),
        TypeDefOk E (base + g.size) (base + i) (g.toList.map (·.2))[i]) ↔
        ∀ (i : Nat) (h : i < g.size), TypeDefOk E (base + g.size) (base + i) g[i].2 := by
      simp
    rw [hmem] at hm
    simp only [checkGroups, GroupsOk, bind, Except.bind]
    cases h1 : checkMembers E (base + g.size) base (g.toList.map (·.2)) with
    | error e =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro hall; have := hm.mpr hall; rw [h1] at this; cases this
    | ok u =>
      have h1' := hm.mp h1
      cases h2 : checkRecGroupDescriptors base (g.map (·.2)) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
          reduceCtorEq, false_iff, not_and]
        intro _ hr; have := hd.mpr hr; rw [h2] at this; cases this
      | true =>
        simp only [↓reduceIte]
        rw [ih]
        exact ⟨fun h => ⟨h1', hd.mp h2, h⟩, fun h => h.2.2⟩

theorem checkTypeDefs_ok_iff {gs : List BRecType} :
    checkTypeDefs gs = .ok () ↔ TypeDefsOk gs :=
  checkGroups_ok_iff 0 gs

theorem checkTypes_ok_iff {gs : List BRecType} :
    checkTypes gs = .ok () ↔ TypeDefsOk (gs.map eraseRec) ∧ (TypeEnv.ofGroups gs).Wf := by
  rw [← checkTypeDefs_ok_iff, ← TypeEnv.checkWf_iff]
  unfold checkTypes
  simp only [bind, Except.bind]
  cases h1 : checkTypeDefs (gs.map eraseRec) with
  | error e => simp
  | ok u =>
    cases h2 : (TypeEnv.ofGroups gs).checkWf <;>
      simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeDefs
