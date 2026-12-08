module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubtypeDecl.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Thms

public section

/-! # Abstract heap-type subtyping, declaratively: proofs -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.SubtypeDecl

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

/-- The table is transitive. -/
theorem absSub_trans {a b c : HeapType Nat} (h₁ : absSub a b = true) (h₂ : absSub b c = true) :
    absSub a c = true := by
  cases a <;> cases b <;> simp [absSub] at h₁ <;> cases c <;> simp [absSub] at h₂ ⊢

theorem absSub_of_AbsSub {a b : HeapType Nat} (h : AbsSub a b) : absSub a b = true := by
  induction h with
  | refl ha => rename_i a; cases a <;> simp_all [absSub, AbsHeap]
  | trans _ _ ih₁ ih₂ => exact absSub_trans ih₁ ih₂
  | _ => rfl

theorem AbsSub_of_absSub {a b : HeapType Nat} (h : absSub a b = true) : AbsSub a b := by
  have r : ∀ {a : HeapType Nat}, AbsHeap a → AbsSub a a := fun h => .refl h
  cases a <;> cases b <;> simp [absSub] at h
  all_goals first
    | exact r trivial
    | exact .eqAny | exact .i31Eq | exact .structEq | exact .arrayEq
    | exact .noneI31 | exact .noneStruct | exact .noneArray
    | exact .noFunc | exact .noExtern | exact .noExn | exact .noCont
    | exact .trans .i31Eq .eqAny
    | exact .trans .structEq .eqAny
    | exact .trans .arrayEq .eqAny
    | exact .trans .noneStruct .structEq
    | exact .trans (.trans .noneStruct .structEq) .eqAny

theorem absSub_iff {a b : HeapType Nat} : absSub a b = true ↔ AbsSub a b :=
  ⟨AbsSub_of_absSub, absSub_of_AbsSub⟩

theorem defSubN_complete {E : TypeEnv} {x z y : Nat} (hu : TypeEnv.Up E x z)
    (he : E.eqv z y = true) : Descends E x → ∀ n, x ≤ n → E.defSubN (n + 1) x y = true := by
  induction hu with
  | refl x => intro _ n _; simp [TypeEnv.defSubN, he]
  | @step x s z hs _ ih =>
    intro hd n hn
    cases hd with
    | top h => rw [h] at hs; cases hs
    | @up _ s' h hlt hd' =>
      rw [hs] at h; cases h
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have := ih he hd' m (by omega)
      simp only [TypeEnv.sup?] at hs
      cases ht : E.types[x]? with
      | none => simp [ht] at hs
      | some t =>
        rw [ht] at hs
        rcases t with ⟨typ, sup, fin, d, b⟩
        simp only [Option.bind_eq_bind, Option.bind_some] at hs; subst hs
        rw [TypeEnv.defSubN]; simp [ht, this]

theorem defSub_iff_of_descends {E : TypeEnv} {x y : Nat} (hd : Descends E x) :
    E.defSub x y = true ↔ ∃ z, TypeEnv.Up E x z ∧ E.eqv z y = true :=
  ⟨TypeEnv.defSubN_sound, fun ⟨_, hu, he⟩ => defSubN_complete hu he hd x (Nat.le_refl _)⟩

theorem descends_of_superLt {E : TypeEnv} (hlt : ∀ x s, E.sup? x = some s → s < x) :
    ∀ x, Descends E x := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    cases hs : E.sup? x with
    | none => exact .top hs
    | some s => exact .up hs (hlt x s hs) (ih s (hlt x s hs))

theorem descends_of_checkTypes {gs : List BRecType} (h : checkTypes gs = .ok ()) :
    ∀ x, Descends (TypeEnv.ofGroups gs) x := by
  have hw : (TypeEnv.ofGroups gs).checkWf = true := by
    unfold checkTypes at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · cases hc : (TypeEnv.ofGroups gs).checkWf
      · simp [hc, throw, throwThe, MonadExceptOf.throw] at h
      · rfl
  have W := (TypeEnv.checkWf_iff _).mp hw
  exact descends_of_superLt W.superLt

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.SubtypeDecl
