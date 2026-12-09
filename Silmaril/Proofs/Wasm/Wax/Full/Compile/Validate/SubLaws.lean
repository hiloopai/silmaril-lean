module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs

public section

/-! # Subtyping of a well-formed type environment is a preorder -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

namespace TypeEnv
open Silmaril.Wasm.Wax.Full.Validate.TypeEnv

variable {E : TypeEnv}

theorem eqv_iff {x y : Nat} :
    E.eqv x y = true ↔ x < E.canon.size ∧ y < E.canon.size ∧ E.canon[x]! = E.canon[y]! := by
  simp [eqv, and_assoc]

theorem eqv_symm {x y : Nat} (h : E.eqv x y = true) : E.eqv y x = true := by
  rw [eqv_iff] at *; exact ⟨h.2.1, h.1, h.2.2.symm⟩

theorem eqv_trans {x y z : Nat} (h₁ : E.eqv x y = true) (h₂ : E.eqv y z = true) :
    E.eqv x z = true := by
  rw [eqv_iff] at *; exact ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩

theorem eqv_refl {x : Nat} (h : x < E.canon.size) : E.eqv x x = true := by
  rw [eqv_iff]; exact ⟨h, h, rfl⟩

theorem Up.trans {x y z : Nat} (h₁ : Up E x y) (h₂ : Up E y z) : Up E x z := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

theorem defSubN_sound : ∀ {n x y : Nat}, E.defSubN n x y = true → ∃ z, Up E x z ∧ E.eqv z y = true
  | 0, x, y, h => ⟨x, .refl x, h⟩
  | n + 1, x, y, h => by
    simp only [defSubN, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨x, .refl x, h⟩
    · split at h
      · rename_i s hs
        obtain ⟨z, hu, he⟩ := defSubN_sound h
        refine ⟨z, .step ?_ hu, he⟩
        simp [sup?, hs]
      · cases h

theorem sup?_some {x s : Nat} (h : E.sup? x = some s) :
    ∃ t, E.types[x]? = some t ∧ t.supertype = some s := by
  simp only [sup?] at h
  cases ht : E.types[x]? with
  | none => simp [ht] at h
  | some t => rw [ht] at h; exact ⟨t, rfl, h⟩

theorem defSubN_complete (W : E.Wf) {x z y : Nat} (hu : Up E x z) (he : E.eqv z y = true) :
    ∀ n, x ≤ n → E.defSubN (n + 1) x y = true := by
  induction hu with
  | refl x => intro n _; simp [defSubN, he]
  | @step x s z hs _ ih =>
    intro n hn
    have hlt := W.superLt _ _ hs
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨⟨typ, sup, fin, d, b⟩, ht, rfl⟩ := sup?_some hs
    have := ih he m (by omega)
    rw [defSubN]; simp only [ht, this, Bool.or_true]

theorem defSub_iff (W : E.Wf) {x y : Nat} :
    E.defSub x y = true ↔ ∃ z, Up E x z ∧ E.eqv z y = true :=
  ⟨defSubN_sound, fun ⟨_, hu, he⟩ => defSubN_complete W hu he x (Nat.le_refl _)⟩

/-- Equivalent types have equivalent supertype chains. -/
theorem Up.transport (W : E.Wf) {y z' : Nat} (hu : Up E y z') :
    ∀ {z}, E.eqv z y = true → ∃ z'', Up E z z'' ∧ E.eqv z'' z' = true := by
  induction hu with
  | refl y => intro z he; exact ⟨z, .refl z, he⟩
  | @step y s z' hs _ ih =>
    intro z he
    have hc := (W.coherent _ _ he).2
    rw [hs] at hc
    cases hz : E.sup? z with
    | none => simp [hz, supEqv] at hc
    | some s' =>
      simp only [hz, supEqv] at hc
      obtain ⟨z'', hu', he'⟩ := ih hc
      exact ⟨z'', .step hz hu', he'⟩

theorem defSub_trans (W : E.Wf) {x y w : Nat} (h₁ : E.defSub x y = true)
    (h₂ : E.defSub y w = true) : E.defSub x w = true := by
  rw [defSub_iff W] at *
  obtain ⟨z, hu, he⟩ := h₁
  obtain ⟨z', hu', he'⟩ := h₂
  obtain ⟨z'', hu'', he''⟩ := Up.transport W hu' he
  exact ⟨z'', Up.trans hu hu'', eqv_trans he'' he'⟩

theorem Up.kind (W : E.Wf) {x z : Nat} (h : Up E x z) : E.kindOf z = E.kindOf x := by
  induction h with
  | refl => rfl
  | step hs _ ih => rw [ih, W.superKind _ _ hs]

theorem defSub_kind (W : E.Wf) {x y : Nat} (h : E.defSub x y = true) :
    E.kindOf y = E.kindOf x := by
  obtain ⟨z, hu, he⟩ := (defSub_iff W).mp h
  rw [← (W.coherent _ _ he).1, Up.kind W hu]

theorem eqv_defSub (W : E.Wf) {x y : Nat} (h : E.eqv x y = true) : E.defSub x y = true :=
  (defSub_iff W).mpr ⟨x, .refl x, h⟩

/-! ## Abstract heap types -/

def absList : List (HeapType Nat) :=
  [.func, .noFunc, .exn, .noExn, .cont, .noCont, .extern, .noExtern, .any, .eq, .i31,
   .struct, .array, .none]

def defIdx : HeapType Nat → Option Nat
  | .type x | .exact x => some x
  | _ => none

theorem mem_absList {h : HeapType Nat} (hd : defIdx h = none) : h ∈ absList := by
  cases h <;> simp_all [defIdx, absList]

theorem absSub_trans_list : ∀ a ∈ absList, ∀ b ∈ absList, ∀ c ∈ absList,
    absSub a b = true → absSub b c = true → absSub a c = true := by decide

/-- The bottoms of the hierarchies that contain defined types. -/
def defBottoms : List (HeapType Nat) := [.none, .noFunc, .noCont]

theorem absSub_to_bottom : ∀ a ∈ absList, ∀ b ∈ defBottoms, absSub a b = true → a = b := by
  decide

/-- The abstract heap types above a defined type of kind `k`. -/
def upsOf : Nat → List (HeapType Nat)
  | 0 => [.func] | 1 => [.struct, .eq, .any] | 2 => [.array, .eq, .any] | 3 => [.cont]
  | _ => []

/-- The bottom below a defined type of kind `k`. -/
def botOf : Nat → HeapType Nat
  | 0 => .noFunc | 3 => .noCont | _ => .none

theorem kindOf_lt {x k : Nat} (h : E.kindOf x = some k) : k < 4 := by
  simp only [kindOf, Option.map_eq_some_iff] at h
  obtain ⟨t, -, rfl⟩ := h
  cases t.typ <;> simp [compKind]

theorem defAbs_iff {x : Nat} {b : HeapType Nat} :
    E.defAbs x b = true ↔ ∃ k, E.kindOf x = some k ∧ b ∈ upsOf k := by
  unfold defAbs kindOf
  cases ht : E.types[x]? with
  | none => simp
  | some t =>
    rcases t with ⟨typ, sup, fin, d, b'⟩
    cases typ <;> cases b <;> simp [compKind, upsOf]

theorem bottom?_eq {x : Nat} : E.bottom? x = (E.kindOf x).map botOf := by
  unfold bottom? top? kindOf
  cases ht : E.types[x]? with
  | none => simp
  | some t =>
    rcases t with ⟨typ, sup, fin, d, b'⟩
    cases typ <;> simp [compKind, botOf]

theorem ups_closed : ∀ k < 4, ∀ b ∈ upsOf k, ∀ c ∈ absList, absSub b c = true → c ∈ upsOf k := by
  decide

theorem bot_below_ups : ∀ k < 4, ∀ c ∈ upsOf k, absSub (botOf k) c = true := by decide

theorem bot_mem : ∀ k < 4, botOf k ∈ defBottoms := by decide

theorem ups_not_bottom : ∀ k < 4, ∀ b ∈ upsOf k, b ∉ defBottoms := by decide

theorem ups_abs : ∀ k < 4, ∀ b ∈ upsOf k, defIdx b = none := by decide

theorem defAbs_of_kind {x y : Nat} {b : HeapType Nat} (h : E.kindOf x = E.kindOf y) :
    E.defAbs x b = E.defAbs y b := by
  apply Bool.eq_iff_iff.mpr; simp only [defAbs_iff, h]

theorem bottom?_of_kind {x y : Nat} (h : E.kindOf x = E.kindOf y) : E.bottom? x = E.bottom? y := by
  simp only [bottom?_eq, h]

/-! ## Heap-type matching by shape -/

theorem heap_cases (h : HeapType Nat) :
    defIdx h = none ∨ (∃ x, h = .type x) ∨ (∃ x, h = .exact x) := by
  cases h <;> simp [defIdx]

theorem heapSub_abs_abs {a b : HeapType Nat} (ha : defIdx a = none) (hb : defIdx b = none) :
    E.heapSub a b = absSub a b := by
  cases a <;> cases b <;> simp_all [defIdx, heapSub]

theorem heapSub_abs_def {a : HeapType Nat} (ha : defIdx a = none) (y : Nat) :
    E.heapSub a (.type y) = (E.bottom? y == some a) ∧ E.heapSub a (.exact y) = (E.bottom? y == some a) := by
  cases a <;> simp_all [defIdx, heapSub]

theorem heapSub_def_abs {b : HeapType Nat} (hb : defIdx b = none) (x : Nat) :
    E.heapSub (.type x) b = E.defAbs x b ∧ E.heapSub (.exact x) b = E.defAbs x b := by
  cases b <;> simp_all [defIdx, heapSub]

/-- **Heap-type matching is transitive** in a well-formed environment. -/
theorem heapSub_trans (W : E.Wf) {a b c : HeapType Nat} (h₁ : E.heapSub a b = true)
    (h₂ : E.heapSub b c = true) : E.heapSub a c = true := by
  -- Facts about a defined type `y` and abstract `a` with `bottom? y = some a`.
  have botK : ∀ {y : Nat} {a : HeapType Nat}, (E.bottom? y == some a) = true →
      ∃ k, E.kindOf y = some k ∧ a = botOf k ∧ k < 4 := by
    intro y a h
    simp only [beq_iff_eq, bottom?_eq, Option.map_eq_some_iff] at h
    obtain ⟨k, hk, rfl⟩ := h
    exact ⟨k, hk, rfl, kindOf_lt hk⟩
  have absK : ∀ {x : Nat} {b : HeapType Nat}, E.defAbs x b = true →
      ∃ k, E.kindOf x = some k ∧ b ∈ upsOf k ∧ k < 4 := by
    intro x b h
    obtain ⟨k, hk, hb⟩ := defAbs_iff.mp h
    exact ⟨k, hk, hb, kindOf_lt hk⟩
  rcases heap_cases a with ha | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
  rcases heap_cases b with hb | ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
  rcases heap_cases c with hc | ⟨w, rfl⟩ | ⟨w, rfl⟩
  -- a abstract
  · rw [heapSub_abs_abs ha hb] at h₁; rw [heapSub_abs_abs hb hc] at h₂
    rw [heapSub_abs_abs ha hc]
    exact absSub_trans_list _ (mem_absList ha) _ (mem_absList hb) _ (mem_absList hc) h₁ h₂
  -- a abstract, b abstract, c defined: b is a bottom, so a = b
  · rw [heapSub_abs_abs ha hb] at h₁; rw [(heapSub_abs_def hb w).1] at h₂
    obtain ⟨k, -, rfl, hk⟩ := botK h₂
    obtain rfl := absSub_to_bottom _ (mem_absList ha) _ (bot_mem k hk) h₁
    rw [(heapSub_abs_def ha w).1]; exact h₂
  · rw [heapSub_abs_abs ha hb] at h₁; rw [(heapSub_abs_def hb w).2] at h₂
    obtain ⟨k, -, rfl, hk⟩ := botK h₂
    obtain rfl := absSub_to_bottom _ (mem_absList ha) _ (bot_mem k hk) h₁
    rw [(heapSub_abs_def ha w).2]; exact h₂
  -- a abstract, b = type y
  · rw [(heapSub_abs_def ha y).1] at h₁; rw [(heapSub_def_abs hc y).1] at h₂
    obtain ⟨k, hk, rfl, hk4⟩ := botK h₁
    obtain ⟨k', hk', hc', -⟩ := absK h₂
    rw [hk] at hk'; cases hk'
    rw [heapSub_abs_abs ha hc]; exact bot_below_ups k hk4 c hc'
  · rw [(heapSub_abs_def ha y).1] at h₁; simp only [heapSub] at h₂
    rw [(heapSub_abs_def ha w).1, bottom?_of_kind (defSub_kind W h₂)]; exact h₁
  · simp [heapSub] at h₂
  -- a abstract, b = exact y
  · rw [(heapSub_abs_def ha y).2] at h₁; rw [(heapSub_def_abs hc y).2] at h₂
    obtain ⟨k, hk, rfl, hk4⟩ := botK h₁
    obtain ⟨k', hk', hc', -⟩ := absK h₂
    rw [hk] at hk'; cases hk'
    rw [heapSub_abs_abs ha hc]; exact bot_below_ups k hk4 c hc'
  · rw [(heapSub_abs_def ha y).2] at h₁; simp only [heapSub] at h₂
    rw [(heapSub_abs_def ha w).1, bottom?_of_kind (defSub_kind W h₂)]; exact h₁
  · rw [(heapSub_abs_def ha y).2] at h₁; simp only [heapSub] at h₂
    rw [(heapSub_abs_def ha w).2, bottom?_of_kind (W.coherent _ _ (eqv_symm h₂)).1]; exact h₁
  -- a = type x
  · rw [(heapSub_def_abs hb x).1] at h₁; rw [heapSub_abs_abs hb hc] at h₂
    obtain ⟨k, hk, hb', hk4⟩ := absK h₁
    rw [(heapSub_def_abs hc x).1, defAbs_iff]
    exact ⟨k, hk, ups_closed k hk4 b hb' c (mem_absList hc) h₂⟩
  · rw [(heapSub_def_abs hb x).1] at h₁; rw [(heapSub_abs_def hb w).1] at h₂
    obtain ⟨k, -, hb', hk4⟩ := absK h₁
    obtain ⟨k', -, rfl, hk4'⟩ := botK h₂
    exact absurd (bot_mem k' hk4') (ups_not_bottom k hk4 _ hb')
  · rw [(heapSub_def_abs hb x).1] at h₁; rw [(heapSub_abs_def hb w).2] at h₂
    obtain ⟨k, -, hb', hk4⟩ := absK h₁
    obtain ⟨k', -, rfl, hk4'⟩ := botK h₂
    exact absurd (bot_mem k' hk4') (ups_not_bottom k hk4 _ hb')
  · simp only [heapSub] at h₁; rw [(heapSub_def_abs hc y).1] at h₂
    rw [(heapSub_def_abs hc x).1, defAbs_of_kind (defSub_kind W h₁).symm]; exact h₂
  · simp only [heapSub] at *; exact defSub_trans W h₁ h₂
  · simp [heapSub] at h₂
  · simp [heapSub] at h₁
  · simp [heapSub] at h₁
  · simp [heapSub] at h₁
  -- a = exact x
  · rw [(heapSub_def_abs hb x).2] at h₁; rw [heapSub_abs_abs hb hc] at h₂
    obtain ⟨k, hk, hb', hk4⟩ := absK h₁
    rw [(heapSub_def_abs hc x).2, defAbs_iff]
    exact ⟨k, hk, ups_closed k hk4 b hb' c (mem_absList hc) h₂⟩
  · rw [(heapSub_def_abs hb x).2] at h₁; rw [(heapSub_abs_def hb w).1] at h₂
    obtain ⟨k, -, hb', hk4⟩ := absK h₁
    obtain ⟨k', -, rfl, hk4'⟩ := botK h₂
    exact absurd (bot_mem k' hk4') (ups_not_bottom k hk4 _ hb')
  · rw [(heapSub_def_abs hb x).2] at h₁; rw [(heapSub_abs_def hb w).2] at h₂
    obtain ⟨k, -, hb', hk4⟩ := absK h₁
    obtain ⟨k', -, rfl, hk4'⟩ := botK h₂
    exact absurd (bot_mem k' hk4') (ups_not_bottom k hk4 _ hb')
  · simp only [heapSub] at h₁; rw [(heapSub_def_abs hc y).1] at h₂
    rw [(heapSub_def_abs hc x).2, defAbs_of_kind (defSub_kind W h₁).symm]; exact h₂
  · simp only [heapSub] at *; exact defSub_trans W h₁ h₂
  · simp [heapSub] at h₂
  · simp only [heapSub] at h₁; rw [(heapSub_def_abs hc y).2] at h₂
    rw [(heapSub_def_abs hc x).2, defAbs_of_kind (W.coherent _ _ h₁).1]; exact h₂
  · simp only [heapSub] at *; exact defSub_trans W (eqv_defSub W h₁) h₂
  · simp only [heapSub] at *; exact eqv_trans h₁ h₂

/-! ## Value types -/

theorem refSub_trans (W : E.Wf) {r s t : RefType Nat} (h₁ : E.refSub r s = true)
    (h₂ : E.refSub s t = true) : E.refSub r t = true := by
  simp only [refSub, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at *
  refine ⟨?_, heapSub_trans W h₁.2 h₂.2⟩
  rcases h₁.1 with h | h
  · exact .inl h
  · rcases h₂.1 with h' | h'
    · simp_all
    · exact .inr h'

theorem valSub_trans (W : E.Wf) {a b c : BValType} (h₁ : E.valSub a b = true)
    (h₂ : E.valSub b c = true) : E.valSub a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [valSub]
  exact refSub_trans W h₁ h₂

theorem closure_trans (W : E.Wf) {a b c : BValType} (h₁ : E.closure a b = true)
    (h₂ : E.closure b c = true) : E.closure a c = true := by
  simp only [closure, Bool.or_eq_true, beq_iff_eq] at *
  rcases h₁ with rfl | h₁
  · exact h₂
  · rcases h₂ with rfl | h₂
    · exact .inr h₁
    · exact .inr (valSub_trans W h₁ h₂)

theorem closure_nonNull {r s : RefType Nat} (h : E.closure (.ref r) (.ref s) = true) :
    E.closure (.ref ⟨false, r.typ⟩) (.ref ⟨false, s.typ⟩) = true := by
  simp only [closure, Bool.or_eq_true, beq_iff_eq, BValType, ValType.ref.injEq] at *
  rcases h with rfl | h
  · exact .inl rfl
  · right; simp_all [valSub, refSub]

theorem closure_refKind {u : BValType} {r : RefType Nat} (h : E.closure u (.ref r) = true) :
    ∃ r', u = .ref r' := by
  cases u <;> simp_all [closure, valSub]

theorem closure_numInv {u t : BValType} (ht : ∀ r, t ≠ .ref r) (h : E.closure u t = true) :
    u = t := by
  cases t
  case ref r => exact absurd rfl (ht r)
  all_goals cases u <;> simp_all [closure, valSub]

/-! ## Deciding well-formedness -/

theorem sup?_lt {x s : Nat} (h : E.sup? x = some s) : x < E.types.size := by
  obtain ⟨t, ht, -⟩ := sup?_some h
  exact (Array.getElem?_eq_some_iff.mp ht).1

theorem checkWf_iff : E.checkWf = true ↔ E.Wf := by
  simp only [checkWf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hs, hsup⟩, hco⟩
    refine ⟨hs, fun x s h => ?_, fun x s h => ?_, fun x y h => ?_⟩
    · have := hsup x (sup?_lt h); rw [h] at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
    · have := hsup x (sup?_lt h); rw [h] at this
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this; exact this.2
    · obtain ⟨hx, hy, -⟩ := eqv_iff.mp h
      rw [hs] at hx hy
      have := hco x hx y hy
      simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
      exact this
  · intro W
    refine ⟨⟨W.canonSize, fun x _ => ?_⟩, fun x _ y _ => ?_⟩
    · cases h : E.sup? x with
      | none => rfl
      | some s => simp [W.superLt _ _ h, W.superKind _ _ h]
    · cases h : E.eqv x y with
      | false => rfl
      | true =>
        obtain ⟨hk, hs⟩ := W.coherent _ _ h
        simp [hk, hs]

end TypeEnv

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
