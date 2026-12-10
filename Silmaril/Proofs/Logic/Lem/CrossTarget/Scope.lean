module

public import Silmaril.Logic.Lem.CrossTarget.Scope

namespace Silmaril.Logic.Lem.CrossTarget.Proofs
open Elaboration

private theorem entry {vs : List (String × Key)} {x k} (h : vs.lookup x = some k) : (x, k) ∈ vs := by
  obtain ⟨a, b, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  exact List.mem_append_right _ (.head _)

private theorem values {a b} (h : sameValues a b) (x : String) : a.lookup x = b.lookup x := by
  simp only [sameValues, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with rfl | h
  · rfl
  · by_cases ha : a.lookup x = none
    · by_cases hb : b.lookup x = none
      · exact ha.trans hb.symm
      · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hb
        exact h _ (List.mem_append_right _ (entry hk))
    · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp ha
      exact h _ (List.mem_append_left _ (entry hk))

private theorem modules {a b} (h : sameModules a b) (x : String) :
    (a.lookup x = none ∧ b.lookup x = none) ∨
    ∃ u v, a.lookup x = some u ∧ b.lookup x = some v ∧ sameScope u v := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .inl ⟨rfl, rfl⟩
    | cons => simp [sameModules] at h
  | cons p ps ih =>
    rcases p with ⟨y, m⟩
    cases b with
    | nil => simp [sameModules] at h
    | cons q qs =>
      rcases q with ⟨z, n⟩
      simp only [sameModules, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, child⟩, rest⟩ := h
      rw [List.lookup_cons, List.lookup_cons]
      cases x == y
      · exact ih rest
      · exact .inr ⟨m, n, rfl, rfl, child⟩

private theorem parts {a b} (h : sameScope a b) :
    a.identity = b.identity ∧ sameValues a.values b.values ∧ a.symbols.types = b.symbols.types ∧
    a.symbols.typeBindings = b.symbols.typeBindings ∧ a.symbols.constructors = b.symbols.constructors ∧
    sameModules a.modules b.modules := by
  cases a; cases b
  simpa only [Namespace.identity, Namespace.values, Namespace.symbols, Namespace.modules,
    sameScope, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

public theorem resolves {a b} (h : sameScope a b) (xs k : Key) :
    a.Resolves xs k ↔ b.Resolves xs k := by
  induction xs generalizing a b with
  | nil => constructor <;> intro r <;> cases r
  | cons x xs ih =>
    obtain ⟨_, hv, _, _, _, hm⟩ := parts h
    have eq := values hv x
    constructor
    · intro r
      cases r with
      | value v => exact .value (eq.symm.trans v)
      | child v m child =>
        rcases modules hm x with ⟨no, _⟩ | ⟨u, w, pu, pw, hw⟩
        · rw [no] at m; cases m
        · cases Option.some.inj (pu.symm.trans m)
          exact .child (eq.symm.trans v) pw ((ih hw).mp child)
    · intro r
      cases r with
      | value v => exact .value (eq.trans v)
      | child v m child =>
        rcases modules hm x with ⟨_, no⟩ | ⟨u, w, pu, pw, hw⟩
        · rw [no] at m; cases m
        · cases Option.some.inj (pw.symm.trans m)
          exact .child (eq.trans v) pu ((ih hw).mpr child)

public theorem symbols {a b} (h : sameScope a b) (xs : Key) :
    a.typeAt xs = b.typeAt xs ∧ a.typeBindingAt xs = b.typeBindingAt xs ∧
      a.constructorAt xs = b.constructorAt xs := by
  induction xs generalizing a b with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨_, hv, ht, hb, hc, hm⟩ := parts h
    have eq := values hv x
    cases xs with
    | nil => simp [Namespace.typeAt, Namespace.typeBindingAt, Namespace.constructorAt, ht, hb, hc, eq]
    | cons y ys =>
      rcases modules hm x with ⟨ha, hb'⟩ | ⟨u, w, ha, hb', hw⟩
      · simp [Namespace.typeAt, Namespace.typeBindingAt, Namespace.constructorAt, ha, hb', eq]
      · obtain ⟨ta, tb, tc⟩ := ih hw
        simp [Namespace.typeAt, Namespace.typeBindingAt, Namespace.constructorAt, ha, hb', eq, ta, tb, tc]
        rw [eq]

end Silmaril.Logic.Lem.CrossTarget.Proofs
