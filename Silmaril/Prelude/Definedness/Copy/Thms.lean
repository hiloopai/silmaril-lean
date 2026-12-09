module

public import Silmaril.Prelude.Definedness.Copy.Defs
public import Silmaril.Prelude.Definedness.Split.Thms

/-! # Laws of the set-indexed copies

* `equiv` is the identity on values, with the usual simp laws, and reads definedness as
  membership (`DefinedIn`) or non-membership (`UndefinedIn`).
* The identity-on-values map `DefinedIn.map s t` preserves the defined stratum iff `s ⊆ t`, the
  undefined stratum iff `t ⊆ s` (the complement reverses inclusion), and both iff `s = t`.
  For `UndefinedIn` the roles of the strata swap.
* The complement equivalences preserve both strata, and the copies for the canonical sets
  `definedSet α` and `undefinedSet α` are definedness-preserving copies of `α`.
-/

public section

namespace Silmaril

universe u

variable {α : Type u}

namespace DefinedIn

variable {s t u : Set α}

@[simp] theorem equiv_symm_apply (a : α) : equiv s ((equiv s).symm a) = a := rfl

@[simp] theorem symm_equiv_apply (x : DefinedIn s) : (equiv s).symm (equiv s x) = x := rfl

@[simp] theorem isDefined_iff {x : DefinedIn s} : IsDefined x ↔ equiv s x ∈ s := Iff.rfl

@[simp] theorem isDefined_symm_iff {a : α} : IsDefined ((equiv s).symm a) ↔ a ∈ s := Iff.rfl

@[simp] theorem equiv_map (x : DefinedIn s) : equiv t (map s t x) = equiv s x := rfl

@[simp] theorem map_self : map s s = id := rfl

@[simp] theorem map_map (x : DefinedIn s) : map t u (map s t x) = map s u x := rfl

theorem preservesDefined_map_iff : PreservesDefined (map s t) ↔ s ⊆ t := Iff.rfl

theorem preservesUndefined_map_iff : PreservesUndefined (map s t) ↔ t ⊆ s :=
  ⟨fun h a ha => not_not.1 fun hs => h a hs ha, fun h _ hs ht => hs (h ht)⟩

theorem preservesDefinedness_map_iff : PreservesDefinedness (map s t) ↔ s = t :=
  (and_congr preservesDefined_map_iff preservesUndefined_map_iff).trans
    ⟨fun h => Set.Subset.antisymm h.1 h.2, fun h => h ▸ ⟨subset_rfl, subset_rfl⟩⟩

end DefinedIn

namespace UndefinedIn

variable {s t u : Set α}

@[simp] theorem equiv_symm_apply (a : α) : equiv s ((equiv s).symm a) = a := rfl

@[simp] theorem symm_equiv_apply (x : UndefinedIn s) : (equiv s).symm (equiv s x) = x := rfl

@[simp] theorem isDefined_iff {x : UndefinedIn s} : IsDefined x ↔ equiv s x ∉ s := Iff.rfl

theorem isUndefined_iff {x : UndefinedIn s} : IsUndefined x ↔ equiv s x ∈ s := not_not

@[simp] theorem equiv_map (x : UndefinedIn s) : equiv t (map s t x) = equiv s x := rfl

@[simp] theorem map_self : map s s = id := rfl

@[simp] theorem map_map (x : UndefinedIn s) : map t u (map s t x) = map s u x := rfl

theorem preservesUndefined_map_iff : PreservesUndefined (map s t) ↔ s ⊆ t :=
  ⟨fun h a ha => not_not.1 (h a (not_not.2 ha)), fun h _ hs ht => ht (h (not_not.1 hs))⟩

theorem preservesDefined_map_iff : PreservesDefined (map s t) ↔ t ⊆ s :=
  ⟨fun h a ha => not_not.1 fun hs => h a hs ha, fun h _ hs ht => hs (h ht)⟩

theorem preservesDefinedness_map_iff : PreservesDefinedness (map s t) ↔ s = t :=
  (and_congr preservesDefined_map_iff preservesUndefined_map_iff).trans
    ⟨fun h => Set.Subset.antisymm h.2 h.1, fun h => h ▸ ⟨subset_rfl, subset_rfl⟩⟩

theorem preservesDefinedness_equivDefinedInCompl (s : Set α) :
    PreservesDefinedness (equivDefinedInCompl s) := ⟨fun _ h => h, fun _ h => h⟩

theorem preservesDefinedness_equivDefinedInCompl_symm (s : Set α) :
    PreservesDefinedness (equivDefinedInCompl s).symm := ⟨fun _ h => h, fun _ h => h⟩

end UndefinedIn

theorem DefinedIn.preservesDefinedness_equivUndefinedInCompl (s : Set α) :
    PreservesDefinedness (DefinedIn.equivUndefinedInCompl s) :=
  ⟨fun _ h => not_not.2 h, fun _ h hn => h (not_not.1 hn)⟩

/-! ## Canonical copies -/

section Canonical

variable [HasDefinedness α]

/-- `α` and its copy for `definedSet α` have the same strata. -/
theorem preservesDefinedness_definedIn_equiv_symm :
    PreservesDefinedness (DefinedIn.equiv (definedSet α)).symm := ⟨fun _ h => h, fun _ h => h⟩

theorem preservesDefinedness_definedIn_equiv :
    PreservesDefinedness (DefinedIn.equiv (definedSet α)) := ⟨fun _ h => h, fun _ h => h⟩

/-- `α` and its copy for `undefinedSet α` have the same strata. -/
theorem preservesDefinedness_undefinedIn_equiv_symm :
    PreservesDefinedness (UndefinedIn.equiv (undefinedSet α)).symm :=
  ⟨fun _ h => not_not.2 h, fun _ h hn => h (not_not.1 hn)⟩

theorem preservesDefinedness_undefinedIn_equiv :
    PreservesDefinedness (UndefinedIn.equiv (undefinedSet α)) :=
  ⟨fun _ h => not_not.1 h, fun _ h hn => h (not_not.2 hn)⟩

end Canonical

end Silmaril
