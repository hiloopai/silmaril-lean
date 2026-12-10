module

public import Silmaril.Logic.SetTheory.Axioms
public import Mathlib.Data.Fin.VecNotation

/-! # Choice of operations on a semantic set.mm model -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.ZF

/-- Named witnesses for the set operations. The image law applies to arbitrary partial
functional relations on the input set. No condition is imposed outside that set. -/
structure Algebra (M : Type*) [Membership M M] where
  empty : M
  infinite : M
  power : M → M
  bigUnion : M → M
  image : M → (M → M → Prop) → M
  ext : ∀ a b : M, (∀ x : M, x ∈ a ↔ x ∈ b) → a = b
  not_mem_empty : ∀ x : M, x ∉ empty
  mem_power : ∀ a b : M, a ∈ power b ↔ ∀ x : M, x ∈ a → x ∈ b
  mem_union : ∀ a c : M, a ∈ bigUnion c ↔ ∃ b : M, b ∈ c ∧ a ∈ b
  mem_image : ∀ (a : M) (P : M → M → Prop),
    (∀ x ∈ a, ∀ y z, P x y → P x z → y = z) →
    ∀ b, b ∈ image a P ↔ ∃ x ∈ a, P x b
  empty_mem : empty ∈ infinite
  inductiveSet : ∀ y ∈ infinite, ∃ z ∈ infinite, ∀ w : M, w ∈ z ↔ w ∈ y ∨ w = y
  regular : ∀ a : M, a = empty ∨ ∃ x ∈ a, ∀ y : M, y ∈ x → y ∉ a

end Silmaril.Logic.Isabelle.Logics.ZF
