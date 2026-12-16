module

public import Silmaril.SSA.AllocationFreshness.Defs

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.TypedCompleteness.Chains

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

/-- Direct chains of allocations with arbitrary dependent initializers
and a single pure return. -/
inductive Chain : {Γ : Ctx sig} → {l : sig.LTy} → RTm (model N) Γ l .reg → Prop
  | ret {Γ : Ctx sig} {A : sig.Ty} (v : Tm sig .pure Γ A) : Chain (.app .stoup v)
  | alloc {Γ : Ctx sig} {l : sig.LTy} (v : Tm sig .pure Γ (.base .val)) {r : RTm (model N) (.base .loc :: Γ) l .reg} :
      Chain r → Chain (.op .alloc v r)

/-- All but at most `k` addresses pass the test. -/
def Except (k : ℕ) (p : N → Prop) : Prop :=
  ∃ D : Finset N, D.card ≤ k ∧ ∀ x, x ∉ D → p x

/-- Test a chain with at most `k` new exclusions per allocation.
An address already in the heap domain cannot join and needs no exclusion. -/
def Pass (k : ℕ) : {Γ : Ctx sig} → {l : sig.LTy} → {j : sig.CTy} → RTm (model N) Γ l j →
    (model N).env Γ → Heap N → ((model N).lab l → Set (Heap N)) → Prop
  | _, _, _, .app .stoup v, γ, w, H => w ∈ H ((model N).val v γ)
  | _, _, _, .op .alloc v r, γ, w, H => Except k fun x : N =>
      ∀ u, Join (Heap.single x ((model N).val v γ)) w u → Pass k r (γ, x) u H
  | _, _, _, _, _, _, _ => False

/-- One uniform cardinality bound works for all inputs and all stages. -/
def Uniform {l : sig.LTy} (L : LTyR (model N) Γ l) (r : RTm (model N) Γ l .reg)
    (P : Assn (model N) Γ) : Prop :=
  ∃ k, ∀ γ w, w ∈ P.sat γ → Pass k r γ w (L.at γ)

end SSA.TypedCompleteness.Chains
