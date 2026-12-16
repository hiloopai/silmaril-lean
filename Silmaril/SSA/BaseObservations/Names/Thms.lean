module

public import Silmaril.SSA.BaseObservations.Names.Defs
public import Silmaril.SSA.Krishnaswami.Ref.GhostLaws.Thms
import Silmaril.Proofs.SSA.BaseObservations.Names

/-! Silmaril proofs for Neel Krishnaswami's λ_lab with assertions.
See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.BaseObservations.Names

open Nom SepAlg
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N]

/-- An equivariant map from a single address to an address is the identity. -/
theorem address_identity (f : N → N) (he : ∀ (π : FinPerm N) a, f (π a) = π (f a)) :
    f = id :=
  Proofs.address_identity f he

/-- An equivariant map from addresses to a discrete type is constant. -/
theorem discrete_constant {X : Type} (f : N → X) (he : ∀ (π : FinPerm N) a, f (π a) = f a) :
    ∃ c, f = fun _ => c :=
  Proofs.discrete_constant f he

/-- Equality determines every invariant binary test, precluding a strict linear order. -/
theorem address_test {X : Type} (f : N → N → X)
    (he : ∀ (π : FinPerm N) a b, f (π a) (π b) = f a b) :
    ∃ u v, ∀ a b, f a b = if a = b then u else v :=
  Proofs.address_test f he

/-- No closed pure address can be fixed by every finite permutation. -/
theorem no_location_constant (a : N) : ¬ ∀ π : FinPerm N, π a = a :=
  Proofs.no_location_constant a

/-- Evaluate the cofinite name quantifier outside the supports of the family and current heap. -/
theorem cofinite_iff {W : Type} [Nominal N W] (F : Fam N N W) (w : W) :
    (∃ D : Finset N, ∀ x ∉ D, w ∈ F.sat x) ↔
      ∀ x ∉ supp (𝔸 := N) F ∪ supp w, w ∈ F.sat x :=
  Proofs.cofinite_iff F w

/-- An extension-closed strictly exact predicate on standard heaps is empty. -/
theorem extension_exact (P : Set (Heap N)) (he : P.Subsingleton)
    (hu : ∀ h ∈ P, ∀ g w, Join h g w → w ∈ P) : P = ∅ :=
  Proofs.extension_exact P he hu

/-- Individually supported heap predicates can have an unsupported countable union. -/
theorem unsupported_union :
    ∃ P : ℕ → Set (Heap ℕ), (∀ i, ∃ D : Finset ℕ, Supports (↑D : Set ℕ) (P i)) ∧
      ¬ ∃ D : Finset ℕ, Supports (↑D : Set ℕ) (⋃ i, P i) :=
  Proofs.unsupported_union

/-- The one-cell assertion knows exactly the names of the payload. -/
theorem cells_support (g : Bool) (v : Val N) : supp (𝔸 := N) (cells g v) = supp v :=
  Proofs.cells_support g v

/-- Exact guard for the single-inhale shorthand at a given heap. The two-step rule uses new. -/
theorem allocation_iff (g : Bool) (v : Val N) (w : Heap N) :
    (heapMachine N).step ⟨HKind.alloc, v⟩ w = some (inhaleSet (cells g v) w) ↔
      g = true ∨ supp (𝔸 := N) v ⊆ w.dom :=
  Proofs.allocation_iff g v w

/-- Both bare split formulas can miss witnesses provided by the frame. -/
theorem frame_witness (keep : Bool) (l : N) :
    let Q : Set ((Unit ⊕ Unit) × Heap N) := {v | v.1 = .inl ()}
    Supports (∅ : Set N) Q ∧ emp ∈ splitPre keep (frameChoice l) Q ∧
      emp ∉ framedPre keep (frameChoice l) Q ∅ :=
  Proofs.frame_witness keep l

omit [Infinite N] in
/-- A supported set of names contains either none or all of the names outside the support. -/
theorem finite_or_cofinite (U : Set N) (D : Finset N) (h : Supports (↑D : Set N) U) :
    U ⊆ (↑D : Set N) ∨ (↑D : Set N)ᶜ ⊆ U :=
  Proofs.finite_or_cofinite U D h

/-- An unguarded inhale can return the address stored in the new cell. -/
theorem pointer_exception (a : N) :
    (heapMachine N).step ⟨HKind.alloc, .name a⟩ Heap.empty ≠
      some (inhaleSet (cells false (.name a)) Heap.empty) := by
  rw [ne_eq, allocation_iff, Val.supp_eq]
  simp [Val.names, Heap.empty]

/-- Universal freshness does not make a spatial assertion pure. -/
theorem cofinite_emp (w : Heap N) :
    (∃ D : Finset N, ∀ _x ∉ D, w = emp) ↔ w = emp :=
  ⟨fun ⟨D, h⟩ => (Infinite.exists_notMem_finset D).elim fun x hx => h x hx,
    fun h => ⟨∅, fun _ _ => h⟩⟩

open Ref in
/-- In the closed context, returning the chosen location is already a complete
test of the premise that every location denotes a name (Lean §5). -/
theorem new_inhale_iff {W : Type} [NomSepAlg N W] {G : Sig} {I : Ref.Model N G W}
    (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 N W) :
    let k : RTm I [.base I.loc] (.arr (.base I.loc)) .reg := .app .stoup (.var .z)
    AgreeReg (.new k) (.inhale (.base I.loc) .emp k) .emp ↔ Function.Surjective I.ofName :=
  Proofs.new_inhale_iff he hi hw

end SSA.BaseObservations.Names
