module

public import Silmaril.SSA.RecordBasis.Defs
public import Silmaril.SSA.BasePreservation.ProtectedNames.Visibility.Defs
import Silmaril.Proofs.SSA.RootedMeet.Walk

/-!
# Rooted heap tests for binary label meet

Independent Silmaril results on Neel Krishnaswami's *ssa-v2*, base §4.11 and
theory §1.9. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/rooted-meet.md`.
-/

@[expose] public noncomputable section
namespace SSA.RootedMeet

open Nom Ref SSA.Std BasePreservation.Visibility RecordObstruction
variable {N : Type} {x : N} {p : Heap N} {n : ℕ}

/-- Every allocated cell reached from `x` in `p` has the same contents in `q`.
An unallocated pointer target in `p` can be allocated in `q`. -/
def Below (x : N) (p q : Heap N) : Prop :=
  ∀ a, Reachable {x} p a → ∀ v, p.val a = some v → q.val a = some v

theorem Below.refl (x : N) (p : Heap N) : Below x p p := fun _ _ _ e => e

/-- A number encountered by following zero or more pointers from `x`. -/
def Numeral (x : N) (p : Heap N) (n : ℕ) : Prop :=
  ∃ a, Reachable {x} p a ∧ p.val a = some (.num n)

theorem Numeral.smul (π : FinPerm N) (h : Numeral x p n) : Numeral (π x) (π • p) n :=
  let ⟨a, path, value⟩ := h
  ⟨π a, Proofs.reach_smul π path, Proofs.rename_value π value⟩

/-- For each exclusive pair in `D`, some root admits no common prefix in `D`.
Both the choice of root and the contents along the two paths may vary. -/
def RootSeparates (D X Y : Set (Heap N)) : Prop :=
  ∀ p ∈ D, p ∈ X \ Y → ∀ q ∈ D, q ∈ Y \ X →
    ∃ x, ¬ ∃ r ∈ D, Below x r p ∧ Below x r q

variable [DecidableEq N]

/-- From `w`, reach the opposite side of the partition by membership in `P`.
All three heaps belong to `D`. They need not be distinct. -/
def Across (D P : Set (Heap N)) (w : Heap N) : Prop :=
  ∃ r q, Edge D w r ∧ Edge D r q ∧ (w ∈ P ↔ q ∉ P)

variable [Infinite N] {Γ : Ctx sig}

private theorem edge_smul (π : FinPerm N) {D : Assn (model N) Γ} {δ : (model N).env Γ}
    {p q : Heap N} (h : Edge (D.sat δ) p q) : Edge (D.sat (π • δ)) (π • p) (π • q) := by
  obtain ⟨a, b, _, _, _, j, k⟩ := h
  exact ⟨D.smul_mem π _ _ a, D.smul_mem π _ _ b, _, _, _,
    NomSepAlg.join_smul π j, NomSepAlg.join_smul π k⟩

/-- Select each admitted heap within two edges of a heap with opposite membership in `P`. -/
def twoStep (D P : Assn (model N) Γ) : Assn (model N) Γ where
  sat δ := {w | Across (D.sat δ) (P.sat δ) w}
  smul_mem π _ _ h := by
    obtain ⟨r, q, a, b, c⟩ := h
    exact ⟨π • r, π • q, edge_smul π a, edge_smul π b, by rwa [P.mem_smul_iff, P.mem_smul_iff]⟩

/-- Count names in the environment, including the argument at an arrow.
Heap keys and stored pointers are unrestricted. Empty fibers impose no test. -/
def OneName (R : Assn (model N) Γ) : Prop :=
  ∀ δ, (R.sat δ).Nonempty → (supp (𝔸 := N) δ).card ≤ 1

/-- Use the location argument as the root. The heap may contain other cells. -/
def terminal (N : Type) [DecidableEq N] [Infinite N] (m : ℕ) : Assn (model N) [.base .loc] where
  sat δ := {p | Numeral δ.2 p m}
  smul_mem π _ _ h := Numeral.smul π h

end SSA.RootedMeet
