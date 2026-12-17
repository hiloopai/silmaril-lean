module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Descent.Square

/-! In Neel Krishnaswami's SC model a write history and final part uniquely
determine their original entry. This inverse on the image respects renaming. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs

open Nom SepAlg Machine Pool Designated.SC.Std
open Pool.UniformSwap.Contact.Descendants
open scoped Pointwise ProdAlg
noncomputable section

variable {A X Y Z : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y] [Nominal A Z]
  {s D : Finset A} {P : Set (X × State A)} {Q : Set (Y × State A)}

namespace LocalMap
variable (a : LocalMap s P Q) (perm : Respects s P)
  {x : X} {p : State A} {y : Y} {v : Heap A}

/-- Specialize the local computation to a single entry. Its exact exits
and unchanged tokens are a postcondition even in an interacting context. -/
theorem validEx (sub : s ⊆ D) (hx : Supports (↑D : Set A) (Tree.ret x : (thr A).Tr X))
    (m : (x, p) ∈ known P D) :
    ValidRuns (model A).Mt (thr A).sem
      (known {z | Ex (a.run x) p.1 z.1 z.2.1 ∧ z.2.2 = p.2}) (fun _ => ∅) D (a.lift.run x) p := by
  let Q' : Set (Y × State A) := {z | Ex (a.run x) p.1 z.1 z.2.1 ∧ z.2.2 = p.2}
  let b : LocalMap s {(x, p)} Q' :=
    ⟨a.run, a.sup, a.acts, by
      intro i w mem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj mem
      exact a.all m.1, by
      intro i w y v mem ex
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj mem
      exact ⟨ex, rfl⟩⟩
  exact (b.lift.safe D x p sub hx ⟨rfl, m.2⟩).validRuns
    (fun _ _ h => (known Q').monotone h) (fun _ _ _ => subset_rfl)

abbrev Snapshot (A X Y : Type) [DecidableEq A] [Infinite A] [Nominal A X] :=
  (Y × Undo A X) × State A

def From (z : Snapshot A X Y) (b : X × State A) : Prop :=
  b ∈ P ∧ Ex (a.track b.1) b.2.1 z.1 z.2.1 ∧ z.2.2 = b.2.2

variable {z : Snapshot A X Y} {b : X × State A}

theorem saved_from (hz : z ∈ a.saved) : ∃ b, a.From z b := by
  obtain ⟨x, w, mem, ex⟩ := hz
  exact ⟨(x, w, z.2.2), mem, ex, rfl⟩

theorem mem_saved (e : a.From z b) : z ∈ a.saved := by
  obtain ⟨mem, ex, eq⟩ := e
  refine ⟨b.1, b.2.1, ?_, ex⟩
  rwa [eq]

theorem readBack (e : a.From z b) :
    Returns z.1.2 z.2.1 b.1 b.2.1 :=
  ((a.track_result e.1).lower e.2.1).2

theorem unique {w : X × State A} (e : a.From z b) (f : a.From z w) : b = w := by
  obtain ⟨hx, hp⟩ := ((a.readBack f).2 _ _).mp (((a.readBack e).2 _ _).mpr ⟨rfl, rfl⟩)
  exact Prod.ext hx (Prod.ext hp (e.2.2.symm.trans f.2.2))

/-- The default is only used outside the image of recording. -/
def origin (x : X) (z : Snapshot A X Y) : X × State A := by
  classical
  exact if hz : z ∈ a.saved then (a.saved_from hz).choose else (x, z.2)

variable (x₀ : X)

theorem recorded_origin (hz : z ∈ a.saved) : a.From z (a.origin x₀ z) := by
  simp only [origin, dite_eq_left hz]
  exact (a.saved_from hz).choose_spec

theorem origin_eq (e : a.From z b) : a.origin x₀ z = b :=
  a.unique (a.recorded_origin x₀ (a.mem_saved e)) e

include perm in
theorem from_smul (e : a.From z b) (π : FinPerm A) (fix : ∀ i ∈ s, π i = i) :
    a.From (π • z) (π • b) := by
  have ex := e.2.1.smul mt_equivariant π
  rw [Finset.map_empty, a.track_sup π fix] at ex
  exact ⟨perm π fix _ _ e.1, ex, congrArg (π • ·) e.2.2⟩

include perm in
theorem from_bound (e : a.From z b) : supp b ⊆ s ∪ supp z.1 ∪ supp z.2 := by
  apply supp_subset
  intro π hp
  have eq : π • z = z := supp_supports z π (by
    rw [supp_prod]
    exact fun i hi => hp i (Finset.union_subset_union Finset.subset_union_right subset_rfl hi))
  have renamed := a.from_smul perm e π (fun i hi => hp i (Finset.mem_union_left _ (Finset.mem_union_left _ hi)))
  rw [eq] at renamed
  exact a.unique renamed e

theorem forgotten (e : a.From z b) :
    UniformSwap.Contact.privateNames s Prod.fst z.1 z.2 ⊆
      (supp b.1 ∪ supp b.2.1) \ (s ∪ supp z.1.1 ∪ supp z.2) := by
  have le := e.2.1.supp_subset_union mt_noInvent (a.track_sup.apply b.1)
  rw [supp_prod, Finset.union_empty, Finset.union_assoc] at le
  intro i hi
  obtain ⟨hz, hn⟩ := Finset.mem_sdiff.mp hi
  have hi := le (Finset.mem_union_left _ hz)
  refine Finset.mem_sdiff.mpr ⟨?_, hn⟩
  exact (Finset.mem_union.mp hi).resolve_left (fun h => hn (Finset.mem_union_left _ (Finset.mem_union_left _ h)))

end LocalMap
end
end SSA.LoopConversion.SilentTransfer.Proofs
