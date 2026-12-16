module

public import Silmaril.SSA.HeapOwnership.Defs
import Silmaril.Proofs.SSA.HeapOwnership.Write
import Silmaril.Proofs.SSA.HeapOwnership.Release
import Silmaril.Proofs.SSA.HeapOwnership.Whole

/-!
# When A5 needs ownership

New proofs of the counterexamples in Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. The last group of results compares the same trees
by whole-heap outcomes.
-/

public section

namespace SSA.HeapOwnership

open Nom SepAlg SSA.Std Machine NonblockingPaths.Op

variable {A : Type} [DecidableEq A] [Infinite A] {l : A} {v w : Val A} {h : Heap A}

/-! ## Write elimination -/

/-- With `w` in the frame, writing `w` exits with exactly the original part.
Writing a different value first has no exit, even with a different result. -/
theorem write_exit (hl : l ∉ h.dom) (hne : v ≠ w) (D : Finset A) :
    let E := stationary A (Heap.single l w)
    (model A).Mt.AExitsTo E D (writeT l w) h .unit ∅ .unit (Res.mk ∅ (PUnit.unit, h)) ∧
      ∀ N o, ¬ (model A).Mt.AExitsTo E D (writes l v w) h .unit N .unit o :=
  Proofs.write_exit hl hne D

/-- Eliminating the first write adds an observable exit at an unowned cell. -/
theorem write_not_refNom (hl : l ∉ h.dom) (hne : v ≠ w) (n : Finset A) :
    ¬ (model A).Mt.RefNom n (writeT l w) (writes l v w) h :=
  Proofs.write_not_refNom hl hne n

/-- For different values, the ownership hypothesis of `Std.agreeNom_write_write`
is necessary and sufficient under its original name bounds. -/
theorem write_agreeNom_iff (hne : v ≠ w) {n : Finset A} (hh : supp h ⊆ n) (hw : supp w ⊆ n) :
    (model A).Mt.AgreeNom n (writes l v w) (writeT l w) h ↔ l ∈ h.dom :=
  Proofs.write_agreeNom_iff hne hh hw

/-! ## Ghost operations and the moving frame -/

variable {m : A} {g : Heap A} {X : Type} [Nominal A X]

/-- The exact cell fixes both the reply and the residual heap. -/
theorem ptF_determinate (l : A) (v : Val A) : (ptF l v).Determinate :=
  Proofs.ptF_determinate l v

/-- The exact cell entails the arbitrary-contents cell on the same footprint. -/
theorem ptF_entails_any (l : A) (v : Val A) :
    ∀ a p, p ∈ (ptF l v).sat a → ∃ b, p ∈ (ptAnyF l).sat b :=
  Proofs.ptF_entails_any l v

/-- The original separating precondition for an exact cell reduces to a lookup. -/
theorem exact_owned_iff (h : Heap A) (l : A) (v : Val A) :
    h ∈ star ((ptF l v).sat PUnit.unit) Set.univ ↔ h.val l = some v :=
  Proofs.exact_owned_iff h l v

/-- The moving observer is named once the names of its target heap are known. -/
theorem takeFrame_named {D : Finset A} (hg : supp g ⊆ D) : (takeFrame g).Named D :=
  Proofs.takeFrame_named hg

/-- Only the order starting with the owned cell can reach the new frame. -/
theorem exhales_cover (hm : h.val m = some w) (hl : h.val l ≠ some v) (D : Finset A) :
    let E := takeFrame (Heap.single m w)
    (model A).Mt.ACovers E D (exhalesRev l v m w) h false true ∧
      ¬ (model A).Mt.ACovers E D (exhales l v m w) h false true :=
  Proofs.exhales_cover hm hl D

/-- Exchanging the exhales adds a finite cover when only the second cell matches. -/
theorem exhales_not_refNom (hm : h.val m = some w) (hl : h.val l ≠ some v) (n : Finset A) :
    ¬ (model A).Mt.RefNom n (exhalesRev l v m w) (exhales l v m w) h :=
  Proofs.exhales_not_refNom hm hl n

/-- For distinct keys with the second exact cell available, process agreement
is equivalent to the joint ownership required by `Machine.agreeNom_exhale_exhale`. -/
theorem exhales_agreeNom_iff (hlm : l ≠ m) (hm : h.val m = some w) {n : Finset A}
    (hp : supp (ptF l v) ⊆ n) (hq : supp (ptF m w) ⊆ n) (hh : supp h ⊆ n) :
    (model A).Mt.AgreeNom n (exhales l v m w) (exhalesRev l v m w) h ↔
      h ∈ star ((ptF l v).sat PUnit.unit) (star ((ptF m w).sat PUnit.unit) Set.univ) :=
  Proofs.exhales_agreeNom_iff hlm hm hp hq hh

/-- With the wrong contents for the stronger predicate, only the bare exhale
can reach the new frame. The result `u` is the same in both trees. -/
theorem havoc_cover (hw : h.val l = some w) (hne : w ≠ v) (u : X) (D : Finset A) :
    let E := takeFrame (Heap.single l w)
    (model A).Mt.ACovers E D (weakExhale l u) h false true ∧
      ¬ (model A).Mt.ACovers E D (havocExhale l v u) h false true :=
  Proofs.havoc_cover hw hne u D

/-- Removing havoc adds a finite cover if the part has the cell with different contents. -/
theorem havoc_not_refNom (hw : h.val l = some w) (hne : w ≠ v) (u : X) (n : Finset A) :
    ¬ (model A).Mt.RefNom n (weakExhale l u) (havocExhale l v u) h :=
  Proofs.havoc_not_refNom hw hne u n

/-- Once the weaker predicate is available, the ownership premise of
`Machine.agreeNom_havoc_exhale` is necessary and sufficient for these families. -/
theorem havoc_agreeNom_iff (hl : l ∈ h.dom) {u : X} {n : Finset A}
    (hp : supp (ptF l v) ⊆ n) (hq : supp (ptAnyF l) ⊆ n) (hh : supp h ⊆ n) (hu : supp u ⊆ n) :
    (model A).Mt.AgreeNom n (havocExhale l v u) (weakExhale l u) h ↔
      h ∈ star ((ptF l v).sat PUnit.unit) Set.univ :=
  Proofs.havoc_agreeNom_iff hl hp hq hh hu

/-! ## Whole-heap agreement -/

/-- The overwrite law preserves the whole-heap outcome on every input. -/
theorem write_agree (l : A) (v w : Val A) :
    (model A).Mt.Agree (writes l v w) (writeT l w) Set.univ :=
  Proofs.write_agree l v w

/-- From the whole heap, two exact exhales at distinct keys either remove both
cells and return the literal pair or fault. -/
theorem exhales_out (hlm : l ≠ m) (v w : Val A) (h : Heap A) :
    (model A).Mt.out (exhales l v m w) h =
      if h.val l = some v ∧ h.val m = some w then
        some {some (Res.mk ∅ ((PUnit.unit, PUnit.unit), (h.erase l).erase m))}
      else none :=
  Proofs.exhales_out hlm v w h

/-- Whole-heap agreement also holds when the second exhale is exchanged with the first. -/
theorem exhales_agree (hlm : l ≠ m) (v w : Val A) :
    (model A).Mt.Agree (exhales l v m w) (exhalesRev l v m w) Set.univ :=
  Proofs.exhales_agree hlm v w

/-- The mismatch also distinguishes whole-heap outcomes. Strong havoc faults
and the weak exhale returns the literal result without the cell. -/
theorem havoc_out (hw : h.val l = some w) (hne : w ≠ v) (u : X) :
    (model A).Mt.out (havocExhale l v u) h = none ∧
      (model A).Mt.out (weakExhale l u) h = some {some (Res.mk ∅ (u, h.erase l))} :=
  Proofs.havoc_out hw hne u

end SSA.HeapOwnership
