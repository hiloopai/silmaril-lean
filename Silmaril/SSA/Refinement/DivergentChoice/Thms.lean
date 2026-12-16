module

public import Silmaril.SSA.Refinement.DivergentChoice.Defs
import Silmaril.Proofs.SSA.Refinement.DivergentChoice
import Silmaril.Proofs.SSA.Refinement.DivergentChoice.Along
import Silmaril.Proofs.SSA.Refinement.DivergentChoice.Pools

/-!
# Choice before divergence on Neel Krishnaswami's standard SC heap

Concurrent refinement §4.5(ii) compares two possible releases before
divergence. Neither branch returns a heap.
-/

public section

namespace SSA.Refinement.DivergentChoice

open Designated.SC.Std Nom

variable {A : Type} [DecidableEq A] [Infinite A] {a b : A} {D : Finset A} {w : Heap A}

/-- The two addresses suffice to support the entire base tree. -/
theorem supports (ha : a ∈ D) (hb : b ∈ D) : Supports (↑D : Set A) (eitherCell a b) :=
  Proofs.supports ha hb

/-- The standard machine never faults, can diverge and has no finite exit. -/
theorem outcomes (ha : a ∈ w.dom) (hb : b ∈ w.dom) :
    ¬ (model A).Mt.Faults (eitherCell a b) w ∧ (model A).Mt.Diverges (eitherCell a b) w ∧
      ∀ o, ¬ (model A).Mt.ExitsTo (eitherCell a b) w o :=
  Proofs.outcomes ha hb

/-- Distinct addresses give two paths of two steps to different heaps. -/
theorem branches (ha : a ∈ w.dom) (hb : b ∈ w.dom) (hne : a ≠ b) :
    (model A).Mt.Step (eitherCell a b) w ∅ (freeBot a) w ∧
    (model A).Mt.Step (eitherCell a b) w ∅ (freeBot b) w ∧
    (model A).Mt.Step (freeBot a) w ∅ ⊥ (w.erase a) ∧
    (model A).Mt.Step (freeBot b) w ∅ ⊥ (w.erase b) ∧
    w.erase a ≠ w.erase b :=
  Proofs.branches ha hb hne

/-- The divergent outcome is unique even in the presence of any compatible frame. -/
theorem deterministic (ha : a ∈ w.dom) (hb : b ∈ w.dom) :
    (model A).Mt.psiDet PUnit D (eitherCell a b) w :=
  Proofs.deterministic ha hb

variable {F : Type} [Nominal A F] {sem : F → Set (Part A (Heap A) F)}
  {Q : Finset A → Set (PUnit × Part A (Heap A) F)}
  {Sp : Finset A → Set (Part A (Heap A) F)} {p : Part A (Heap A) F}

/-- The single thread is safe even with empty return and stop posts. -/
theorem safe (ha : a ∈ p.1.dom) (hb : b ∈ p.1.dom) (da : a ∈ D) (db : b ∈ D) :
    (model A).Mt.SafeDRev sem Q Sp D (Tree.thrF (eitherCell a b)) p :=
  Proofs.safe ha hb da db

/-- Run validity for arbitrary postconditions. -/
theorem valid (ha : a ∈ p.1.dom) (hb : b ∈ p.1.dom) (da : a ∈ D) (db : b ∈ D) :
    Pool.ValidRuns (model A).Mt sem Q Sp D (Tree.thrF (eitherCell a b)) p :=
  Proofs.valid ha hb da db

/-- The choice itself witnesses Krishnaswami's equality-based unit predicate. -/
theorem detU (ha : a ∈ p.1.dom) (hb : b ∈ p.1.dom) (da : a ∈ D) (db : b ∈ D) :
    Pool.DetU (model A).Mt sem Sp D (Tree.thrF (eitherCell a b)) p :=
  ⟨eitherCell a b, supports da db, deterministic ha hb,
    Pool.LeSRev.refl (safe ha hb da db), Pool.LeSRev.refl (safe ha hb da db)⟩

/-- The same representative works even with joint deadlock as a fifth observation. -/
theorem representative (ha : a ∈ p.1.dom) (hb : b ∈ p.1.dom) (da : a ∈ D) (db : b ∈ D) :
    ∃ c : (model A).T PUnit, Supports (↑D : Set A) c ∧ (model A).Mt.psiDet PUnit D c p.1 ∧
      Pool.EquivR (model A).Mt sem Sp D (Tree.thrF (eitherCell a b)) (Tree.thrF c) p :=
  ⟨eitherCell a b, supports da db, deterministic ha hb,
    Pool.EquivR.refl (valid ha hb da db)⟩

/-- The two known addresses support the upper bound. -/
theorem supports_both (ha : a ∈ D) (hb : b ∈ D) : Supports (↑D : Set A) (bothCells a b) :=
  Proofs.supports_both ha hb

/-- The two consecutive frees are safe when the owned keys are distinct. -/
theorem safe_both (ha : a ∈ p.1.dom) (hb : b ∈ p.1.dom) (hne : a ≠ b) (da : a ∈ D) (db : b ∈ D) :
    (model A).Mt.SafeDRev sem Q Sp D (Tree.thrF (bothCells a b)) p :=
  Proofs.safe_both ha hb hne da db

/-- Releasing both distinct cells also has divergence as its only outcome. -/
theorem deterministic_both (ha : a ∈ w.dom) (hb : b ∈ w.dom) (hne : a ≠ b) :
    (model A).Mt.psiDet PUnit D (bothCells a b) w :=
  Proofs.deterministic_both ha hb hne

/-! ## Along frames -/

variable {g : Heap A}

/-- An observer can claim exactly the frames fitting after one of the two releases. -/
theorem covers_either (ha : a ∈ w.dom) (hb : b ∈ w.dom) :
    (model A).Mt.ACovers (demand g) D (eitherCell a b) w false true ↔
      Disjoint (w.dom.erase a) g.dom ∨ Disjoint (w.dom.erase b) g.dom :=
  Proofs.covers_either ha hb

/-- The sequential observer test permits taking the place of both cells. -/
theorem covers_both (ha : a ∈ w.dom) (hb : b ∈ w.dom) (hne : a ≠ b)
    (hd : Disjoint ((w.dom.erase a).erase b) g.dom) :
    (model A).Mt.ACovers (demand g) D (bothCells a b) w false true :=
  Proofs.covers_both ha hb hne hd

/-- All four comparisons along named frames, including infinite marked interaction. -/
theorem refines (ha : a ∈ w.dom) (hb : b ∈ w.dom) (hne : a ≠ b) :
    (model A).Mt.RefNom D (eitherCell a b) (bothCells a b) w :=
  Proofs.refines ha hb hne

/-- An observer claiming both places refutes reverse refinement. -/
theorem not_reverse (ha : a ∈ w.dom) (hb : b ∈ w.dom) (hne : a ≠ b) :
    ¬ (model A).Mt.RefNom D (bothCells a b) (eitherCell a b) w :=
  Proofs.not_reverse ha hb hne

variable {c : (model A).T PUnit}

/-- Any base tree permits the demand precisely when an autonomous prefix makes room. -/
theorem demand_iff :
    (model A).Mt.ACovers (demand g) D c w false true ↔ ∃ v, Visits D c w v ∧ Disjoint v.dom g.dom :=
  Proofs.demand_iff

/-- Every agreeing base tree has prefixes making room for each key. No prefix makes room for both. -/
theorem vacancies (ha : a ∈ w.dom) (hb : b ∈ w.dom) (hne : a ≠ b) (da : a ∈ D) (db : b ∈ D)
    (eq : (model A).Mt.AgreeNom D (eitherCell a b) c w) :
    (∃ v, Visits D c w v ∧ a ∉ v.dom) ∧ (∃ v, Visits D c w v ∧ b ∉ v.dom) ∧
      ∀ v, Visits D c w v → a ∈ v.dom ∨ b ∈ v.dom :=
  Proofs.vacancies ha hb hne da db eq

/-! ## Open pools -/

open SepAlg
open scoped ProdAlg

/-- Five observations refine forward. Even the four original observations fail in reverse. -/
theorem strict (ha : a ∈ w.dom) (hb : b ∈ w.dom) (hne : a ≠ b) (hw : supp w ⊆ D)
    (he : ∀ (π : FinPerm A) (φ : F) r, r ∈ sem φ → π • r ∈ sem (π • φ)) :
    let p : Part A (Heap A) F := (w, emp)
    let l := Tree.thrF (𝔸 := A) (Fml := F) (eitherCell a b)
    let u := Tree.thrF (𝔸 := A) (Fml := F) (bothCells a b)
    Pool.LeR (model A).Mt sem (fun _ => ∅) D l u p ∧
      ¬ Pool.ShowsLeS (model A).Mt sem (fun _ => ∅) D u l p :=
  Proofs.strict ha hb hne hw he

end SSA.Refinement.DivergentChoice
