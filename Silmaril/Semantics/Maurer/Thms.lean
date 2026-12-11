module

public import Silmaril.Semantics.Maurer.Defs
import Silmaril.Proofs.Semantics.Maurer.Footprint

@[expose] public section

namespace Silmaril.Semantics.Maurer

variable {M M' B : Type} {op op₁ op₂ : Op M B} {I O I₁ O₁ I₂ O₂ T : Set M}

theorem frame (s : State M B) {m : M} (outside : m ∉ OutputRegion op) : op s m = s m :=
  by_contradiction fun changed => outside ⟨s, changed⟩

theorem output_subset (h : RespectsFootprint op I O) : OutputRegion op ⊆ O :=
  Proofs.Semantics.Maurer.output_subset h

theorem input_subset (h : RespectsFootprint op I O) : InputRegion op ⊆ I :=
  Proofs.Semantics.Maurer.input_subset h

theorem commute (h₁ : RespectsFootprint op₁ I₁ O₁) (h₂ : RespectsFootprint op₂ I₂ O₂)
    (outputs : Disjoint O₁ O₂) (no₁₂ : Disjoint O₁ I₂) (no₂₁ : Disjoint O₂ I₁) :
    op₁ ∘ op₂ = op₂ ∘ op₁ :=
  Proofs.Semantics.Maurer.commute h₁ h₂ outputs no₁₂ no₂₁

theorem test_invariant {p : Test M B} (hop : RespectsFootprint op I O) (hp : TestFootprint p T)
    (disjoint : Disjoint O T) (s : State M B) : p (op s) = p s :=
  hp (fun m hm => hop.frame s m (fun ho => Set.disjoint_left.mp disjoint ho hm))

@[simp] theorem reindexState_symm (e : M ≃ M') (s : State M B) :
    reindexState e.symm (reindexState e s) = s := by
  simp [reindexState, Function.comp_def]

theorem reindexOp_apply (e : M ≃ M') (op : Op M B) (s : State M B) :
    reindexOp e op (reindexState e s) = reindexState e (op s) := by
  simp [reindexOp, Function.comp_def]

theorem reindexTest_apply (e : M ≃ M') (p : Test M B) (s : State M B) :
    reindexTest e p (reindexState e s) = p s := by
  simp [reindexTest]

theorem reindexOp_comp (e : M ≃ M') (op₁ op₂ : Op M B) :
    reindexOp e (op₁ ∘ op₂) = reindexOp e op₁ ∘ reindexOp e op₂ := by
  funext s
  simp [reindexOp, Function.comp_def]

theorem reindexOp_id (e : M ≃ M') : reindexOp e (id : Op M B) = id := by
  funext s
  simpa [reindexOp, Function.comp_def] using reindexState_symm e.symm s

theorem reindex_output (e : M ≃ M') (op : Op M B) :
    OutputRegion (reindexOp e op) = e '' OutputRegion op :=
  Proofs.Semantics.Maurer.reindex_output e op

theorem reindex_input (e : M ≃ M') (op : Op M B) :
    InputRegion (reindexOp e op) = e '' InputRegion op :=
  Proofs.Semantics.Maurer.reindex_input e op

theorem reindex_run (e : M ≃ M') (ops : List (Op M B)) (s : State M B) :
    run (ops.map (reindexOp e)) (reindexState e s) = reindexState e (run ops s) :=
  Proofs.Semantics.Maurer.reindex_run e ops s

theorem store_footprint {Reg Handle : Type} [DecidableEq Reg] [DecidableEq Handle]
    (h : Handle) (offset : State (Cell Reg Handle) B → Nat)
    (value : State (Cell Reg Handle) B → B) (I : Set (Cell Reg Handle))
    (hoff : ∀ ⦃s t⦄, AgreesOn s t I → offset s = offset t)
    (hval : ∀ ⦃s t⦄, AgreesOn s t I → value s = value t) :
    RespectsFootprint (store h offset value) (I ∪ Cell.handleRegion h) (Cell.handleRegion h) :=
  Proofs.Semantics.Maurer.store_footprint h offset value I hoff hval

end Silmaril.Semantics.Maurer
