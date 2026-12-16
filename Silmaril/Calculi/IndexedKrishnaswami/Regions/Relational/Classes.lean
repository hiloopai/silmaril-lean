module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Forms

/-! # Canonical pure packets modulo provable λ_lab equality -/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions.Relational

open Silmaril.MLIR.Institution (Model Equation)
open Silmaril.MLIRSSA (sig packet)
open Silmaril.SSA.CalculusInstitution (World)

variable {S : Vocabulary} {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}

abbrev ports (Γ : Fin n → S.Ty) : Ctx (sig (target S)) := [packet (data ∘ Γ)]

abbrev Meaning (S : Vocabulary) (Γ : Fin n → S.Ty) (Δ : Fin m → S.Ty) :=
  Provable.Meaning (sig (target S)) (ports Γ) (ports Δ)

/-- The class of a branch from a first-order block on data ports. -/
def canonical (u : Silmaril.MLIR.Institution.Block (target S) (data ∘ Γ) (data ∘ Δ)) : Meaning S Γ Δ :=
  Quotient.mk _ (branch u)

theorem canonical_injective : Function.Injective (canonical (S := S) (Γ := Γ) (Δ := Δ)) :=
  fun u v h => (branch_eqv u v).mp (Quotient.exact h)

def world : World.{0,0,1} := ⟨Type, TypeModel.rel⟩

/-- Evaluate the native class by the inherited denotation, which is
well-defined by Krishnaswami's soundness theorem. -/
def observe (M : Model S) (u : Meaning S Γ Δ) :=
  Provable.fragment.eval world (interp (standard M)) (j := (ports Γ, ports Δ)) u

theorem agree (M : Model S) (e : Equation S) :
    observe M (canonical (lower e.lhs)) = observe M (canonical (lower e.rhs)) ↔ e.Holds M :=
  (branch_agree (standard M) (lower e.lhs) (lower e.rhs)).trans (satisfaction M e)

namespace Form

variable (b : Form)

/-- Allow every representative provably equal to a compiled branch,
including graphs with additional blocks. -/
noncomputable def code (S : Vocabulary) (Γ : Fin n → S.Ty) (Δ : Fin m → S.Ty) :=
  b.split (sig (target S)) (ports Γ) (ports Δ)

def Normal (S : Vocabulary) (Γ : Fin n → S.Ty) (Δ : Fin m → S.Ty) :=
  {x : (b.code S Γ Δ).Classes //
    (b.code S Γ Δ).equiv x ∈ Set.range (canonical (S := S) (Γ := Γ) (Δ := Δ))}

noncomputable def meaning :
    b.Normal S Γ Δ ≃ Set.range (canonical (S := S) (Γ := Γ) (Δ := Δ)) :=
  (b.code S Γ Δ).equiv.subtypeEquiv (fun _ => Iff.rfl)

noncomputable def blocks : Silmaril.MLIR.Institution.Block S Γ Δ ≃ b.Normal S Γ Δ :=
  firstOrder.trans ((Equiv.ofInjective canonical canonical_injective).trans b.meaning.symm)

theorem meaning_blocks (u : Silmaril.MLIR.Institution.Block S Γ Δ) :
    (b.meaning (b.blocks u)).val = canonical (lower u) :=
  congrArg Subtype.val (b.meaning.apply_symm_apply _)

theorem class_eq (u : Silmaril.MLIR.Institution.Block S Γ Δ)
    (t : b.Raw (sig (target S)) (ports Γ) (ports Δ))
    (h : (b.code S Γ Δ).expand t = canonical (lower u)) :
    (b.code S Γ Δ).classOf t = (b.blocks u).val :=
  (b.code S Γ Δ).equiv.injective (h.trans (b.meaning_blocks u).symm)

end Form

variable {d : Dialect} (layout : Layout d) (u : Silmaril.MLIR.Institution.Block S Γ Δ)

theorem tree_meaning : Provable.tree (MLIR.tree layout (lower u)) = canonical (lower u) :=
  congrArg (Quotient.mk _) (MLIR.tree_expand layout (lower u))

theorem graph_meaning : Provable.graph (MLIR.graph layout (lower u)) = canonical (lower u) :=
  (Provable.graph_flat _).trans (tree_meaning layout u)

theorem graph_eq_iff {d' : Dialect} (other : Layout d') (v : Silmaril.MLIR.Institution.Block S Γ Δ) :
    Provable.graph (MLIR.graph layout (lower u)) = Provable.graph (MLIR.graph other (lower v)) ↔ u = v := by
  rw [graph_meaning, graph_meaning]
  exact (canonical_injective.comp lower_injective).eq_iff

/-- Use the graph's own dominance derivation in the existing ordinary SSA semantics. -/
theorem graph_eval (M : Model S) :
    Silmaril.SSA.CalculusInstitution.Freyd.program.eval world (interp (standard M))
      (j := (ports Γ, ports Δ)) (MLIR.graph layout (lower u)).expand = observe M (canonical (lower u)) :=
  (Provable.eval_graph d world (interp (standard M)) (MLIR.graph layout (lower u))).symm.trans
    (congrArg (observe M) (graph_meaning layout u))

/-- Test the two compiled graphs in ordinary SSA, even at different layouts. -/
theorem graph_agree {d' : Dialect} (other : Layout d') (M : Model S) (e : Equation S) :
    Silmaril.SSA.CalculusInstitution.Freyd.program.eval world (interp (standard M))
      (j := (ports e.context, ports e.results)) (MLIR.graph layout (lower e.lhs)).expand =
    Silmaril.SSA.CalculusInstitution.Freyd.program.eval world (interp (standard M))
      (j := (ports e.context, ports e.results)) (MLIR.graph other (lower e.rhs)).expand ↔ e.Holds M := by
  rw [graph_eval, graph_eval]
  exact agree M e

theorem tree_class :
    ((Form.lexical d).code S Γ Δ).classOf (MLIR.tree layout (lower u)) =
      ((Form.lexical d).blocks u).val :=
  (Form.lexical d).class_eq u _ (tree_meaning layout u)

theorem graph_class :
    ((Form.ordinary d).code S Γ Δ).classOf (MLIR.graph layout (lower u)) =
      ((Form.ordinary d).blocks u).val :=
  (Form.ordinary d).class_eq u _ (graph_meaning layout u)

theorem label_class :
    ((Form.label d).code S Γ Δ).classOf (MLIR.tree layout (lower u)).control =
      ((Form.label d).blocks u).val :=
  (Form.label d).class_eq u _ ((control_tree _).trans (tree_meaning layout u))

end SSA.Indexed.MLIR.Regions.Relational
