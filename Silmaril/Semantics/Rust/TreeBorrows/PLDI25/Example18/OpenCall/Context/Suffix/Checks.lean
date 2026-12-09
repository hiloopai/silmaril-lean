module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context

open PhaseScheduler (Model Active CleanupPhase afterFree)
open Source (PrimStep)

private def outer : Source.Frame := .letRhs (some "answer") (.var "answer")

private def incoming (m : Model) : Environment :=
  [("answer", .val [.integer 7], .val [.integer 7]),
    ("x", .place m.cell, .place m.cell),
    ("c", .val [.callId m.call], .val [.callId m.call])]

/-- An incoming closing map binds the actual caller cell and call ID. A real
outer let wraps the suffix, and the first target free has five source steps
under the same let before either outer continuation runs. -/
private theorem literal_open_suffix_filled {m : Model} {t s : Sparse.State}
    (zero : m.scalarRel (.integer 0) (.integer 0)) (active : Active m t s) :
    let firstT := outer.fill m.restGT
    let firstS := outer.fill m.restGS
    AtAll m.targetProgram m.sourceProgram (CleanupWorld m) Eq firstT t firstS s ∧
    ∃ outT nextT nextS,
      PrimStep (Entry.Scheduled.Head m.targetProgram) firstT t outT nextT [] ∧
      Source.Steps (Entry.Scheduled.Head m.sourceProgram) 5 firstS s (outer.fill (afterFree m.call)) nextS ∧
      AtAll m.targetProgram m.sourceProgram (CleanupWorld m) Eq outT nextT (outer.fill (afterFree m.call)) nextS := by
  have body : Open m.targetProgram m.sourceProgram (CleanupWorld m) Eq (.var "answer") (.var "answer") :=
    open_variable "answer"
  have rule : OpenFrameRule m.targetProgram m.sourceProgram (CleanupWorld m) Eq outer outer :=
    open_let_frame body
  have opened := open_fill_from (.cons ⟨rule⟩ .nil) (open_cleanup m zero rfl)
  have initial : CleanupEntry m (incoming m) t s := ⟨⟨rfl, rfl⟩, active⟩
  have env : RelatedEnv Eq (freeNames (outer.fill (openSuffix true)) ++ freeNames (outer.fill (openSuffix false)))
      (incoming m) := by
    constructor
    · intro entry atEnv
      simp only [incoming, List.mem_cons, List.not_mem_nil, or_false] at atEnv
      rcases atEnv with rfl | rfl | rfl <;> rfl
    · intro name occurs
      simp [outer, Source.Frame.fill, openSuffix, suffixWith, seq, freeNames] at occurs
      simp [incoming]
      grind
  have whole := opened (incoming m) env t s initial
  change AtAll m.targetProgram m.sourceProgram (CleanupWorld m) Eq
    (close (side Prod.fst (incoming m)) (outer.fill (openSuffix true))) t
    (close (side Prod.snd (incoming m)) (outer.fill (openSuffix false))) s at whole
  have atT : close (side Prod.fst (incoming m)) (openSuffix true) = m.restGT := close_suffix initial true
  have atS : close (side Prod.snd (incoming m)) (openSuffix false) = m.restGS := close_suffix initial false
  have closes (pick : Source.Result × Source.Result → Source.Result) (e : Source.Expr) :
      close (side pick (incoming m)) (outer.fill e) = outer.fill (close (side pick (incoming m)) e) := by
    unfold outer Source.Frame.fill
    rw [close_let]
    simp [close, side, without, incoming, Expr.subst.eq_1]
  rw [closes, closes, atT, atS] at whole
  refine ⟨whole, ?_⟩
  have progress := PhaseScheduler.cleanup_progress zero (CleanupPhase.cleanup active) (e := m.restGT) rfl
  have enabled := progress
  obtain ⟨_, nextT, edge⟩ := enabled
  obtain ⟨out, actual, _⟩ := (Entry.Scheduled.activation_step_iff progress).mpr edge
  have selected := plug_step outer actual
  have frame : FrameRule m.targetProgram m.sourceProgram (CleanupWorld m) Eq outer outer := by
    apply let_frame
    intro v w pair
    subst w
    have bound : (.var "answer" : Source.Expr).bindResult (some "answer") v = v.toExpr := by
      simp [Expr.bindResult, Expr.subst.eq_1]
    simp only [bound]
    intro t s held
    refine ⟨0, fun n => ?_⟩
    cases n with
    | zero => exact held
    | succ n => exact ⟨held, .inl ⟨v, v, 0, s, by cases v <;> rfl, ⟨rfl, rfl⟩, held, rfl⟩⟩
  obtain ⟨nextS, trace, rest⟩ := cleanup_first_in_frame frame zero rfl active selected
  exact ⟨_, nextT, nextS, selected, trace, rest⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
