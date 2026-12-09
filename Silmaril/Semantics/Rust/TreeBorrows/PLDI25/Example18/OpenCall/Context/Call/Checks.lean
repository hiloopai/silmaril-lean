module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context

open PhaseScheduler (Model)
open OpenCall (seq callExpr)

private def args : ResultRel := fun v w => ∃ p : Sparse.Place, v = .place p ∧ w = .place p

private def sites (_ : String) (v w : Source.Result) (p : Sparse.Place) : Prop :=
  v = .place p ∧ w = .place p

private def targetFn : Function :=
  ⟨"target_dst", seq (.val []) (seq (.write (.var "target_dst") (.val [.integer 7])) (.val []))⟩

private def sourceFn : Function :=
  ⟨"source_dst", seq (.write (.var "source_dst") (.val [.integer 9])) (seq (.val []) (.val []))⟩

private def table (fn : Function) : Program := fun name => if name = "g" then some fn else none

private def installed (m : Model) : Model :=
  { m with targetProgram := table targetFn, sourceProgram := table sourceFn }

private theorem distinct_functions : targetFn ≠ sourceFn := by
  intro equal
  have formal := congrArg Function.parameter equal
  exact (by decide : "target_dst" ≠ "source_dst") formal

private theorem target_apply (p : Sparse.Place) :
    targetFn.apply (.place p) = seq (.val []) (seq (Callee.store p (.integer 7)) (.val [])) := by
  simp [targetFn, Function.apply, seq, Callee.store, Expr.subst.eq_13, Expr.subst.eq_17,
    Expr.subst.eq_10, Expr.subst.eq_1, Result.toExpr]

private theorem source_apply (p : Sparse.Place) :
    sourceFn.apply (.place p) = seq (Callee.store p (.integer 9)) (seq (.val []) (.val [])) := by
  simp [sourceFn, Function.apply, seq, Callee.store, Expr.subst.eq_13, Expr.subst.eq_17,
    Expr.subst.eq_10, Expr.subst.eq_1, Result.toExpr]

private theorem installed_relation (m : Model) {t s : Sparse.State}
    (values : m.scalarRel (.integer 7) (.integer 9)) :
    LookupRel (installed m).targetProgram (installed m).sourceProgram args Eq
      (fun name v w => CallOwnership (installed m) (sites name v w) t s) := by
  apply certified_lookup
  intro name fnS found
  by_cases named : name = "g"
  · subst name
    cases Option.some.inj (show some sourceFn = some fnS from found)
    refine ⟨targetFn, rfl, ?_⟩
    intro v w actual
    obtain ⟨p, rfl, rfl⟩ := actual
    rw [target_apply, source_apply]
    exact .targetLet (r := .val []) (.store (p := p) ⟨rfl, rfl⟩ values
      (.sourceLet (r := .val []) (.ret (rt := .val []) (rs := .val []) rfl)))
  · simp [installed, table, named] at found

/-- The actual target and source tables install distinct functions. The
incoming public place determines the certified store, and the returned
Active ownership feeds the frozen cleanup. -/
private theorem nonidentity_g_cleanup (m : Model) (p : Sparse.Place) (t s : Sparse.State)
    (values : m.scalarRel (.integer 7) (.integer 9))
    (zero : m.scalarRel (.integer 0) (.integer 0)) :
    targetFn ≠ sourceFn ∧
    OpenFrom (installed m).targetProgram (installed m).sourceProgram
      (BeforeGEntry (installed m) args sites t s) (CleanupWorld (installed m)) Eq
      (openBeforeG true) (openBeforeG false) := by
  have sourceDispatch : Source.PrimStep (Entry.Scheduled.Head (installed m).sourceProgram)
      (callExpr "g" (.place p)) s (sourceFn.apply (.place p)) s [] :=
    ⟨[], _, _, rfl, rfl, .inl (.entry (.openCall (.pure (.callPS
      (show (installed m).sourceProgram "g" = some sourceFn from rfl)))))⟩
  obtain ⟨_, lookup, _, _⟩ := installed_of_source_call sourceDispatch
  exact ⟨distinct_functions, open_g_cleanup (installed m) (installed_relation m values) lookup zero rfl⟩

private def bindings (m : Model) (p : Sparse.Place) : Environment :=
  [("g_closure_arg", .place p, .place p), ("x", .place m.cell, .place m.cell),
    ("c", .val [.callId m.call], .val [.callId m.call])]

/-- Exercise the open theorem at a concrete closing environment, with the
original private heaps as the protected entry snapshot. -/
private theorem owned_g_closing_map (m : Model) (p : Sparse.Place) {t s : Sparse.State}
    (active : PhaseScheduler.Active (installed m) t s) (allowed : m.allowed p)
    (values : m.scalarRel (.integer 7) (.integer 9)) (zero : m.scalarRel (.integer 0) (.integer 0)) :
    let env := bindings (installed m) p
    AtAll (installed m).targetProgram (installed m).sourceProgram (CleanupWorld (installed m)) Eq
      (close (side Prod.fst env) (openBeforeG true)) t
      (close (side Prod.snd env) (openBeforeG false)) s := by
  have atEnv : RelatedEnv Eq (freeNames (openBeforeG true) ++ freeNames (openBeforeG false))
      (bindings (installed m) p) := by
    constructor
    · intro entry member
      simp only [bindings, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> rfl
    · intro name member
      simp [openBeforeG, openSuffix, suffixWith, seq, freeNames] at member
      simp [bindings]
      grind
  have held : CallOwnership (installed m) (sites "g" (.place p) (.place p)) t s t s := by
    refine ⟨active, ?_, Callee.keep_pure _ _ _ t s⟩
    intro q requested
    cases Result.place.inj requested.1
    exact allowed
  exact (nonidentity_g_cleanup m p t s values zero).2 _ atEnv t s
    ⟨.place p, .place p, rfl, ⟨p, rfl, rfl⟩, ⟨rfl, rfl⟩, held⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
