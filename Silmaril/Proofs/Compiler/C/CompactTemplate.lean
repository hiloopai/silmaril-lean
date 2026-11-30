module

public import Silmaril.Compiler.C.Compact.Template.Defs
import Silmaril.Compiler.C.Flow.Thms

public section
namespace Silmaril.Proofs.Compiler.C.CompactTemplate

open Silmaril.Compiler.C
open Silmaril.Compiler.C.Compact (flowSemantics readSlot Op)
open Silmaril.Compiler.C.Compact.Template
open Silmaril.Compile.C.Sem

variable {state : Entry → Entry → Prop} {left right : Filling}

private theorem sameResult {Value : Type} (result : Except Stop Value) :
    Flow.Step.Agrees state Eq Eq (fun entry => result.map (·, entry))
      (fun entry => result.map (·, entry)) := by
  intro src dst related
  cases result with
  | error => exact rfl
  | ok => exact ⟨rfl, related⟩

private theorem evalBin (op : Op) (lhs rhs : Compact.Expr) :
    flowSemantics.eval (.bin op lhs rhs) =
      (flowSemantics.eval lhs).bind fun l =>
        (flowSemantics.eval rhs).bind fun r => fun entry => (op.eval l r).map (·, entry) := by
  funext entry
  simp only [flowSemantics, Compact.Expr.eval, Flow.Step.bind]
  cases first : lhs.eval (readSlot entry) with
  | error => rfl
  | ok =>
    simp only [Except.map, Bind.bind, Except.bind]
    cases rhs.eval (readSlot entry) <;> rfl

private theorem expr_agrees {expr : Expr} (localAgreement : expr.Agrees state left right) :
    EvalAgrees state (expr.lower left) (expr.lower right) := by
  induction expr with
  | fixed expr => exact localAgreement
  | hole id => exact localAgreement
  | bin op lhs rhs il ir =>
    simp only [EvalAgrees, Expr.lower, evalBin]
    apply Flow.Step.Agrees.bind (il localAgreement.1)
    intro l l' hl
    subst l'
    apply Flow.Step.Agrees.bind (ir localAgreement.2)
    intro r r' hr
    subst r'
    exact sameResult (op.eval l r)

private theorem decls_agree (locals : List Expr)
    (localAgreement : ∀ init ∈ locals, init.Agrees state left right) :
    Flow.Decls.Rel (fun (_ _ : Unit) => True) (EvalAgrees state)
      (locals.map (fun init => ((), init.lower left)))
      (locals.map (fun init => ((), init.lower right))) := by
  induction locals with
  | nil => exact .nil
  | cons init rest ih =>
    exact .cons trivial (expr_agrees (localAgreement init (List.mem_cons_self ..)))
      (ih fun expr h => localAgreement expr (List.mem_cons_of_mem _ h))

private theorem semantics_agrees
    (push : ∀ ⦃src dst⦄, state src dst → ∀ value, state (src.push value) (dst.push value)) :
    Flow.Semantics.Agrees flowSemantics flowSemantics (fun _ _ => True)
      (EvalAgrees state) state Eq Eq where
  eval := fun {_ _} agree => agree
  initLocal := by
    intro _ _ _ _ _ values _ _ entries
    cases values
    exact ⟨rfl, push entries _⟩
  truth := by
    intro _ _ values _ _ entries
    cases values
    exact ⟨rfl, entries⟩

private theorem stmt_agrees {stmt : Stmt} (localAgreement : stmt.Agrees state left right) :
    CodeAgrees state (stmt.lower left) (stmt.lower right) := by
  induction stmt with
  | skip => exact fun {_ _} entries => ⟨trivial, entries⟩
  | hole id => exact localAgreement
  | ret expr =>
    apply Flow.Step.Agrees.bind (expr_agrees localAgreement)
    exact fun {_ _} values {_ _} entries => ⟨values, entries⟩
  | branch test yes no iy ino =>
    apply Flow.Step.Agrees.bind (expr_agrees localAgreement.1)
    intro lhs rhs values
    subst rhs
    apply Flow.Step.Agrees.bind (show Flow.Step.Agrees state Eq Eq
      (flowSemantics.truth lhs) (flowSemantics.truth lhs) from fun {_ _} entries => ⟨rfl, entries⟩)
    intro takeYes takeYes' same
    subst takeYes'
    cases takeYes
    · simpa using ino localAgreement.2.2
    · simpa using iy localAgreement.2.1
  | seq first rest ih ir =>
    apply Flow.Step.Agrees.bind (ih localAgreement.1)
    intro lhs rhs control
    cases lhs <;> cases rhs
    · exact ir localAgreement.2
    · exact False.elim control
    · exact False.elim control
    · exact fun {_ _} entries => ⟨control, entries⟩

private theorem instantiated {program : Program} {filling : Filling}
    {body : Flow.Body Unit Compact.Expr} (checked : program.instantiate filling = .ok body) :
    program.lower filling = body := by
  cases shape : program.check <;> cases fills : Filling.check program.contracts filling <;>
    simp_all [Program.instantiate, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem run_agrees {program : Program} {lhs rhs : Flow.Body Unit Compact.Expr}
    (checkedLeft : program.instantiate left = .ok lhs)
    (checkedRight : program.instantiate right = .ok rhs)
    (push : ∀ ⦃src dst⦄, state src dst → ∀ value, state (src.push value) (dst.push value))
    (localAgreement : program.Agrees state left right) :
    Flow.Step.Agrees state Eq (Flow.Control.Rel Eq)
      (lhs.run flowSemantics) (rhs.run flowSemantics) := by
  rw [← instantiated checkedLeft, ← instantiated checkedRight]
  exact (Flow.Decls.Rel.run (decls_agree _ localAgreement.1) (semantics_agrees push)).bind
    fun {_ _} _ => stmt_agrees localAgreement.2

private theorem add_self {value : Int} (lo : -1073741824 ≤ value) (hi : value ≤ 1073741823) :
    Op.eval .add value value = .ok (value + value) := by
  have wrap : C0.wrap 4 true value = value := by
    change (if (true && decide (2147483648 ≤ value % 4294967296)) = true then
      value % 4294967296 - 4294967296 else value % 4294967296) = value
    simp only [Bool.true_and, decide_eq_true_eq]
    split <;> omega
  have valid : C0.inRange 4 true (value + value) = true := by
    change decide (-2147483648 ≤ value + value ∧ value + value < 2147483648) = true
    exact decide_eq_true (by omega)
  simp [Op.eval, wrap, valid]

theorem doubling_run {filling : Filling} {body : Flow.Body Unit Compact.Expr}
    {entry : Entry} {value : Int} (checked : doubling.instantiate filling = .ok body)
    (entryOK : doubling.admitsEntry entry = true)
    (eval : (Filling.expr filling ⟨0⟩).eval (readSlot entry) = .ok value)
    (lo : -1073741824 ≤ value) (hi : value ≤ 1073741823)
    (continues : (Filling.stmt filling ⟨1⟩).run flowSemantics (entry.push (value + value)) =
      .ok (.next, entry.push (value + value))) :
    body.run flowSemantics entry = .ok (.returned (value + value), entry.push (value + value)) := by
  have size : entry.size = 1 :=
    beq_iff_eq.mp ((Bool.and_eq_true_iff.mp entryOK).1)
  have read : readSlot (entry.push (value + value)) 1 = .ok (value + value) := by
    rw [readSlot, Array.getElem?_push, size]
    simp
  have evalLocal :
      flowSemantics.eval (.bin .add (Filling.expr filling ⟨0⟩) (Filling.expr filling ⟨0⟩)) entry =
        .ok (value + value, entry) := by
    rw [evalBin]
    simp [flowSemantics, Flow.Step.bind, eval, add_self lo hi, Except.map]
  have init : flowSemantics.initLocal () (value + value) entry =
      .ok ((), entry.push (value + value)) := rfl
  have evalReturn : flowSemantics.eval (.slot 1) (entry.push (value + value)) =
      .ok (value + value, entry.push (value + value)) := by
    simp [flowSemantics, Compact.Expr.eval, read, Except.map]
  rw [← instantiated checked]
  simp [doubling, Program.lower, Stmt.lower, Expr.lower, Flow.Body.run, Flow.Decls.run,
    Flow.Stmt.run, Flow.Step.bind, Flow.Step.pure, evalLocal, init, continues, evalReturn]

end Silmaril.Proofs.Compiler.C.CompactTemplate
