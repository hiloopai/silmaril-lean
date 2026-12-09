module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Trace.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole

open PhaseScheduler (Model Active)
open OpenCall (Program ScalarRel ResultRel seq)

/-- Resources carried through f, including the Reserved activation site. -/
structure Reserved (m : Model) (t s : Sparse.State) : Prop where
  framed : Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag m.cell.location m.loc (.reserved false) t s
  site : Activation.Site m.cell m.loc m.root m.via m.call t s

/-- The transient worlds are certified by the remaining checked local
prefix to an owned boundary. Reserved and cleanup carry the actual
ownership at the current boundary. -/
inductive Phase (m : Model) : World where
  | entry {n : Nat} {a b : Source.Expr} {t s t' s' : Sparse.State} :
      Source.Steps (Entry.Allocation.Head m.targetProgram) n a t (Entry.beforeF m.cell m.call m.argFT m.argGT true) t' →
      Source.Steps (Entry.Allocation.Head m.sourceProgram) n b s (Entry.beforeF m.cell m.call m.argFS m.argGS false) s' →
      Reserved m t' s' → Phase m t s
  | reserved {t s : Sparse.State} : Reserved m t s → Phase m t s
  | activating {n : Nat} {a b : Source.Expr} {t s t' s' : Sparse.State} :
      Source.Steps (Activation.TraceHead m.targetProgram m.cell m.loc) n a t m.atGT t' →
      Source.Steps (Activation.TraceHead m.sourceProgram m.cell m.loc) n b s m.atGS s' →
      Active m t' s' → Phase m t s
  | cleanup {t s : Sparse.State} : CleanupWorld m t s → Phase m t s

/-- Allocation chooses the concrete model, including its fresh cell and
scope token, at the instantiated entry. -/
@[expose] def CallerWorld (target source : Program) (scalar : ScalarRel) : World :=
  fun t s => ∃ m : Model, m.targetProgram = target ∧ m.sourceProgram = source ∧ m.scalarRel = scalar ∧ Phase m t s

/-- The local semantic contracts of the two actual callers. At f the
callee returns the Reserved activation site. At g it returns the Active
protector and the caller heaplets retained from the call snapshot. -/
structure LocalCalls (m : Model) : Prop where
  f : ∃ fn, m.sourceProgram "f" = some fn
  g : ∃ fn, m.sourceProgram "g" = some fn
  reserved : LookupRelAt m.targetProgram m.sourceProgram "f" m.resultRel m.resultRel
    (fun _ _ => Reserved m)
  active : ∀ entryT entryS, LookupRelAt m.targetProgram m.sourceProgram "g" m.resultRel m.resultRel
    (fun _ _ => CallOwnership m m.allowed entryT entryS)

/-- Checked source-indexed table contract and the two actual source entries. -/
structure Tables (target source : Program) (allowed : Sparse.Place → Prop) (scalar : ScalarRel)
    (args : ResultRel) : Prop where
  related : Callee.ProgramRel target source allowed scalar args
  f : ∃ body, source "f" = some body
  g : ∃ body, source "g" = some body

/-- Only the callees of the whole expression need a body certificate.
A driver such as main can be installed in the same physical table. -/
structure CallTables (target source : Program) (allowed : Sparse.Place → Prop) (scalar : ScalarRel)
    (args : ResultRel) : Prop where
  related : ∀ name, name = "f" ∨ name = "g" → ∀ fnS, source name = some fnS →
    ∃ fnT, target name = some fnT ∧ ∀ v w, args v w →
      Callee.Body allowed scalar args (fnT.apply v) (fnS.apply w)
  f : ∃ body, source "f" = some body
  g : ∃ body, source "g" = some body

theorem Tables.onCalls {target source : Program} {allowed : Sparse.Place → Prop} {scalar : ScalarRel} {args : ResultRel}
    (tables : Tables target source allowed scalar args) : CallTables target source allowed scalar args :=
  ⟨fun name _ => tables.related name, tables.f, tables.g⟩

/-- The literal frozen expression with its three incoming operands exposed. -/
@[expose] def withOperands (input argF argG : Source.Expr) (target : Bool) : Source.Expr :=
  let x := Expr.var "x"
  let c := Expr.var "c"
  let newPlace := .letE (some "x") (.alloc 1) (seq (.write x input) x)
  let store := .write (.deref (.copy x) 1) (.val [.integer (if target then 0 else 10)])
  .letE (some "c") .initCall
    (.letE (some "x") newPlace
      (seq (Entry.Allocation.retagPlace x c)
        (seq (.call (.val [.function "f"]) argF)
          (seq store (seq (.call (.val [.function "g"]) argG) (suffixWith x c target))))))

@[expose] def expression (target : Bool) : Source.Expr :=
  withOperands (.var "i") (.var "f_closure_arg") (.var "g_closure_arg") target

/-- Related assignments to the three free names, with the existing caller
allocation and its well-formedness and disjoint public write premises. -/
structure Initial (allowed : Sparse.Place → Prop) (scalar : ScalarRel) (args : ResultRel)
    (view : HeapletView) (owners : CallMap) (loc : Location) (old : Sparse.NumericTag)
    (env : Environment) (t s : Sparse.State) : Prop where
  related : StateRel scalar view owners t s
  wfT : Source.StateWF t
  wfS : Source.StateWF s
  rootT : Entry.RootReferent t loc old
  rootS : Entry.RootReferent s loc old
  byte : PublicAt scalar t.heap s.heap loc
  bounds : Entry.OwnersBelow owners s.nextTag
  writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p
  input : env.lookup "i" = some (.val [.pointer loc old], .val [.pointer loc old])
  f : ∃ v w, env.lookup "f_closure_arg" = some (v, w) ∧ args v w
  g : ∃ v w, env.lookup "g_closure_arg" = some (v, w) ∧ args v w

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
