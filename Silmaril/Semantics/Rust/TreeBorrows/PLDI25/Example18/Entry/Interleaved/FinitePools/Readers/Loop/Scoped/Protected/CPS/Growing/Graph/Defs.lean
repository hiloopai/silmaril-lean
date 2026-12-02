module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph

open OpenCall (Program ScalarRel seq callExpr)
open PhaseScheduler (Model Slot)
open Callee.Read (BodyUsing nestedBind)

/-- The finite list of ordinary call names admitted by the certificate. -/
abbrev Helpers := List String

/-- Boolean arm indices in the frozen two-arm case syntax. -/
inductive Guard : Sparse.Scalar → Bool → Prop where
  | zero : Guard (.integer 0) false
  | one : Guard (.integer 1) true

/-- Safety will justify the source index. This certificate transports the
source's arm to the related target scalar. -/
abbrev GuardAgreement (rel : ScalarRel) : Prop :=
  ∀ {target source choice}, rel target source → Guard source choice → Guard target choice

/-- Open continuation syntax for scalar substitution. Named binders may
shadow one another. Helper calls in an open template have literal scalar
arguments, so replay can check dispatch independently of substituted data. -/
inductive Template (helpers : Helpers) : Source.Expr → Prop where
  | value (values) : Template helpers (.val values)
  | place (p) : Template helpers (.place p)
  | var (name) : Template helpers (.var name)
  | copy {e} : Template helpers e → Template helpers (.copy e)
  | write {lhs rhs} : Template helpers lhs → Template helpers rhs → Template helpers (.write lhs rhs)
  | letE {binder lhs rhs} : Template helpers lhs → Template helpers rhs → Template helpers (.letE binder lhs rhs)
  | invoke {name v} : name ∈ helpers → Template helpers (callExpr name (.val [v]))
  | caseE {arg zero one} : Template helpers arg → Template helpers zero → Template helpers one →
      Template helpers (.caseE arg [zero, one])

/-- Finite related syntax at the current evaluation point. The invocation
rule checks a concrete table name and paired scalar arguments. Expanding
that call consumes a physical selection on each side. -/
inductive Body (helpers : Helpers) (reads writes : Sparse.Place → Prop) (rel : ScalarRel) :
    Source.Expr → Source.Expr → Prop where
  | flat {t s} : BodyUsing reads writes rel t s → Body helpers reads writes rel t s
  | invoke {name v w} : name ∈ helpers → rel v w →
      Body helpers reads writes rel (callExpr name (.val [v])) (callExpr name (.val [w]))
  | bind {t s} : Body helpers reads writes rel t s →
      Body helpers reads writes rel (nestedBind t) (nestedBind s)
  | letResult {name t s kT kS} :
      Body helpers reads writes rel t s → Template helpers kT → Template helpers kS →
      (∀ {v w}, rel v w → Body helpers reads writes rel
        (kT.bindResult (some name) (.val [v])) (kS.bindResult (some name) (.val [w]))) →
      Body helpers reads writes rel (.letE (some name) t kT) (.letE (some name) s kS)
  | sequence {t s kT kS} : Body helpers reads writes rel t s → Body helpers reads writes rel kT kS →
      Body helpers reads writes rel (seq t kT) (seq s kS)

  | store {p v w t s} : writes p → rel v w → Body helpers reads writes rel t s →
      Body helpers reads writes rel (seq (Callee.store p v) t) (seq (Callee.store p w) s)
  | stored {t s} : Body helpers reads writes rel t s →
      Body helpers reads writes rel (seq (.val [.poison]) t) (seq (.val [.poison]) s)
  | loadCase {p t0 t1 s0 s1} : reads p → GuardAgreement rel →
      Body helpers reads writes rel t0 s0 → Body helpers reads writes rel t1 s1 →
      Body helpers reads writes rel (.caseE (.copy (.place p)) [t0, t1]) (.caseE (.copy (.place p)) [s0, s1])
  | loadedCase {v w t0 t1 s0 s1} : rel v w → GuardAgreement rel →
      Body helpers reads writes rel t0 s0 → Body helpers reads writes rel t1 s1 →
      Body helpers reads writes rel (.caseE (.val [v]) [t0, t1]) (.caseE (.val [w]) [s0, s1])

/-- A continuation that writes the captured scalar to every selected
place and returns it. The list can be empty or revisit a byte. -/
@[expose] def capturedStores (name : String) : List Sparse.Place → Source.Expr
  | [] => .var name
  | p :: rest => seq (.write (.place p) (.var name)) (capturedStores name rest)

/-- Each body has a finite syntax certificate. Calls inside a body are
leaves of that certificate, so installed helpers may call each other. -/
structure Tables (target source : Program) (names : Helpers)
    (reads writes : Sparse.Place → Prop) (rel : ScalarRel) : Prop where
  installed : ∀ {name}, name ∈ names →
    ∃ fnT fnS, target name = some fnT ∧ source name = some fnS ∧
      ∀ {v w}, rel v w → Body names reads writes rel (fnT.apply (.val [v])) (fnS.apply (.val [w]))
  /-- Source replay must inspect the real helper body even when no target
  scalar is known to be related to the source argument. -/
  sourceBody : ∀ {name fn}, name ∈ names → source name = some fn →
    ∀ v, ∃ paired, Body names reads writes rel paired (fn.apply (.val [v]))

abbrev EntryBodies (target source : Program) (names : Helpers)
    (argT argS : Source.Result) (reads writes : Sparse.Place → Prop) (rel : ScalarRel) :=
  ∃ fnT fnS, target "g" = some fnT ∧ source "g" = some fnS ∧
    Body names reads writes rel (fnT.apply argT) (fnS.apply argS)

inductive Pending (m : Model) (reads : Sparse.Place → Prop) (names : Helpers) :
    Source.Expr → Source.Expr → Prop where
  | dispatch : Pending m reads names (callExpr "g" m.argGT) (callExpr "g" m.argGS)
  | body {t s} : Body names reads m.allowed m.scalarRel t s → Pending m reads names t s

/-- A checked callee reduction exposes its paired heap effect. Both continuations
retain the active world, including the operational protector. -/
abbrev EffectAdvance (m : Model) (reads : Sparse.Place → Prop) (names : Helpers)
    (a b : Source.Expr) (t s : Sparse.State) : Prop :=
  ∃ nextT nextS t' s', Activation.Step m.targetProgram t (seq a m.restGT) nextT t' ∧
    (∀ {peer after}, Activation.Step m.targetProgram t (seq a m.restGT) peer after →
      peer = nextT ∧ after = t') ∧
    Activation.Step m.sourceProgram s (seq b m.restGS) nextS s' ∧
    Readers.ReaderNext (Pending m reads names) m.restGT m.restGS nextT nextS ∧
    Readers.ActiveReaderUsing m reads t' s' ∧ Callee.Read.AccessEffect m.allowed m.scalarRel t s t' s'

abbrev Tail (m : Model) (reads : Sparse.Place → Prop) (names : Helpers) :=
  CPS.TailUsing m reads (Pending m reads names)

abbrev Phase (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop) (names : Helpers) :=
  CPS.PhaseUsing m plan reads (Pending m reads names)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph
