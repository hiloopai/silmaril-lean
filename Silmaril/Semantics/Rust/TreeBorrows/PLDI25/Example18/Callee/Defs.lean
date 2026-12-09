module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.Defs

/-!
# Ranked simulation of related callees in PLDI 2025 Example 18

The admitted substituted bodies contain literal results, paired public
one-scalar stores, and administrative lets on either side. Call dispatch
follows `simulation/gen_log_rel.v:29–34` and
`simulation/closed_sim.v:629–693` in the pinned artifact.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee

open OpenCall (Program Function ScalarRel ResultRel FramedState seq)

@[expose] def store (p : Sparse.Place) (v : Sparse.Scalar) : Source.Expr :=
  .write (.place p) (.val [v])

/-- The existing post-entry heads used to check callee bodies. -/
@[expose] def BodyHead (program : Program) : Source.HeadRelation :=
  fun e s e' s' spawned => OpenCall.Head program e s e' s' spawned ∨
    SuffixHead e s e' s' spawned ∨ LoadHead e s e' s' spawned

/-- A relation on the substituted syntax. Stores can carry different
related scalars. Either program can add a state-preserving result let. -/
inductive Body (allowed : Sparse.Place → Prop) (scalarRel : ScalarRel) (resultRel : ResultRel) :
    Source.Expr → Source.Expr → Prop where
  | ret {rt rs : Source.Result} : resultRel rt rs → Body allowed scalarRel resultRel rt.toExpr rs.toExpr
  | store {p : Sparse.Place} {vt vs : Sparse.Scalar} {et es : Source.Expr} :
      allowed p → scalarRel vt vs → Body allowed scalarRel resultRel et es →
      Body allowed scalarRel resultRel (seq (Callee.store p vt) et) (seq (Callee.store p vs) es)
  | targetLet {r : Source.Result} {et es : Source.Expr} : Body allowed scalarRel resultRel et es →
      Body allowed scalarRel resultRel (seq r.toExpr et) es
  | sourceLet {r : Source.Result} {et es : Source.Expr} : Body allowed scalarRel resultRel et es →
      Body allowed scalarRel resultRel et (seq r.toExpr es)

/-- Pure projection of the frozen source-indexed program relation. A source
lookup supplies a matching target function and related bodies after
substitution of any related pair of arguments. -/
@[expose] def ProgramRel (target source : Program) (allowed : Sparse.Place → Prop)
    (scalarRel : ScalarRel) (resultRel : ResultRel) : Prop :=
  ∀ name fnS, source name = some fnS →
    ∃ fnT, target name = some fnT ∧
      ∀ argT argS, resultRel argT argS →
        Body allowed scalarRel resultRel (fnT.apply argT) (fnS.apply argS)

/-- State-side evidence for the admitted writes. The checks use only the
allocated domains and the existing sparse access on each side. -/
structure PublicStore (view : HeapletView) (owners : CallMap) (protectedLoc : Location)
    (target source : Sparse.State) (p : Sparse.Place) : Prop where
  size : p.size = 1
  outside : p.location ≠ protectedLoc
  writable : ¬ view.privateAt owners p.location
  allocatedT : (target.heap p.location).isSome = true
  allocatedS : (source.heap p.location).isSome = true
  treeT : ∃ tree, target.blocks p.location.1 = some tree ∧ ProtectedWrite.write tree target.calls p = some tree
  treeS : ∃ tree, source.blocks p.location.1 = some tree ∧ ProtectedWrite.write tree source.calls p = some tree

/-- The physical effect of a single matched callee reduction. The source can
also consume administrative lets around the one permitted paired store. -/
inductive Effect (allowed : Sparse.Place → Prop) (t s : Sparse.State) :
    Sparse.State → Sparse.State → Prop where
  | pure : Effect allowed t s t s
  | write {p : Sparse.Place} {v w : Sparse.Scalar} :
      allowed p → Effect allowed t s (OpenCall.overwrite t p.location v) (OpenCall.overwrite s p.location w)

/-- The shared pure frame used while selected callees run. -/
structure World (allowed : Sparse.Place → Prop) (scalarRel : ScalarRel) (view : HeapletView)
    (owners : CallMap) (call : CallId) (tag : Tag) (cell loc : Location) (phase : Permission)
    (target source : Sparse.State) : Prop where
  framed : FramedState scalarRel view owners call tag cell loc phase target source
  writes : ∀ p, allowed p → PublicStore view owners loc target source p

/-- The selected slot can be at table dispatch or inside the substituted body. -/
inductive Pending (allowed : Sparse.Place → Prop) (scalarRel : ScalarRel) (resultRel : ResultRel) :
    Source.Expr → Source.Expr → Prop where
  | call {name : String} {argT argS : Source.Result} : resultRel argT argS →
      Pending allowed scalarRel resultRel (OpenCall.callExpr name argT) (OpenCall.callExpr name argS)
  | body {eT eS : Source.Expr} : Body allowed scalarRel resultRel eT eS →
      Pending allowed scalarRel resultRel eT eS

/-- The selected call carries its actual two lookups and a certificate
for the bodies after substituting the supplied arguments. A residual
body needs only its structural certificate. -/
inductive Installed (target source : Program) (allowed : Sparse.Place → Prop) (scalarRel : ScalarRel)
    (resultRel : ResultRel) : Source.Expr → Source.Expr → Prop where
  | call {name : String} {argT argS : Source.Result} {fnT fnS : Function} :
      resultRel argT argS → target name = some fnT → source name = some fnS →
      Body allowed scalarRel resultRel (fnT.apply argT) (fnS.apply argS) →
      Installed target source allowed scalarRel resultRel (OpenCall.callExpr name argT) (OpenCall.callExpr name argS)
  | body {eT eS : Source.Expr} : Body allowed scalarRel resultRel eT eS →
      Installed target source allowed scalarRel resultRel eT eS

/-- A selected callee either stays under the lets or resumes both
continuations with related return evidence. -/
inductive CallNextUsing (pending : Source.Expr → Source.Expr → Prop) (resultRel : ResultRel)
    (restT restS : Source.Expr) : Thread → Thread → Prop where
  | pending {eT eS : Source.Expr} : pending eT eS →
      CallNextUsing pending resultRel restT restS (.inl (seq eT restT)) (.inl (seq eS restS))
  | resumed {rt rs : Source.Result} : resultRel rt rs →
      CallNextUsing pending resultRel restT restS (asThread restT) (asThread restS)

abbrev CallNext (allowed : Sparse.Place → Prop) (scalarRel : ScalarRel) (resultRel : ResultRel) :=
  CallNextUsing (Pending allowed scalarRel resultRel) resultRel

/-- For closed runs the resumed expressions are themselves admitted bodies. -/
inductive ThreadRel (allowed : Sparse.Place → Prop) (scalarRel : ScalarRel) (resultRel : ResultRel) :
    Thread → Thread → Prop where
  | body {eT eS : Source.Expr} : Body allowed scalarRel resultRel eT eS →
      ThreadRel allowed scalarRel resultRel (asThread eT) (asThread eS)
  | bound {eT eS restT restS : Source.Expr} : Pending allowed scalarRel resultRel eT eS →
      Body allowed scalarRel resultRel restT restS →
      ThreadRel allowed scalarRel resultRel (.inl (seq eT restT)) (.inl (seq eS restS))

/-- Count the remaining lets and writes in the admitted target syntax.
A target-only result let deletes one constructor. -/
@[expose] def exprRank (e : Source.Expr) : Nat :=
  match e with
  | .letE _ rhs body => exprRank rhs + exprRank body + 1
  | .write _ _ => 1
  | _ => 0
termination_by structural e

@[expose] def rank : Thread → Nat
  | .inl e => exprRank e
  | .inr _ => 0

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee
