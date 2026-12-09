module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Prefix.Defs

/-!
# Example 18 open calls in the sparse model

The fragment uses `CallPS`, `LetPS` and one-byte `WriteBS`/`WriteIS` from the
[frozen artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
pinned in `PLDI25.Defs`. Public writes may change heap values. The admitted
writes below are successful accesses whose borrow-tree update is a fixed point.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall

abbrev ResultRel := Source.Result → Source.Result → Prop
abbrev ScalarRel := Sparse.Scalar → Sparse.Scalar → Prop
abbrev LeafStep := Concurrent.Step Source.Expr Source.Result Sparse.State

structure Function where
  parameter : String
  body : Source.Expr

@[expose] def Function.apply (fn : Function) (arg : Source.Result) : Source.Expr :=
  fn.body.subst fn.parameter arg

abbrev Program := String → Option Function

@[expose] def callExpr (name : String) (arg : Source.Result) : Source.Expr :=
  .call (.val [.function name]) arg.toExpr

@[expose] def seq (first rest : Source.Expr) : Source.Expr := .letE none first rest

@[expose] def overwrite (s : Sparse.State) (loc : Location) (value : Sparse.Scalar) : Sparse.State :=
  { s with heap := fun l => if l = loc then some value else s.heap l }

inductive PureHead (program : Program) : Source.Expr → Source.Expr → Prop where
  | callPS {name arg fn} : program name = some fn →
      PureHead program (callExpr name arg) (fn.apply arg)
  | letPS {binder rhs rest r} : Expr.toResult rhs = some r →
      PureHead program (.letE binder rhs rest) (rest.bindResult binder r)
  /-- Frozen `expr_semantics.v:456–457`. Take the pointer to a result place. -/
  | refPS (p : Sparse.Place) :
      PureHead program (.ref (.place p)) (.val [.pointer p.location p.tag])
  /-- Frozen `expr_semantics.v:464–467`. Dispatch takes the actual
  nonnegative integer scrutinee, preserves state and spawns no threads. -/
  | casePS {i : Int} {branches : List Source.Expr} {out : Source.Expr} :
      0 ≤ i → branches[i.toNat]? = some out → PureHead program (.caseE (.val [.integer i]) branches) out

/-- The write combines the existing byte-range borrow update with the heap
overwrite of one allocated scalar. The full head rule allows a changed tree. -/
inductive Head (program : Program) : Source.HeadRelation where
  | pure {s e e'} : PureHead program e e' → Head program e s e' s []
  | write {s : Sparse.State} {p : Sparse.Place} {old value tree next} :
      p.size = 1 → s.heap p.location = some old → s.blocks p.location.1 = some tree →
      ProtectedWrite.write tree s.calls p = some next →
      Head program (.write (.place p) (.val [value])) s (.val [.poison])
        { overwrite s p.location value with
          blocks := replaceBlock s.blocks p.location.1 next } []

@[expose] def leaf (program : Program) : LeafStep :=
  fun s e next s' => ∃ e', Source.PrimStep (Head program) e s e' s' [] ∧ next = asThread e'

/-- The caller's frame on the two heaps. The phase is Reserved before `f`
and Active before `g`. The singleton logical payload and the independent
runtime snapshot are both retained. -/
structure Frame (view : HeapletView) (owners : CallMap) (call : CallId)
    (tag : Tag) (pointerCell loc : Location) (phase : Permission)
    (target source : Sparse.State) : Prop where
  token : owners call = some [(tag, loc)]
  localCell : view.localAt pointerCell
  targetPointer : target.heap pointerCell = some (.pointer loc (tag.getLastD 0))
  sourcePointer : source.heap pointerCell = some (.pointer loc (tag.getLastD 0))
  uniqueActive : phase = .active → view.uniqueActiveAt tag loc
  protectedEntry : ∃ tree item, source.blocks loc.1 = some tree ∧ item ∈ tree ∧
    item.info.path = tag ∧ item.info.protector = some ⟨call, .strong⟩ ∧
    item.effective loc.2 = ⟨.initialized, phase⟩
  footprint : ∀ b tree, source.blocks b = some tree → ∀ item ∈ tree, ∀ off,
    item.info.protector.map Protector.call = some call →
    (item.effective off).init = .initialized → b = loc.1 ∧ off = loc.2 ∧ item.info.path = tag

/-- The shared data needed at either call boundary in the restricted model. -/
structure FramedState (scalarRel : ScalarRel) (view : HeapletView) (owners : CallMap)
    (call : CallId) (tag : Tag) (pointerCell loc : Location) (phase : Permission)
    (target source : Sparse.State) : Prop where
  related : StateRel scalarRel view owners target source
  wf : Source.StateWF source
  frame : Frame view owners call tag pointerCell loc phase target source

/-- The part of the state retained by an admitted call. Heaplet values are
framed, including the protected scalar before it has an Active witness.
All block trees and the domains on both sides are also retained. -/
structure PreservesCaller (view : HeapletView) (owners : CallMap) (loc : Location)
    (target source target' source' : Sparse.State) : Prop where
  heaplets : ∀ l, l = loc ∨ view.privateAt owners l →
    target'.heap l = target.heap l ∧ source'.heap l = source.heap l
  targetDomain : ∀ l, (target'.heap l).isSome = (target.heap l).isSome
  sourceDomain : ∀ l, (source'.heap l).isSome = (source.heap l).isSome
  targetBlocks : target'.blocks = target.blocks
  sourceBlocks : source'.blocks = source.blocks

/-- Paired head effects admitted while the caller retains its frame. The
public write may have distinct stored scalars. Both byte accesses must
succeed, and every borrow entry is unchanged by the successful accesses. -/
inductive PublicHead (targetProgram sourceProgram : Program) (scalarRel : ScalarRel)
    (view : HeapletView) (owners : CallMap) (loc : Location) :
    Source.Expr → Sparse.State → Source.Expr → Sparse.State →
    Source.Expr → Sparse.State → Source.Expr → Sparse.State → Prop where
  | pure {t s : Sparse.State} {et es et' es'} :
      PureHead targetProgram et et' → PureHead sourceProgram es es' →
      PublicHead targetProgram sourceProgram scalarRel view owners loc et t et' t es s es' s
  | write {t s : Sparse.State} {p : Sparse.Place} {oldT oldS valueT valueS treeT treeS} :
      p.size = 1 →
      p.location ≠ loc →
      ¬ view.privateAt owners p.location →
      t.heap p.location = some oldT → s.heap p.location = some oldS →
      t.blocks p.location.1 = some treeT → s.blocks p.location.1 = some treeS →
      ProtectedWrite.write treeT t.calls p = some treeT →
      ProtectedWrite.write treeS s.calls p = some treeS →
      scalarRel valueT valueS →
      PublicHead targetProgram sourceProgram scalarRel view owners loc
        (.write (.place p) (.val [valueT])) t (.val [.poison]) (overwrite t p.location valueT)
        (.write (.place p) (.val [valueS])) s (.val [.poison]) (overwrite s p.location valueS)

/-- A certificate for returning bodies in the restricted model. Each head
performs one step on each side under its own evaluation context. The only
return premise is a relation on the two results. -/
inductive PublicRun (targetProgram sourceProgram : Program) (scalarRel : ScalarRel)
    (resultRel : ResultRel) (view : HeapletView) (owners : CallMap) (loc : Location) :
    Source.Expr → Sparse.State → Source.Expr → Sparse.State →
    Source.Result → Sparse.State → Source.Result → Sparse.State → Prop where
  | ret {t s : Sparse.State} {rt rs} : resultRel rt rs →
      PublicRun targetProgram sourceProgram scalarRel resultRel view owners loc
        rt.toExpr t rs.toExpr s rt t rs s
  | step {t s t' s' finalT finalS : Sparse.State} {kT kS : List Source.Frame}
      {et es et' es' rt rs} :
      PublicHead targetProgram sourceProgram scalarRel view owners loc et t et' t' es s es' s' →
      PublicRun targetProgram sourceProgram scalarRel resultRel view owners loc
        (Source.fill kT et') t' (Source.fill kS es') s' rt finalT rs finalS →
      PublicRun targetProgram sourceProgram scalarRel resultRel view owners loc
        (Source.fill kT et) t (Source.fill kS es) s rt finalT rs finalS

/-- Pair of positive, single-slot runs. The steps on either side can be part
of a larger leaf relation covering the surrounding prefix. -/
structure ContinuationRun (targetStep sourceStep : LeafStep) (firstT firstS lastT lastS : Thread)
    (t s t' s' : Sparse.State) : Prop where
  target : ∃ n, 0 < n ∧ Concurrent.LocalSteps targetStep n firstT t lastT t'
  source : ∃ n, 0 < n ∧ Concurrent.LocalSteps sourceStep n firstS s lastS s'

@[expose] def Includes (step : LeafStep) (program : Program) : Prop :=
  ∀ ⦃s e next s'⦄, leaf program s e next s' → step s e next s'

/-- The exact post-call terms after the anonymous let discards the result.
`f` resumes at the paired activation writes, and `g` resumes at the
source-only write and the target's corresponding `Free`. -/
@[expose] def afterG (pointerCell : Sparse.Place) (call : CallId) (isTarget : Bool) : Source.Expr :=
  let cleanup := seq (.free (.place pointerCell)) (exit call)
  if isTarget then cleanup
  else seq (.write (.deref (.copy (.place pointerCell)) 1) (.val [.integer 0])) cleanup

@[expose] def afterF (pointerCell : Sparse.Place) (call : CallId)
    (argG : Source.Result) (isTarget : Bool) : Source.Expr :=
  seq (.write (.deref (.copy (.place pointerCell)) 1) (.val [.integer (if isTarget then 0 else 10)]))
    (seq (callExpr "g" argG) (afterG pointerCell call isTarget))

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
