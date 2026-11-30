module

import Silmaril.SSA.Isotope.Bridge.NamedFlat.Phi.TraceReplay.Thms

/-! # A checked conventional φ row with two ordered unit exits -/

namespace Silmaril.Isotope.Bridge.NamedFlat.Phi.TraceReplay.Tests

open Silmaril.Elgot
open Silmaril.SSA.LambdaRTL
open Silmaril.SSA.LambdaRTL.CFG.Cyclic
open LambdaSSA.Acyclic.Positional.Capture (ReplayEqv)
open LetSeq.StraightLine.Structural (Event Trace)
open Silmaril.Semantics.NondeterministicTrace (Finite)
open scoped LetCase.Structural.Finite LetSeq.StraightLine.Structural

private inductive Op | choose
  deriving DecidableEq

private instance : LetCase.Structural.Finite.Signature Op where
  source _ := .unit
  target _ := .sum .unit .unit

private inductive Reg | payload | leftReply | rightReply | unused
  deriving DecidableEq

private inductive Label | dispatch | left | right
  deriving DecidableEq

private def exits : List (Option Label) := [some .left, some .right]
private def exitType (_ : Option Label) : Ty Empty := .unit

private def dispatch : CFG.Body Reg (Option Label) Op :=
  .term (.case (.app .choose (.var .payload))
    .leftReply (.br (some .left) .unit) .rightReply (.br (some .right) .unit))

/-- The second source writes one extra unit before dispatch. Both execute
the primitive after taking a real predecessor-keyed φ row. -/
private def graph (extra : Bool) : Phi.Graph Reg Label Op :=
  ⟨.term (Phi.br .dispatch),
    [(.dispatch, ⟨[⟨.payload, [(none, .unit)]⟩],
      if extra then .let1 .unused (.val .unit) dispatch else dispatch⟩)]⟩

private def source (extra : Bool) : Source Op Reg Label .nil exits exitType where
  graph := graph extra
  inputs := []
  arrivals := [(.dispatch, [])]
  rank := fun _ => 0
  types := fun _ => .unit
  captures := Fin.elim0
  distinct := fun {i} => i.elim0
  inScope := by cases extra <;> decide +kernel
  claimed := by cases extra <;> decide +kernel
  acyclic := by cases extra <;> decide +kernel
  plain := by cases extra <;> decide +kernel
  covered := by simp
  certified := by cases extra <;> decide +kernel
  declared i := i.elim0

private def packed (extra : Bool) : Checked (source extra) where
  flat := (source extra).pack.get (by cases extra <;> decide +kernel)
  packed := (Option.some_get _).symm
  size := 0
  count := by cases extra <;> decide +kernel
  shape := by cases extra <;> decide +kernel
  ranked := by cases extra <;> decide +kernel

example : (source false).graph ≠ (source true).graph := by
  intro equal
  have blocks := congrArg Phi.Graph.blocks equal
  simp [source, graph, dispatch] at blocks

private theorem trace_apply (extra : Bool) (input : PUnit) :
    (source extra).orderedTrace input =
      (LetSeq.StraightLine.Structural.model (α := Empty) (Φ := Op)).eval .choose PUnit.unit >>= fun reply =>
        pure (Sum.elim (fun _ => (0, .unit)) (fun _ => (1, .unit)) reply) := by
  let named := NamedFlat.erasureModel (primitive Op) failure
  let loop := Phi.OrderedExits.step named (graph extra)
  have left (store : Reg → Runtime) :
      iter loop (some .dispatch, some .left, .unit, store) = pure (some .left, .unit) := by
    rw [congrFun (LawfulElgotMonad.fixpoint loop) (some .dispatch, some .left, .unit, store)]
    have step : loop (some .dispatch, some .left, .unit, store) = pure (.inl (some .left, .unit)) := rfl
    rw [step, pure_bind]
    rfl
  have right (store : Reg → Runtime) :
      iter loop (some .dispatch, some .right, .unit, store) = pure (some .right, .unit) := by
    rw [congrFun (LawfulElgotMonad.fixpoint loop) (some .dispatch, some .right, .unit, store)]
    have step : loop (some .dispatch, some .right, .unit, store) = pure (.inl (some .right, .unit)) := rfl
    rw [step, pure_bind]
    rfl
  let store := (source extra).store input ∘ some ∘ Sum.inl
  let block : Phi.Block Reg Label Op :=
    ⟨[⟨.payload, [(none, .unit)]⟩], if extra then .let1 .unused (.val .unit) dispatch else dispatch⟩
  have found : Phi.OrderedExits.lookup (graph extra) (some .dispatch) = some block := rfl
  have first := Phi.OrderedExits.step_internal named (graph extra) none (some .dispatch) .unit store found
  change loop (none, some .dispatch, .unit, store) = _ at first
  change ((pure (none, some Label.dispatch, .unit, store) >>= iter loop) >>= _) = _
  rw [pure_bind, congrFun (LawfulElgotMonad.fixpoint loop) (none, some .dispatch, .unit, store), first]
  simp only [← bind_pure_comp, bind_assoc, pure_bind, Sum.elim_inr]
  have evaluated (σ : Reg → Runtime) (unit : σ .payload = .unit) :
      Phi.OrderedExits.execute named (some .dispatch) dispatch σ =
        (primitive Op .choose .unit >>= fun v => do
          let reply ← named.split v
          match reply with
          | .inl a => pure (some .dispatch, some .left, .unit, upd σ .leftReply a)
          | .inr b => pure (some .dispatch, some .right, .unit, upd σ .rightReply b)) := by
    simp [Phi.OrderedExits.execute, dispatch, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval, named,
      NamedFlat.erasureModel, unit, bind_assoc]
    exact bind_congr fun _ => bind_congr fun reply => by cases reply <;> rfl
  have effect : primitive Op .choose .unit =
      ((LetSeq.StraightLine.Structural.model (α := Empty) (Φ := Op)).eval .choose PUnit.unit >>= fun b =>
        pure (Silmaril.Isotope.Semantics.encodeValue Atoms (instrTrg Op.choose) b)) :=
    primitive_compatible Op.choose PUnit.unit
  have finish (σ : Reg → Runtime) (unit : σ .payload = .unit) :
      (Phi.OrderedExits.execute named (some .dispatch) dispatch σ >>= fun out =>
        iter loop out >>= fun p => pure (treeExitNumber exits p)) =
      ((LetSeq.StraightLine.Structural.model (α := Empty) (Φ := Op)).eval .choose PUnit.unit >>= fun reply =>
        pure (Sum.elim (fun _ => (0, .unit)) (fun _ => (1, .unit)) reply)) := by
    rw [evaluated σ unit, effect]
    simp only [bind_assoc, pure_bind]
    apply bind_congr
    intro reply
    cases reply with
    | inl a =>
      cases a
      have split : named.split (Semantics.encodeValue Atoms (instrTrg Op.choose) (.inl PUnit.unit)) =
          pure (.inl .unit) := rfl
      rw [split, pure_bind]
      change (pure (some Label.dispatch, some Label.left, (Silmaril.Isotope.Value.unit : Runtime), upd σ .leftReply .unit) >>= _) = _
      rw [pure_bind, left, pure_bind]
      rfl
    | inr b =>
      cases b
      have split : named.split (Semantics.encodeValue Atoms (instrTrg Op.choose) (.inr PUnit.unit)) =
          pure (.inr .unit) := rfl
      rw [split, pure_bind]
      change (pure (some Label.dispatch, some Label.right, (Silmaril.Isotope.Value.unit : Runtime), upd σ .rightReply .unit) >>= _) = _
      rw [pure_bind, right, pure_bind]
      rfl
  cases extra
  · exact finish _ rfl
  · change ((pure (Silmaril.Isotope.Value.unit : Runtime) >>= fun v =>
      Phi.OrderedExits.execute named (some .dispatch) dispatch
        (upd (Phi.assign named none store block.rows store) .unused v)) >>= _) = _
    rw [pure_bind]
    exact finish _ rfl

example :
    ReplayEqv false [] (packed false).lowered (packed true).lowered
      ([.unit, .unit] : List (Ty Empty)) :=
  (orderedTrace_iff_lowering_replay (packed false) (packed true) .nil).mp
    (funext fun input => (trace_apply false input).trans (trace_apply true input).symm)

private def event (reply : PUnit ⊕ PUnit) : Event (α := Empty) (Φ := Op) :=
  ⟨.choose, PUnit.unit, reply⟩

example :
    ((0, .unit), FreeMonoid.of (event (.inl PUnit.unit))) ∈ ((source false).orderedTrace PUnit.unit).outcomes ∧
    ((1, .unit), FreeMonoid.of (event (.inr PUnit.unit))) ∈ ((source false).orderedTrace PUnit.unit).outcomes := by
  rw [trace_apply]
  constructor
  · exact Finite.mem_bind.mpr ⟨.inl PUnit.unit, _, 1, ⟨.inl PUnit.unit, rfl⟩, by rfl, mul_one _⟩
  · exact Finite.mem_bind.mpr ⟨.inr PUnit.unit, _, 1, ⟨.inr PUnit.unit, rfl⟩, by rfl, mul_one _⟩

end Silmaril.Isotope.Bridge.NamedFlat.Phi.TraceReplay.Tests
