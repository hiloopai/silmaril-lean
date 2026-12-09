module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Restore
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Administrative

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program ScalarRel overwrite seq)
open Example18.OpenCall.Context.Coherent.Pool (Component Compatible SlotRelated)
open Example18.OpenCall.Context.Coherent.Pool.Growing
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership

private def keepWorld {target source : Program} (base : Component target source Eq) (world : Sparse.State → Sparse.State → Prop)
    (keeps : ∀ {t s u v}, base.effect t s u v → world t s → world u v) :
    Component target source Eq where
  world t s := base.world t s ∧ world t s
  sim := {
    related := fun r t s => base.sim.related r t s ∧ world t.2 s.2
    state := fun held => ⟨base.sim.state held.1, held.2⟩
    ready := fun held ready => base.sim.ready held.1 ready
    advance := by
      intro _ _ _ _ held actual
      obtain ⟨n, rank, back, trace, smaller, next, effect⟩ := base.advance held.1 actual
      exact ⟨n, rank, back, trace, smaller, next, keeps effect held.2⟩
    finish := by
      intro _ _ _ _ held ready
      obtain ⟨n, w, back, trace, next, seen, effect⟩ := base.finish held.1 ready
      exact ⟨w, n, back, trace, ⟨next, keeps effect held.2⟩, seen⟩ }
  effect := base.effect
  advance := by
    intro _ _ _ _ held actual
    obtain ⟨n, rank, back, trace, smaller, next, effect⟩ := base.advance held.1 actual
    exact ⟨n, rank, back, trace, smaller, ⟨next, keeps effect held.2⟩, effect⟩
  finish := by
    intro _ _ _ _ held ready
    obtain ⟨n, w, back, trace, next, seen, effect⟩ := base.finish held.1 ready
    exact ⟨n, w, back, trace, ⟨next, keeps effect held.2⟩, seen, effect⟩

variable {target source : Program} {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {assigned : Assignment}

private abbrev memoryWorld (rel : ScalarRel) (view : HeapletView) (owners : CallMap) (t s : Sparse.State) :=
  StateRel rel view owners t s ∧ Source.StateWF s

private theorem memory_frame {i : Nat} {t s u v : Sparse.State}
    (effect : Effect view assigned i t s u v) (held : memoryWorld rel view owners t s) :
    memoryWorld rel view owners u v :=
  ⟨state_after_effect effect held.1, wf_after_effect effect held.2⟩

private theorem pure (view : HeapletView) (assigned : Assignment) (i : Nat) (t s : Sparse.State) :
    Effect view assigned i t s t s := .pure

private def admin (target source : Program) (view : HeapletView) (assigned : Assignment) :=
  Administrative.withEffects (target := target) (source := source) (Effect view assigned) (pure view assigned)

def slots (target source : Program) (rel : ScalarRel) (view : HeapletView)
    (owners : CallMap) (assigned : Assignment) (i : Nat) : Component target source Eq :=
  keepWorld (admin target source view assigned i) (memoryWorld rel view owners)
    (fun effect => memory_frame ((Administrative.withEffects_effect ..).mp effect))

theorem effect_iff {i : Nat} {t s u v : Sparse.State} :
    (slots target source rel view owners assigned i).effect t s u v ↔ Effect view assigned i t s u v := by
  exact Administrative.withEffects_effect ..

theorem compatible : Compatible (slots target source rel view owners assigned) := by
  have base := Administrative.withEffects_compatible (target := target) (source := source)
    (Effect view assigned) (pure view assigned)
  constructor
  · intro i j r a b t s u v apart effect held
    exact ⟨base.related apart effect held.1, memory_frame (effect_iff.mp effect) held.2⟩
  · intro i j t s u v apart effect held
    exact ⟨base.world apart effect held.1, memory_frame (effect_iff.mp effect) held.2⟩

private theorem code_at {size i rank : Nat} {t s : Sparse.State} {e : Source.Expr}
    (related : StateRel rel view owners t s) (wf : Source.StateWF s) (code : Administrative.Code e) :
    At (slots target source rel view owners assigned) size i rank t s (asThread e) (asThread e) := by
  have held := Administrative.withEffects_code (target := target) (source := source)
    (Effect view assigned) (pure view assigned) (i := i) (r := rank) (t := t) (s := s) code
  apply At.ordinary
  rcases held with ⟨a, b, atA, atB, sim⟩ | ⟨v, w, atA, atB, zero, world, seen⟩
  · exact .inl ⟨a, b, atA, atB, sim, related, wf⟩
  · exact .inr ⟨v, w, atA, atB, zero, ⟨world, related, wf⟩, seen⟩

theorem result_at {size i rank : Nat} {t s : Sparse.State} (v : Source.Result)
    (related : StateRel rel view owners t s) (wf : Source.StateWF s) :
    At (slots target source rel view owners assigned) size i rank t s (asThread v.toExpr) (asThread v.toExpr) :=
  code_at related wf (.result v)

theorem certify_owned_fork {size i rank : Nat} {t s : Sparse.State} {pt ps ct cs : Source.Expr}
    {block : Block} {tag : Sparse.NumericTag} {old value : Sparse.Scalar}
    (before : StateRel rel view owners t s) (wf : Source.StateWF s)
    (owned : LocalByte view assigned i block tag old s)
    (parent : ∀ {u v}, StateRel rel view owners u v → Source.StateWF v →
      LocalByte view assigned i block tag value v →
      At (slots target source rel view owners assigned) size i rank u v (asThread pt) (asThread ps))
    (childRank : Nat → Nat)
    (child : ∀ {u v}, StateRel rel view owners u v → Source.StateWF v → ∀ j, size ≤ j →
      At (slots target source rel view owners assigned) size j (childRank j) u v (asThread ct) (asThread cs)) :
    At (slots target source rel view owners assigned) size i rank t s
      (asThread (seq (.fork ct) pt))
      (asThread (seq (Callee.store ⟨(block, 0), tag, 1⟩ value) (seq (.fork cs) ps))) := by
  let parts {u v} (hist : Foreign (slots target source rel view owners assigned) i t s u v) :
      memoryWorld rel view owners u v ∧ LocalByte view assigned i block tag old v :=
    preserve_foreign hist (Inv := fun a b => memoryWorld rel view owners a b ∧ LocalByte view assigned i block tag old b)
      ⟨⟨before, wf⟩, owned⟩
      (fun apart effect held => ⟨memory_frame (effect_iff.mp effect) held.1,
        effect_foreign_byte (effect_iff.mp effect) apart.symm held.2⟩)
  let restored {u v} (hist : Foreign (slots target source rel view owners assigned) i t s u v) :=
    replay_owned_write (program := source) (tail := seq (.fork cs) ps)
      (parts hist).1.1 (parts hist).1.2 (parts hist).2 value
  let replay : ForkReplay (slots target source rel view owners assigned) i
      (seq (Callee.store ⟨(block, 0), tag, 1⟩ value) (seq (.fork cs) ps))
      (seq (.fork cs) ps) t s :=
    ⟨fun _ v => overwrite v (block, 0) value,
      fun hist => ⟨2, (restored hist).1, effect_iff.mpr (restored hist).2.effect⟩⟩
  exact .replayFork replay childRank
    (fun hist => .discard (.val [.poison]) (.val [.poison])
      (parent (restored hist).2.related (restored hist).2.wf (restored hist).2.selected))
    (fun hist j fresh => child (restored hist).2.related (restored hist).2.wf j fresh)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
