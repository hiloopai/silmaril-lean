module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Thms
public import Silmaril.Semantics.NondeterministicTrace.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Model

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Example.ExampleProofs

open LocallyNameless (AbortEquiv)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open LetSeq.StraightLine.Structural (Log)
open scoped LetSeq.StraightLine.Structural

private abbrev closed : BoundEnv Value (.nil : Context 0) := fun i => i.elim0

private theorem pending_iff (bit : Bool) {r : Except (Call Empty Op) (Value .unit)} {w : Log Empty Op} :
    (r, w) ∈ Tagged.outcomes (prun (haltDerivation bit) closed) ↔
      r = .error ⟨.stop bit, PUnit.unit⟩ ∧ w = 1 := by
  let u : Value (instrSrc (τ := Types) (Op.stop bit)) := PUnit.unit
  obtain ⟨k, hk⟩ : ∃ k, prun (haltDerivation bit) closed =
      ((pendingModel (Φ := Op)).eval (Op.stop bit) u >>= k) :=
    ⟨_, by
      change ((pure u >>= (pendingModel (Φ := Op)).eval (Op.stop bit)) >>= _) = _
      rw [pure_bind]
      rfl⟩
  rw [hk, Tagged.mem_bind]
  constructor
  · rintro (⟨c, rfl, hc⟩ | ⟨z, _, _, _, _, _⟩)
    · rcases hc with hc | ⟨y, _⟩
      · obtain ⟨hc, rfl⟩ := Prod.ext_iff.mp hc
        exact ⟨congrArg _ (Except.error.inj hc), rfl⟩
      · exact y.elim
    · exact z.elim
  · rintro ⟨rfl, rfl⟩
    exact .inl ⟨_, rfl, Set.mem_insert _ _⟩

public theorem halt_ne :
    ¬ AbortEquiv false (Γ₀ (α := Empty)) .nil (halt true) (halt false) (.unit : Types) := by
  intro h
  have runs := (abortEquiv_iff_prun (haltDerivation true) (haltDerivation false)).mp h closed
  have mine := (pending_iff true).mpr ⟨rfl, rfl⟩
  rw [runs] at mine
  have calls := Except.error.inj ((pending_iff false).mp mine).1
  cases calls

public theorem atomReplies : RepliesAtomFree Unit AtomOp := by
  intro f
  cases f <;> exact True.intro

public theorem twoAtoms_atomic : Atomic twoAtoms := fun i => ⟨(), by fin_cases i <;> rfl⟩

public theorem use_ne :
    ¬ AbortEquiv false (Ctx.nil : Ctx Empty (Ty Unit)) twoAtoms (useSlot 1) (useSlot 0)
      (.unit : Ty Unit) := by
  intro h
  have runs := (abortEquiv_iff_prun_atomic atomReplies twoAtoms_atomic
    (useDerivation 1) (useDerivation 0)).mp h
  have h1 : twoAtoms.get 1 = .base () := rfl
  have h0 : twoAtoms.get 0 = .base () := rfl
  have mine := (prun_op_pending AtomOp.use (Symbol.var 1 () h1) (atomEnv twoAtoms_atomic)).mpr rfl
  change (_, _) ∈ Tagged.outcomes (prun (useDerivation 1) (atomEnv twoAtoms_atomic)) at mine
  rw [runs] at mine
  have calls := Except.error.inj
    ((prun_op_pending AtomOp.use (Symbol.var 0 () h0) (atomEnv twoAtoms_atomic)).mp mine)
  have values := eq_of_heq (Call.mk.inj calls).2
  have same := symbol_eval_injective twoAtoms_atomic values
  cases same

public theorem oneAtom_atomic : Atomic oneAtom := fun i => ⟨(), by fin_cases i; rfl⟩

private abbrev FreshIn := Val Unit (instrSrc (τ := Ty Unit) ReplyOp.fresh)
private abbrev FreshOut := Val Unit (instrTrg (τ := Ty Unit) ReplyOp.fresh)
private abbrev ConsumeIn := Val Unit (instrSrc (τ := Ty Unit) ReplyOp.consume)

private theorem mem_fresh {r : Except (Call Unit ReplyOp) FreshOut} {w : Log Unit ReplyOp} :
    (r, w) ∈ Tagged.outcomes ((pendingModel (α := Unit) (Φ := ReplyOp)).eval ReplyOp.fresh
      (PUnit.unit : FreshIn)) ↔
      (r = .error ⟨.fresh, (PUnit.unit : FreshIn)⟩ ∧ w = 1) ∨
        ∃ y : FreshOut, r = .ok y ∧ w = FreeMonoid.of ⟨.fresh, (PUnit.unit : FreshIn), y⟩ := by
  change (r, w) ∈ insert _ _ ↔ _
  rw [Set.mem_insert_iff, Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨y, hy⟩)
    · exact .inl h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
      exact .inr ⟨y, rfl, rfl⟩
  · rintro (h | ⟨y, rfl, rfl⟩)
    · exact .inl h
    · exact .inr ⟨y, rfl⟩

private theorem mem_consume_error {x : ConsumeIn} {c : Call Unit ReplyOp} {w : Log Unit ReplyOp} :
    (.error c, w) ∈ Tagged.outcomes ((pendingModel (α := Unit) (Φ := ReplyOp)).eval
      ReplyOp.consume x) ↔ c = ⟨.consume, x⟩ ∧ w = 1 := by
  change (_, w) ∈ insert _ _ ↔ _
  rw [Set.mem_insert_iff, Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨h, rfl⟩ | ⟨_, hy⟩)
    · exact ⟨Except.error.inj h, rfl⟩
    · cases (Prod.mk.inj hy).1
  · rintro ⟨rfl, rfl⟩
    exact .inl ⟨rfl, rfl⟩

private noncomputable abbrev ρ₀ := atomEnv oneAtom_atomic

/-- Consuming the reply of `fresh` differs from consuming the input atom: the
reply is a fresh atom, observed through the later request. -/
public theorem consume_ne :
    ¬ AbortEquiv false (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom consumeReply consumeInput
      (.unit : Ty Unit) := by
  intro h
  have runs := (abortEquiv_iff_prun_of_atomic oneAtom_atomic
    consumeReplyDerivation consumeInputDerivation).mp h
  have reply : prun consumeReplyDerivation ρ₀ =
      ((pendingModel (α := Unit) (Φ := ReplyOp)).eval ReplyOp.fresh (PUnit.unit : FreshIn) >>=
        fun y => (pendingModel (α := Unit) (Φ := ReplyOp)).eval ReplyOp.consume y) := by
    refine (prun_let_op (α := Unit) (f := ReplyOp.fresh) (x := PUnit.unit) rfl _).trans ?_
    congr 1
    funext y
    exact prun_op_of rfl
  have input : prun consumeInputDerivation ρ₀ =
      ((pendingModel (α := Unit) (Φ := ReplyOp)).eval ReplyOp.fresh (PUnit.unit : FreshIn) >>=
        fun _ => (pendingModel (α := Unit) (Φ := ReplyOp)).eval ReplyOp.consume (ρ₀ 0)) := by
    refine (prun_let_op (α := Unit) (f := ReplyOp.fresh) (x := PUnit.unit) rfl _).trans ?_
    congr 1
    funext y
    exact prun_op_of rfl
  have value : @Eq Nat (ρ₀ 0) 0 := atomEnv_var oneAtom_atomic 0 rfl
  have mine : (Except.error (⟨ReplyOp.consume, (1 : Nat)⟩ : Call Unit ReplyOp),
      (FreeMonoid.of ⟨ReplyOp.fresh, (PUnit.unit : FreshIn), (1 : Nat)⟩ : Log Unit ReplyOp)) ∈
      Tagged.outcomes (prun consumeReplyDerivation ρ₀) := by
    rw [reply]
    exact Tagged.mem_bind.mpr (.inr ⟨(1 : Nat), _, 1, mem_fresh.mpr (.inr ⟨_, rfl, rfl⟩),
      mem_consume_error.mpr ⟨rfl, rfl⟩, mul_one _⟩)
  rw [runs, input] at mine
  rcases Tagged.mem_bind.mp mine with ⟨c, hc, hmem⟩ | ⟨y, u, v, _, hv, _⟩
  · rcases mem_fresh.mp hmem with ⟨hc', _⟩ | ⟨_, hc', _⟩
    · cases (Call.mk.inj ((Except.error.inj hc).trans (Except.error.inj hc'))).1
    · cases hc'
  · have calls := (mem_consume_error.mp hv).1
    have args : ((1 : Nat) : Nat) = ρ₀ 0 := eq_of_heq (Call.mk.inj calls).2
    rw [value] at args
    cases args

private def pairEnv : BoundEnv (Val Unit) pairAtoms :=
  BoundEnv.snoc (fun i => i.elim0)
    (show Val Unit (.product (.base ()) (.base ())) from ((0 : Nat), (1 : Nat)))

private theorem run_first :
    prun (consumeComponentDerivation 1) pairEnv =
      (pendingModel (α := Unit) (Φ := ReplyOp)).eval ReplyOp.consume (0 : Nat) := by
  change (pure (pairEnv 0) >>= fun ab => _) = _
  rw [pure_bind]
  exact prun_op_of (α := Unit) (Φ := ReplyOp) (f := ReplyOp.consume) (x := (0 : Nat)) rfl

private theorem run_second :
    prun (consumeComponentDerivation 0) pairEnv =
      (pendingModel (α := Unit) (Φ := ReplyOp)).eval ReplyOp.consume (1 : Nat) := by
  change (pure (pairEnv 0) >>= fun ab => _) = _
  rw [pure_bind]
  exact prun_op_of (α := Unit) (Φ := ReplyOp) (f := ReplyOp.consume) (x := (1 : Nat)) rfl

/-- In a context holding a pair of atoms, consuming the first and the second
component differ. The context is not layered. -/
public theorem consume_components_ne :
    ¬ AbortEquiv false (Ctx.nil : Ctx Empty (Ty Unit)) pairAtoms (consumeComponent 1)
      (consumeComponent 0) (.unit : Ty Unit) := by
  intro h
  have runs := (abortEquiv_iff_prun_general (consumeComponentDerivation 1)
    (consumeComponentDerivation 0)).mp h pairEnv
  rw [run_first, run_second] at runs
  have mine := (mem_consume_error (x := (0 : Nat)) (c := ⟨ReplyOp.consume, (0 : Nat)⟩)
    (w := 1)).mpr ⟨rfl, rfl⟩
  rw [runs] at mine
  have args := eq_of_heq (Call.mk.inj (mem_consume_error.mp mine).1).2
  cases args

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Example.ExampleProofs
