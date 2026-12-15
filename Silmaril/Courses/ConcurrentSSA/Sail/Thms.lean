module

public import Silmaril.Calculi.EffectSignature.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Thms

/-!
# Running Neel Krishnaswami's λ_iter terms with Sail memory

This lesson joins two independent translations at the native LambdaSSA
evaluator. First represent each typed memory block by a λ_iter term. Then
run its primitives on the thread's part of a global word, and check that
word against the memory machine. The choice of source code precedes the
choice of word, replies and memory model.

The syntax is Neel Krishnaswami's *ssa-v2*
(`80df7eaef18731316a51ccf036a32b6eb662b033`). The interpretation through
native LetIter, schedule correspondence and example are new Silmaril work.
-/

@[expose] public section

namespace Silmaril.Courses.ConcurrentSSA.Sail

open Calculi Machine.MemInterface.V2
open Machine.MemInterface.V2.Sail Machine.MemInterface.V2.X86
open Silmaril.X86.MemoryModel.Tso BlockBridge
open Silmaril.Sail.BitVec (Width w64)

abbrev types := MemOp.signature x86Config x86_addrSize_pos

/-- The same typed source term replays the block in any environment. -/
theorem block {Γ : List (Ty Width)} {A : Ty Width} {b : MemBlock x86Config}
    (h : b.WellTyped x86Config x86_addrSize_pos Γ A) :
    ∃ a : EffectSignature.Code types Γ A, ∀ {T : Type} (t : T) env es v,
      EffectSignature.Eval types (instr t) env a es v [] ↔ replay ⟨b, env⟩ t es v := by
  let _ := types
  obtain ⟨a, ha⟩ := EffectSignature.term (MemBlock.toLambdaSSA_hasType h)
  exact ⟨a, fun t env es v => ha (instr t) env es v []⟩

variable {T : Type} [DecidableEq T] {Γ : T → List (Ty Width)} {A : T → Ty Width}

/-- Per-thread λ_iter evaluations. The state is the suffix of the thread's
instruction word still to be consumed. -/
def consumes (code : ∀ t, EffectSignature.Code types (Γ t) (A t))
    (q : T → Cursor) (es : List (XEvent T)) (v : T → Val) : Prop :=
  ∀ t, EffectSignature.Eval types (instr t) (q t).env (code t)
    (es.filter fun e => decide (e.thread = t)) (v t) []

/-- One family of typed terms explains all completing Sail control schedules.
Plug in `BlockBridge.sc_iff` or `BlockBridge.tso_iff` for memory feasibility. -/
theorem threads (q : T → Cursor)
    (typed : ∀ t, (q t).block.WellTyped x86Config x86_addrSize_pos (Γ t) (A t)) :
    ∃ code : ∀ t, EffectSignature.Code types (Γ t) (A t),
      ∀ es v, consumes code q es v ↔ evaluates q es v := by
  choose code h using fun t => block (typed t)
  exact ⟨code, fun es v => forall_congr' fun t => h t t _ _ _⟩

/-- Neel Krishnaswami's intrinsically typed syntax makes both the byte
width and the position of the other address explicit. -/
def sbCode : EffectSignature.Code types [.base w64, .base w64, .base w8] (.base w8) :=
  let st : (EffectSignature.signature types).EOp := MemOp.store writeAcc ()
  let ld : (EffectSignature.signature types).EOp := MemOp.load readAcc ()
  .let_ (.eop st (.pair (.var .z) (.var (.s (.s .z)))))
    (.let_ (.eop ld (.var (.s (.s .z)))) (.var .z))

/-- Check the concrete code, independently of the existential representation
theorem. The two evaluators use finite and natural indices respectively. -/
theorem sb_replay (t : Bool) (es : List (XEvent Bool)) (v : Val) :
    EffectSignature.Eval types (instr t) (SB.start t).env sbCode es v [] ↔
      replay (SB.start t) t es v := by
  constructor <;> intro h <;>
    cases h with
    | let₁ s l =>
      cases s with
      | op arg st =>
        cases arg with
        | pair x y =>
          cases x; cases y
          cases l with
          | let₁ ld ret =>
            cases ld with
            | op a rd =>
              cases a; cases ret
              first
              | exact .let₁ (.op (.pair .var .var) st) (.let₁ (.op .var rd) .var)
              | exact .let₁ (.op (.pair .bv .bv) st) (.let₁ (.op .bv rd) .bv)

/-- Run the same source term in both threads. Under TSO both return zero
and both writes drain. SC excludes those values for every interleaving. -/
theorem store_buffering :
    (consumes (fun _ => sbCode) SB.start SB.word SB.zeros ∧
      Execution XWeakStep Litmus.xinitial SB.word (xembed SB.finalHeap)) ∧
    ¬ ∃ es u, consumes (fun _ => sbCode) SB.start es SB.zeros ∧
      Execution SCStep Litmus.zeroMem es u := by
  have same (es) : consumes (fun _ => sbCode) SB.start es SB.zeros ↔
      evaluates SB.start es SB.zeros := forall_congr' fun t => sb_replay t _ _
  obtain ⟨ev, run⟩ := (tso_iff ..).mp SB.tso_allowed
  refine ⟨⟨(same _).mpr ev, run⟩, ?_⟩
  rintro ⟨es, u, ev, run⟩
  exact SB.sc_forbidden ⟨es, u, (sc_iff ..).mpr ⟨(same es).mp ev, run⟩⟩

end Silmaril.Courses.ConcurrentSSA.Sail
