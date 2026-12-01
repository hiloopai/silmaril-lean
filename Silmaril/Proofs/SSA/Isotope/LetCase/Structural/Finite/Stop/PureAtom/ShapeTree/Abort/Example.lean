module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Abort.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Bind

/-! # Proofs for aborts on empty replies and in dead branches -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeAbortExample.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem halt_eff : ¬ IsPure (false : Bool) AbOp.halt := fun h => by cases h
theorem stop_eff : ¬ IsPure (false : Bool) AbOp.stop := fun h => by cases h
theorem keep_eff : ¬ IsPure (false : Bool) AbOp.keep := fun h => by cases h
theorem poll_eff : ¬ IsPure (false : Bool) AbOp.poll := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := AbOp) false := fun f hf => by cases f <;> cases hf

section Typing

variable {n : Nat} {Γ : BoundCtx (Ty Unit) n}

theorem keepTyped (i : Fin n) (h : Γ.get i = .base ()) : HasType AbOp Γ₀ Γ (keepT i) .unit :=
  .let₁ (ControlLeavesProofs.reqTyped AbOp.keep (.var i () h)) .unit

theorem haltTyped : HasType AbOp Γ₀ oneAtom (.op .halt (.bv 0)) .empty :=
  ControlLeavesProofs.reqTyped AbOp.halt (Symbol.var 0 () rfl : Symbol oneAtom (.base ()))
theorem stopTyped : HasType AbOp Γ₀ oneAtom (.op .stop (.bv 0)) .empty :=
  ControlLeavesProofs.reqTyped AbOp.stop (Symbol.var 0 () rfl : Symbol oneAtom (.base ()))
theorem abortTyped : HasType AbOp Γ₀ (oneAtom.snoc .empty) (.abort (.bv 0)) .unit :=
  .abort (.bv : HasType AbOp Γ₀ (oneAtom.snoc .empty) (.bv 0) _)
theorem pollTyped : HasType AbOp Γ₀ oneAtom (.op .poll (.bv 0)) (.coprod (.base ()) .empty) :=
  ControlLeavesProofs.reqTyped AbOp.poll (Symbol.var 0 () rfl : Symbol oneAtom (.base ()))
/-- `x, r`, `x, r, a`, `x, r, e`. -/
abbrev cR : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.coprod (.base ()) .empty)
theorem deadBranch : HasType AbOp Γ₀ (cR.snoc .empty) (.abort (.bv 0)) .unit :=
  .abort (.bv : HasType AbOp Γ₀ (cR.snoc .empty) (.bv 0) _)

theorem haltAbort_typed : HasType AbOp Γ₀ oneAtom haltAbort .unit := .abort haltTyped
theorem stopAbort_typed : HasType AbOp Γ₀ oneAtom stopAbort .unit := .abort stopTyped
theorem haltLet_typed : HasType AbOp Γ₀ oneAtom haltLet .unit := .let₁ haltTyped abortTyped
theorem haltKeep_typed : HasType AbOp Γ₀ oneAtom haltKeep .unit :=
  .let₁ haltTyped (keepTyped (Γ := oneAtom.snoc .empty) 1 rfl)
theorem pollAbort_typed : HasType AbOp Γ₀ oneAtom pollAbort .unit :=
  .let₁ pollTyped (.case .bv (keepTyped (Γ := cR.snoc (.base ())) 0 rfl) deadBranch)
theorem pollKeep_typed : HasType AbOp Γ₀ oneAtom pollKeep .unit :=
  .let₁ pollTyped (.case .bv (keepTyped (Γ := cR.snoc (.base ())) 0 rfl) (keepTyped (Γ := cR.snoc .empty) 2 rfl))

end Typing

section Witness

/-- `abort halt(x)`: the bare request is a computation of type `empty`. -/
theorem haltAbort_src : ShapeSrc (false : Bool) oneAtom .unit haltAbort :=
  .abort (.op AbOp.halt (Symbol.var 0 () rfl : Symbol oneAtom (.base ())) halt_eff)

theorem stopAbort_src : ShapeSrc (false : Bool) oneAtom .unit stopAbort :=
  .abort (.op AbOp.stop (Symbol.var 0 () rfl : Symbol oneAtom (.base ())) stop_eff)

/-- The sequenced spelling: a request whose reply has no shape. -/
theorem haltLet_src : ShapeSrc (false : Bool) oneAtom .unit haltLet :=
  .req AbOp.halt (Symbol.var 0 () rfl : Symbol oneAtom (.base ())) halt_eff abortTyped (fun sh => nomatch sh)

theorem keepSrc {n : Nat} {Γ : BoundCtx (Ty Unit) n} (i : Fin n) (hi : Γ.get i = .base ()) :
    ShapeSrc (false : Bool) Γ .unit (keepT i) :=
  .req AbOp.keep (.var i () hi) keep_eff .unit (fun sh => by
    cases sh
    exact .ret .unit .unit (by unfold ProdCalls; trivial))

/-- `poll(x)` replies `inl a` only: `atom + empty` has one shape, so the
dead branch `inr e ⇒ abort e` needs no witness. -/
theorem pollAbort_src : ShapeSrc (false : Bool) oneAtom .unit pollAbort := by
  refine .req AbOp.poll (Symbol.var 0 () rfl : Symbol oneAtom (.base ())) poll_eff
    (.case .bv (keepTyped (Γ := cR.snoc (.base ())) 0 rfl) deadBranch) (fun sh => ?_)
  cases sh with
  | inl s =>
    cases s
    change ShapeSrc false (oneAtom.snoc (.base ())) .unit
      (.case (.inl (.bv 0)) (keepT 0) (.abort (.bv 0)))
    refine .caseInl (A := .base ()) (B := .empty) (.bv : HasType AbOp Γ₀ (oneAtom.snoc (.base ())) (.bv 0) _)
      (keepTyped (Γ := (oneAtom.snoc (.base ())).snoc (.base ())) 0 rfl)
      (.abort (.bv : HasType AbOp Γ₀ ((oneAtom.snoc (.base ())).snoc .empty) (.bv 0) _)) ?_
    exact .beta (A := .base ()) .bv (.bv : HasType AbOp Γ₀ (oneAtom.snoc (.base ())) (.bv 0) _)
      (keepTyped (Γ := (oneAtom.snoc (.base ())).snoc (.base ())) 0 rfl) (keepSrc 0 rfl)
  | inr s => exact nomatch s

/-- A dead input context: any typed term is in the fragment. -/
theorem deadAbort_src : ShapeSrc (false : Bool) deadCtx .unit deadAbort :=
  .dead 0 rfl (.abort (.bv : HasType AbOp Γ₀ deadCtx (.bv 0) _))
theorem deadKeep_src : ShapeSrc (false : Bool) deadCtx .unit deadKeep :=
  .dead 0 rfl (keepTyped 1 rfl)

end Witness

section Native

/-- **Abort is its sequenced spelling** (the repaired empty-sequencing rule). -/
theorem haltAbort_let : AbortEquiv false Γ₀ oneAtom haltAbort haltLet .unit :=
  ShapeTreeProofs.abort_seq haltTyped

/-- After an empty reply, any continuation: `abort halt(x)` is natively
`let r = halt(x) in keep(x)`. The request stays. -/
theorem haltAbort_keep : AbortEquiv false Γ₀ oneAtom haltAbort haltKeep .unit :=
  haltAbort_let.trans (Refinement.let₁ (Refinement.refl haltTyped)
    (MixedProofs.shape_ext_at .empty abortTyped (keepTyped (Γ := oneAtom.snoc .empty) 1 rfl)
      (fun s => nomatch s)))

/-- **An impossible branch.** Whatever the `inr` branch of the reply does,
its payload has type `empty`. -/
theorem poll_equal : AbortEquiv false Γ₀ oneAtom pollAbort pollKeep .unit :=
  Refinement.let₁ (Refinement.refl pollTyped) (Refinement.case (Refinement.refl .bv)
    (Refinement.refl (keepTyped (Γ := cR.snoc (.base ())) 0 rfl))
    (DeadReplyProofs.dead_collapse (ShapeTreeProofs.dead_ctx (α := Unit) (Φ := AbOp) 0 rfl)
      (Classical.choice (Derivation.ofHasType deadBranch))
      (Classical.choice (Derivation.ofHasType (keepTyped (Γ := cR.snoc .empty) 2 rfl)))))

/-- **A dead input context.** -/
theorem dead_equal : AbortEquiv false Γ₀ deadCtx deadAbort deadKeep .unit :=
  DeadReplyProofs.dead_collapse (ShapeTreeProofs.dead_ctx (α := Unit) (Φ := AbOp) 0 rfl)
    (Classical.choice (Derivation.ofHasType (.abort (.bv : HasType AbOp Γ₀ deadCtx (.bv 0) _))))
    (Classical.choice (Derivation.ofHasType (keepTyped (Γ := deadCtx) 1 rfl)))

end Native

section Runs

noncomputable def env : BoundEnv (CVal Unit AbOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit AbOp (.base ()))

theorem env_separated : Separated env := by
  intro i j _ _ _ _ _
  exact Subsingleton.elim i j

theorem htot : ChoiceTotal false (SumPayloadProofs.leftChoice (α := Unit) (Φ := AbOp)) :=
  ClosureProofs.left_total pureSum

def abortD : Derivation AbOp Γ₀ (oneAtom.snoc .empty) (.abort (.bv 0)) .unit :=
  .abort (varDerivation (Φ := AbOp) (Δ := oneAtom.snoc .empty) 0 rfl)

/-- The run of an abort on a request's empty reply sends the request. -/
theorem run_abort {g : AbOp} (hg : ¬ IsPure (false : Bool) g) (hrt : instrTrg (τ := Ty Unit) g = .empty)
    (d : Derivation AbOp Γ₀ oneAtom (.abort (.op g (.bv 0))) .unit) :
    mrun (choiceModel false SumPayloadProofs.leftChoice) d env =
      (pending g ((Free.ofSymbol (Φ := AbOp) (pe := false) (Symbol.var 0 () rfl : Symbol oneAtom (.base ()))).eval env)
        >>= fun y => mrun (choiceModel false SumPayloadProofs.leftChoice)
          (hrt ▸ abortD : Derivation AbOp Γ₀ (oneAtom.snoc (instrTrg (τ := Ty Unit) g)) (.abort (.bv 0)) .unit)
          (env.snoc y)) := by
  have hm : HasType AbOp Γ₀ oneAtom (.op g (.bv 0)) .empty :=
    hrt ▸ ControlLeavesProofs.reqTyped g (Symbol.var 0 () rfl : Symbol oneAtom (.base ()))
  refine (ReplyQueryProofs.choiceRuns_of_abortEquiv d
    (.let₁ (.op (f := g) (Symbol.var 0 () rfl : Symbol oneAtom (.base ())).derivation)
      (hrt ▸ abortD : Derivation AbOp Γ₀ (oneAtom.snoc (instrTrg (τ := Ty Unit) g)) (.abort (.bv 0)) .unit))
    (ShapeTreeProofs.abort_seq hm) _ htot env env_separated).trans ?_
  exact ReplyQueryProofs.mrun_request hg _ _ env

/-- **The effects before an abort are observed.** `abort halt(x)` differs
from `()`: abort is not erased, and the request is sent. -/
theorem haltAbort_observed (d₁ : Derivation AbOp Γ₀ oneAtom haltAbort .unit)
    (d₂ : Derivation AbOp Γ₀ oneAtom .unit .unit) : ¬ ValidAt false d₁ d₂ := by
  intro h
  have run := SumPayloadProofs.mrun_of_validAt (M := choiceModel false SumPayloadProofs.leftChoice)
    (SumPayloadProofs.choice_pure htot) h env
  have r₁ := run_abort halt_eff rfl d₁
  obtain ⟨v, hv⟩ := SpineAlignProofs.leaf_pure (pe := (false : Bool)) (ch := SumPayloadProofs.leftChoice) d₂
    (Pure.unit (pureEff := (false : Bool))) trivial env
  exact SpineAlignProofs.pure_ne_pending (hv.symm.trans (run.symm.trans r₁))

/-- **Two empty-reply prefixes separate.** `abort halt(x)` and
`abort stop(x)` send different requests. -/
theorem halt_stop_separate (d₁ : Derivation AbOp Γ₀ oneAtom haltAbort .unit)
    (d₂ : Derivation AbOp Γ₀ oneAtom stopAbort .unit) : ¬ ValidAt false d₁ d₂ := by
  intro h
  have run := SumPayloadProofs.mrun_of_validAt (M := choiceModel false SumPayloadProofs.leftChoice)
    (SumPayloadProofs.choice_pure htot) h env
  obtain ⟨hg, -⟩ := ClosureProofs.heads ((run_abort halt_eff rfl d₁).symm.trans
    (run.trans (run_abort stop_eff rfl d₂)))
  cases hg

end Runs

/-- **Completeness for an abort on an empty reply.** -/
theorem complete {u : Tm Empty AbOp 1} (hu : ShapeSrc (false : Bool) oneAtom .unit u)
    (d₁ : Derivation AbOp Γ₀ oneAtom haltAbort .unit) (d₂ : Derivation AbOp Γ₀ oneAtom u .unit) :
    AbortEquiv false Γ₀ oneAtom haltAbort u .unit ↔ ValidAt false d₁ d₂ :=
  ShapeTreeProofs.src_iff pureSum d₁ d₂ haltAbort_src hu

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeAbortExample.ExampleProofs
