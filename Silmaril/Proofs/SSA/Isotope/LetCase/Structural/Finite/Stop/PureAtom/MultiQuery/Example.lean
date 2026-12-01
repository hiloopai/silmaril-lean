module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery

/-! # Proofs for the two-lookup example -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation HasType Pure Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Stop.Pure (ValidAt)
open SumPayloadProofs (mrun_case_inl mrun_var)

theorem pureSum : PureSum (α := Unit) (Φ := PayOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | send => cases hf

theorem find_pure : IsPure (false : Bool) PayOp.find := rfl

theorem send_effectful : ¬ IsPure (false : Bool) PayOp.send := fun h => by cases h

theorem find_not_prod : ¬ ProdTy (instrTrg (τ := Ty Unit) PayOp.find) := id

theorem distinct_pure (i : Fin 2) : IsPure (false : Bool) (distinct i).op := by
  cases i using Fin.cases <;> exact find_pure

theorem distinct_not_prod (i : Fin 2) : ¬ ProdTy (instrTrg (τ := Ty Unit) (distinct i).op) := by
  cases i using Fin.cases <;> exact find_not_prod

theorem findX_ne_findY : findX ≠ findY := by
  intro h
  have terms := congrArg (fun q : Query PayOp twoAtoms => (q.arg.term : Tm Empty PayOp 2)) h
  exact absurd (Tm.bv.inj terms) (by decide)

theorem distinct_injective : Function.Injective distinct := by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact absurd h findX_ne_findY
  · exact absurd h.symm findX_ne_findY
  · exact congrArg Fin.succ (Subsingleton.elim _ _)

theorem send_prodCalls {n : Nat} (j : Fin n) :
    ProdCalls (α := Unit) false (.op PayOp.send (.bv j) : Tm Empty PayOp n) :=
  ⟨fun h => absurd h send_effectful, trivial⟩

theorem sendAnswer_prodCalls (j : Fin 4) : ProdCalls (α := Unit) false (sendAnswer j) :=
  ⟨trivial, send_prodCalls 0, trivial⟩

private theorem send_run (ch : Choice Unit PayOp) {n : Nat} {Δ : BoundCtx (Ty Unit) n}
    (σ : BoundEnv (CVal Unit PayOp) Δ) (j : Fin n) (hj : Δ.get j = .base ()) :
    mrun (choiceModel false ch) (sendDerivation j hj) σ =
      pending (α := Unit) PayOp.send (cast (congrArg (CVal Unit PayOp) hj) (σ j)) := by
  change (mrun _ (varDerivation j hj) σ >>= (choiceModel false ch).eval PayOp.send) = _
  rw [mrun_var j hj σ]
  erw [pure_bind]
  exact SumPayloadProofs.eval_choice_effectful send_effectful _

private theorem case_var {M : Isotope.Semantics.InstructionModel (CVal Unit PayOp) PayOp
      (CObs Unit PayOp)} {n : Nat} {Δ : BoundCtx (Ty Unit) n} {l r : Tm Empty PayOp (n + 1)}
    {C : Ty Unit} (j : Fin n) (hj : Δ.get j = ansTy)
    (dl : Derivation PayOp Γ₀ (Δ.snoc (.base ())) l C) (dr : Derivation PayOp Γ₀ (Δ.snoc .unit) r C)
    (σ : BoundEnv (CVal Unit PayOp) Δ) {a : Code PayOp}
    (ha : cast (congrArg (CVal Unit PayOp) hj) (σ j) = Sum.inl a) :
    mrun M (.case (varDerivation j hj) dl dr) σ = mrun M dl (σ.snoc a) :=
  mrun_case_inl dl dr ((mrun_var j hj σ).trans (congrArg pure ha))

private theorem pending_inj {x y : CVal Unit PayOp (instrSrc (τ := Ty Unit) PayOp.send)}
    (h : pending (α := Unit) PayOp.send x = pending PayOp.send y) : x = y := by
  have mine := (MixedProofs.mem_pending (f := PayOp.send) (x := x) (r := .error ⟨PayOp.send, x⟩)
    (w := 1)).mpr (.inl ⟨rfl, rfl⟩)
  rw [h] at mine
  rcases MixedProofs.mem_pending.mp mine with ⟨hc, _⟩ | ⟨_, hc, _⟩
  · exact eq_of_heq (CCall.mk.inj (Except.error.inj hc)).2
  · cases hc

private theorem first_request {x y : CVal Unit PayOp (instrSrc (τ := Ty Unit) PayOp.send)}
    {X : Type}
    {k : CVal Unit PayOp (instrTrg (τ := Ty Unit) PayOp.send) → CObs Unit PayOp X}
    {k' : CVal Unit PayOp (instrTrg (τ := Ty Unit) PayOp.send) → CObs Unit PayOp X}
    (h : (pending (α := Unit) PayOp.send x >>= k) = (pending PayOp.send y >>= k')) : x = y := by
  have mine := (MixedProofs.request_log_one (f := PayOp.send) (x := x) (k := k)
    (r := .error ⟨PayOp.send, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

/-- Inputs `x = input 0` and `y = input 1`: distinct atoms. -/
noncomputable def input01 : BoundEnv (CVal Unit PayOp) twoAtoms :=
  BoundEnv.snoc (BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit PayOp (.base ())))
    (Code.input 1 : CVal Unit PayOp (.base ()))

theorem distinct_keys : ∀ i j, (distinct i).op = (distinct j).op →
    encode ((Free.ofSymbol (Φ := PayOp) (pe := false) (distinct i).arg).eval input01) =
      encode ((Free.ofSymbol (Φ := PayOp) (pe := false) (distinct j).arg).eval input01) →
        i = j := by
  intro i j _ hc
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · cases hc
  · cases hc
  · exact congrArg Fin.succ (Subsingleton.elim _ _)

/-- Two found payloads: `input 2` for `find x` and `input 3` for `find y`. -/
def payloads (i : Fin 2) : CVal Unit PayOp (instrTrg (τ := Ty Unit) (distinct i).op) :=
  Fin.cases (motive := fun i => CVal Unit PayOp (instrTrg (τ := Ty Unit) (distinct i).op))
    (Sum.inl (Code.input 2 : Code PayOp)) (fun _ => Sum.inl (Code.input 3 : Code PayOp)) i

/-- Sending the first payload then the second is separated from the reverse
order. -/
theorem order_ne :
    ¬ ValidAt false (bindDerivation distinct sendABDerivation)
      (bindDerivation distinct sendBADerivation) := by
  intro h
  obtain ⟨ch, run⟩ := MultiQueryProofs.pinned_runs pureSum distinct distinct_pure
    distinct_not_prod h input01 distinct_keys payloads
  let env := answerEnv input01 distinct payloads
  have ab : mrun (choiceModel false ch) sendABDerivation env =
      (pending (α := Unit) PayOp.send (Code.input 2 : Code PayOp) >>= fun _ =>
        pending (α := Unit) PayOp.send (Code.input 3 : Code PayOp)) := by
    refine (case_var (M := choiceModel false ch) 1 rfl _ _ env (a := Code.input 2) rfl).trans ?_
    refine (case_var 1 rfl _ _ _ (a := Code.input 3) rfl).trans ?_
    change (mrun _ (sendDerivation 1 rfl) _ >>= fun u => mrun _ (sendDerivation 1 rfl) _) = _
    exact congrArg₂ (fun m k => m >>= k) (send_run ch _ 1 rfl) (funext fun _ => send_run ch _ 1 rfl)
  have ba : mrun (choiceModel false ch) sendBADerivation env =
      (pending (α := Unit) PayOp.send (Code.input 3 : Code PayOp) >>= fun _ =>
        pending (α := Unit) PayOp.send (Code.input 2 : Code PayOp)) := by
    refine (case_var (M := choiceModel false ch) 1 rfl _ _ env (a := Code.input 2) rfl).trans ?_
    refine (case_var 1 rfl _ _ _ (a := Code.input 3) rfl).trans ?_
    change (mrun _ (sendDerivation 0 rfl) _ >>= fun u => mrun _ (sendDerivation 2 rfl) _) = _
    exact congrArg₂ (fun m k => m >>= k) (send_run ch _ 0 rfl) (funext fun _ => send_run ch _ 2 rfl)
  have codes := first_request (ab.symm.trans (run.trans ba))
  cases codes

/-- Sending the payload of `find x` is separated from sending that of
`find y`: the two distinct queries are not identified. -/
theorem distinct_ne :
    ¬ ValidAt false (bindDerivation distinct (sendAnswerDerivation 1 rfl))
      (bindDerivation distinct (sendAnswerDerivation 0 rfl)) := by
  intro h
  obtain ⟨ch, run⟩ := MultiQueryProofs.pinned_runs pureSum distinct distinct_pure
    distinct_not_prod h input01 distinct_keys payloads
  let env := answerEnv input01 distinct payloads
  have first : mrun (choiceModel false ch) (sendAnswerDerivation 1 rfl) env =
      pending (α := Unit) PayOp.send (Code.input 2 : Code PayOp) := by
    refine (case_var (M := choiceModel false ch) 1 rfl _ _ env (a := Code.input 2) rfl).trans ?_
    exact send_run ch _ 0 rfl
  have second : mrun (choiceModel false ch) (sendAnswerDerivation 0 rfl) env =
      pending (α := Unit) PayOp.send (Code.input 3 : Code PayOp) := by
    refine (case_var (M := choiceModel false ch) 0 rfl _ _ env (a := Code.input 3) rfl).trans ?_
    exact send_run ch _ 0 rfl
  have codes := pending_inj (first.symm.trans (run.trans second))
  cases codes

theorem findX_pure : Pure (false : Bool) (.op PayOp.find (.bv 1) : Tm Empty PayOp 2) :=
  .op find_pure .bv

theorem findX_typed : HasType PayOp Γ₀ twoAtoms (.op PayOp.find (.bv 1)) ansTy :=
  (Derivation.op (f := PayOp.find) (varDerivation (Φ := PayOp) (Δ := twoAtoms) 1 rfl) :
    Derivation PayOp Γ₀ twoAtoms _ ansTy).toHasType

/-- With a shared key, using the first answer or the second is natively
equal: both bindings of `find x` have one answer. -/
theorem shared_equiv :
    AbortEquiv false Γ₀ twoAtoms (bindQueries shared (sendAnswer 1))
      (bindQueries shared (sendAnswer 0)) .unit := by
  have first := MultiQueryProofs.let_dup findX_pure findX_typed
    (sendAnswerDerivation 1 rfl).toHasType
  have second := MultiQueryProofs.let_dup findX_pure findX_typed
    (sendAnswerDerivation 0 rfl).toHasType
  have same : (sendAnswer 1).rename (mergeTwo 2) = (sendAnswer 0).rename (mergeTwo 2) := rfl
  rw [same] at first
  exact .equiv (first.trans second.symm)

theorem findY_pure : Pure (false : Bool) (.op PayOp.find (.bv 0) : Tm Empty PayOp 2) :=
  .op find_pure .bv

theorem findY_typed : HasType PayOp Γ₀ twoAtoms (.op PayOp.find (.bv 0)) ansTy :=
  (Derivation.op (f := PayOp.find) (varDerivation (Φ := PayOp) (Δ := twoAtoms) 0 rfl) :
    Derivation PayOp Γ₀ twoAtoms _ ansTy).toHasType

/-- Native interchange of the two independent lookups. -/
theorem swap_equiv :
    AbortEquiv false Γ₀ twoAtoms (bindQueries distinct sendAB)
      (bindQueries swapped (sendAB.rename (swapTwo 2))) .unit :=
  .equiv (MultiQueryProofs.let_swap findX_pure findY_pure findX_typed findY_typed
    sendABDerivation.toHasType)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery.Example.ExampleProofs
