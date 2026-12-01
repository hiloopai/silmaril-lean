module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine

/-! # Proofs for two requests with differently scheduled lookups -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice leftChoice)

theorem pureSum : PureSum (α := Unit) (Φ := RelayOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | _ => cases hf

theorem spine_effectful : spine.Effectful (false : Bool) := by
  show ¬ IsPure (false : Bool) RelayOp.ask ∧ ¬ IsPure (false : Bool) RelayOp.relay ∧ True
  exact ⟨(fun h => by cases h), (fun h => by cases h), trivial⟩

theorem find_good : IsPure (false : Bool) RelayOp.find ∧
    ¬ ProdTy (instrTrg (τ := Ty Unit) RelayOp.find) := ⟨rfl, id⟩

/-- Every block query is a `find`. -/
def OpsFind : {n : Nat} → {Δ : BoundCtx (Ty Unit) n} → {sp : Spine RelayOp Δ} →
    Sched RelayOp sp → Prop
  | _, _, _, .final q => ∀ i, (q i).op = RelayOp.find
  | _, _, _, .step q next => (∀ i, (q i).op = RelayOp.find) ∧ OpsFind next

theorem allQueries_find : {n : Nat} → {Δ : BoundCtx (Ty Unit) n} → {sp : Spine RelayOp Δ} →
    (sch : Sched RelayOp sp) → OpsFind sch → ∀ x ∈ sch.allQueries, x.op = RelayOp.find
  | _, _, _, .final q, h, x, hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact h i
  | _, _, _, .step q next, h, x, hx => by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact h.1 i
    · exact allQueries_find next h.2 x hx

theorem all_find : ∀ x ∈ early.allQueries ++ between.allQueries, x.op = RelayOp.find := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact allQueries_find early ⟨fun _ => rfl, fun i => i.elim0, fun _ => rfl⟩ x hx
  · exact allQueries_find between ⟨fun i => i.elim0, fun _ => rfl, fun _ => rfl⟩ x hx

theorem all_good : ∀ x ∈ early.allQueries ++ between.allQueries,
    IsPure (false : Bool) x.op ∧ ¬ ProdTy (instrTrg (τ := Ty Unit) x.op) := fun x hx => by
  rw [all_find x hx]
  exact find_good

abbrev finalCtx₃ : BoundCtx (Ty Unit) 3 := (oneAtom.snoc (.base ())).snoc (.base ())

/-- `find(x)` and `find(r₁)` over the final reply context. -/
def common : Fin 2 → Query RelayOp spine.finalCtx :=
  Query.pair (⟨.find, .var (2 : Fin 3) () rfl⟩ : Query RelayOp finalCtx₃) findR₁

def selEarly : early.Sel common :=
  (⟨fun _ => 0, fun _ => rfl⟩, (⟨Fin.elim0, fun i => i.elim0⟩, ⟨fun _ => 1, fun _ => rfl⟩))

def selBetween : between.Sel common :=
  (⟨Fin.elim0, fun i => i.elim0⟩, (⟨fun _ => 0, fun _ => rfl⟩, ⟨fun _ => 1, fun _ => rfl⟩))

theorem common_pure (j : Fin 2) : IsPure (false : Bool) (common j).op := by
  cases j using Fin.cases <;> exact find_good.1

/-- Sending the payload of `find(x)` is natively the same whether `find(x)`
runs before `ask` or between the requests. -/
theorem x_equiv :
    AbortEquiv false Γ₀ oneAtom (early.term oneAtom (.id _) (sendAt (3 : Fin 5)))
      (between.term oneAtom (.id _) (sendAt (2 : Fin 5))) .unit :=
  .equiv ((SpineProofs.spine_normal early
      (fun x hx => (all_good x (List.mem_append_left _ hx)).1) common selEarly common_pure
      (sendAtDerivation (Δ := earlyCtx) 3 rfl)).trans
    (SpineProofs.spine_normal between
      (fun x hx => (all_good x (List.mem_append_right _ hx)).1) common selBetween common_pure
      (sendAtDerivation (Δ := betweenCtx) 2 rfl)).symm)

/-- Inputs `x = input 0`, `r₀ = input 1`, `r₁ = input 2`. -/
noncomputable def env : BoundEnv (CVal Unit RelayOp) spine.finalCtx :=
  BoundEnv.snoc (BoundEnv.snoc (BoundEnv.snoc (fun i => i.elim0)
    (Code.input 0 : CVal Unit RelayOp (.base ()))) (Code.input 1 : CVal Unit RelayOp (.base ())))
    (Code.input 2 : CVal Unit RelayOp (.base ()))

theorem env_separated : Separated env := by
  intro i j a b hi hj heq
  fin_cases i <;> fin_cases j <;> first | rfl | cases heq

/-- `find` finds `input 5` on key `input 2` (the relayed reply) and `input 6`
on key `input 0` (the input). -/
noncomputable def ch : Choice Unit RelayOp :=
  pinChoice (pinChoice leftChoice RelayOp.find (Code.input 2) (Sum.inl (Code.input 5 : Code RelayOp)))
    RelayOp.find (Code.input 0) (Sum.inl (Code.input 6 : Code RelayOp))

theorem ch_total : ChoiceTotal false ch :=
  fun g hg _ => SumPayloadProofs.pinChoice_total
    (SumPayloadProofs.pinChoice_total (SumPayloadProofs.leftChoice_total pureSum) _ _ _) _ _ _ g hg

def payloads (i : Fin 2) : CVal Unit RelayOp (instrTrg (τ := Ty Unit) (common i).op) :=
  Fin.cases (motive := fun i => CVal Unit RelayOp (instrTrg (τ := Ty Unit) (common i).op))
    (Sum.inl (Code.input 6 : Code RelayOp)) (fun _ => Sum.inl (Code.input 5 : Code RelayOp)) i

theorem common_answers (i : Fin 2) : (choiceModel false ch).eval (common i).op
    ((Free.ofSymbol (Φ := RelayOp) (pe := false) (common i).arg).eval env) = pure (payloads i) := by
  cases i using Fin.cases with
  | zero =>
    exact SumPayloadProofs.eval_choice_sum find_good.1 find_good.2 _
      (SumPayloadProofs.pinChoice_self _ _ _ _)
  | succ i =>
    exact SumPayloadProofs.eval_choice_sum find_good.1 find_good.2 _
      ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.2)).trans
        (SumPayloadProofs.pinChoice_self _ _ _ _))

private theorem pending_inj {x y : CVal Unit RelayOp (instrSrc (τ := Ty Unit) RelayOp.send)}
    (h : pending (α := Unit) RelayOp.send x = pending RelayOp.send y) : x = y := by
  have mine := (MixedProofs.mem_pending (f := RelayOp.send) (x := x) (r := .error ⟨RelayOp.send, x⟩)
    (w := 1)).mpr (.inl ⟨rfl, rfl⟩)
  rw [h] at mine
  rcases MixedProofs.mem_pending.mp mine with ⟨hc, _⟩ | ⟨_, hc, _⟩
  · exact eq_of_heq (CCall.mk.inj (Except.error.inj hc)).2
  · cases hc

private theorem send_run {n : Nat} {Δ : BoundCtx (Ty Unit) n}
    (σ : BoundEnv (CVal Unit RelayOp) Δ) (j : Fin n) (hj : Δ.get j = .base ()) :
    mrun (choiceModel false ch) (sendDerivation j hj) σ =
      pending (α := Unit) RelayOp.send (cast (congrArg (CVal Unit RelayOp) hj) (σ j)) := by
  change (mrun _ (varDerivation j hj) σ >>= (choiceModel false ch).eval RelayOp.send) = _
  rw [SumPayloadProofs.mrun_var j hj σ]
  erw [pure_bind]
  exact SumPayloadProofs.eval_choice_effectful (fun h => by cases h) _

private theorem sendAt_run {n : Nat} {Δ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Δ.get j = ansTy)
    (σ : BoundEnv (CVal Unit RelayOp) Δ) {a : Code RelayOp}
    (ha : cast (congrArg (CVal Unit RelayOp) hj) (σ j) = Sum.inl a) :
    mrun (choiceModel false ch) (sendAtDerivation j hj) σ = pending (α := Unit) RelayOp.send a :=
   (SumPayloadProofs.mrun_case_inl _ _
    ((SumPayloadProofs.mrun_var j hj σ).trans (congrArg pure ha))).trans
    (send_run (Δ := Δ.snoc (.base ())) _ 0 rfl)

/-- Sending the payload of `find(r₁)`, keyed on the relayed reply, is
separated from sending the payload of `find(x)` scheduled between the
requests. -/
theorem r_ne_x :
    ¬ ValidAt false (early.derivation oneAtom (.id _) (sendAtDerivation (Δ := earlyCtx) 0 rfl))
      (between.derivation oneAtom (.id _) (sendAtDerivation (Δ := betweenCtx) 2 rfl)) := by
  intro h
  let dR := sendAtDerivation (Δ := answerCtx spine.finalCtx common) 0 rfl
  let dX := sendAtDerivation (Δ := answerCtx spine.finalCtx common) 1 rfl
  have EA : AbortEquiv false Γ₀ oneAtom (early.term oneAtom (.id _) (sendAt (0 : Fin 5)))
      (spine.requests (bindQueries common (sendAt (0 : Fin 5)))) .unit :=
    .equiv (SpineProofs.spine_normal early
      (fun x hx => (all_good x (List.mem_append_left _ hx)).1) common selEarly common_pure
      (sendAtDerivation (Δ := earlyCtx) 0 rfl))
  have EB : AbortEquiv false Γ₀ oneAtom (between.term oneAtom (.id _) (sendAt (2 : Fin 5)))
      (spine.requests (bindQueries common (sendAt (1 : Fin 5)))) .unit :=
    .equiv (SpineProofs.spine_normal between
      (fun x hx => (all_good x (List.mem_append_right _ hx)).1) common selBetween common_pure
      (sendAtDerivation (Δ := betweenCtx) 2 rfl))
  have valid : ValidAt false (spine.requestsDerivation (bindDerivation common dR))
      (spine.requestsDerivation (bindDerivation common dX)) :=
    Bool.BoolProofs.validAt_trans (pe := false)
      (Bool.BoolProofs.validAt_trans (pe := false) (validAt_of_abortEquiv _ _ EA.symm) h)
      (validAt_of_abortEquiv _ _ EB)
  have runs := SpineProofs.spine_cancel spine spine_effectful
    (ReplyQueryProofs.choiceRuns_of_validAt valid)
  have run := runs ch ch_total env env_separated
  have left := (MultiQueryProofs.mrun_bind env common payloads common_answers dR).trans
    (sendAt_run (Δ := answerCtx spine.finalCtx common) 0 rfl _ (a := Code.input 5) rfl)
  have right := (MultiQueryProofs.mrun_bind env common payloads common_answers dX).trans
    (sendAt_run (Δ := answerCtx spine.finalCtx common) 1 rfl _ (a := Code.input 6) rfl)
  have codes := pending_inj (left.symm.trans (run.trans right))
  cases codes

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine.Example.ExampleProofs
