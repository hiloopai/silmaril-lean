module

public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Rows.Example
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Rows.Observe
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.ExampleValid
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Rows.Thms

/-! # Proofs: the block-read tables' runs, at every valuation -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.RowsExample

open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.RunExample (PollOp)
open LambdaSSA.Acyclic.FlatLetCase.QuotientExample (oneReq eval_poll)
open LambdaSSA.Acyclic.FlatLetCase.OneRequestExample (denote_castLTm mrun_dispLD_inl mrun_dispLD_inr)
open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CEvent Choice choiceModel mrun)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)
local notation "PE" => (Ty.coprod UU Ty.empty : Ty Unit)
local notation "SA" => (Ty.coprod Un Ty.empty : Ty Unit)
local notation "SB" => (Ty.coprod Un (Ty.coprod Un Ty.empty) : Ty Unit)

/-- On `inl`, continue at `t`; on `inr`, exit with the captured value `v`. -/
def readK {T : Ty Unit} (t : CVal Unit PollOp T) (v : CVal Unit PollOp UU) (_ : CVal Unit PollOp Un)
    (e : CEvent Unit PollOp) : CVal Unit PollOp (.coprod PE T) :=
  match (e.reply : PUnit ⊕ PUnit) with
  | .inl _ => .inr t
  | .inr _ => .inl (.inl v)

theorem specA (ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) readCtx) :
    readA.bsubst (valσ readCtx ρ) = readA' (ρ 0) := by
  have h : ∀ x : CVal Unit PollOp UU, readA.bsubst (fun _ => valTm UU x) = readA' x := by
    rintro (u | u) <;> (simp only [LambdaSSA.FiniteCFG.bsubst, readA, readA']; congr 1)
  exact h (ρ 0)

theorem specB (ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) readCtx) :
    readB.bsubst (valσ readCtx ρ) = readB' (ρ 0) := by
  have h : ∀ x : CVal Unit PollOp UU, readB.bsubst (fun _ => valTm UU x) = readB' x := by
    rintro (u | u) <;> (simp only [LambdaSSA.FiniteCFG.bsubst, readB, readB']; congr 1)
  exact h (ρ 0)

theorem denote_castLD_eq (M : Isotope.Semantics.InstructionModel (CVal Unit PollOp) PollOp
      (LetCase.Structural.Finite.Stop.PureAtom.CObs Unit PollOp)) {m : Nat} {β : BoundCtx (Ty Unit) m}
    {t : LetCase.LocallyNameless.Tm Empty PollOp m} {A : Ty Unit} (e : A = A)
    (d : LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit)) β t A) γ ρ :
    LetCase.LocallyNameless.Derivation.denote (CVal Unit PollOp) M (castLD e d) γ ρ =
      LetCase.LocallyNameless.Derivation.denote (CVal Unit PollOp) M d γ ρ := rfl

theorem blockA_run (v : CVal Unit PollOp UU) (j : Fin 1) (ch : Choice Unit PollOp) (s : CVal Unit PollOp Un) :
    mrun (choiceModel false ch) ((readAW' v).block j).letD (Isotope.Semantics.BoundEnv.snoc env₀ s) =
      oneExchange oneReq (readK (T := SA) (.inl ()) v) s := by
  rcases v with ⟨⟩ | ⟨⟩ <;>
  simp only [mrun, readAW', readBlockWV, Body.letD, LetCase.LocallyNameless.Derivation.denote, pure_bind, eval_poll]
  · refine bind_congr fun y => ?_
    rcases y with u | u <;>
    · simp [denote_castLTm, Fin.last, injLD, LetCase.LocallyNameless.Derivation.denote, denote_castLD_eq, valD, valTm]
      rfl
  · refine bind_congr fun y => ?_
    rcases y with u | u <;>
    · simp [denote_castLTm, Fin.last, injLD, LetCase.LocallyNameless.Derivation.denote, denote_castLD_eq, valD, valTm]
      rfl

/-- The next block's packed state in the two-block loop. -/
def nextRB : Fin 2 → CVal Unit PollOp SB
  | 0 => .inr (.inl ())
  | 1 => .inl ()

theorem blockB_run (v : CVal Unit PollOp UU) (j : Fin 2) (ch : Choice Unit PollOp) (s : CVal Unit PollOp Un) :
    mrun (choiceModel false ch) ((readBW' v).block j).letD (Isotope.Semantics.BoundEnv.snoc env₀ s) =
      oneExchange oneReq (readK (nextRB j) v) s := by
  fin_cases j <;> rcases v with ⟨⟩ | ⟨⟩ <;>
  · simp only [mrun, readBW', readBlockWV, Body.letD, LetCase.LocallyNameless.Derivation.denote, pure_bind,
      eval_poll]
    refine bind_congr fun y => ?_
    rcases y with u | u <;>
    · simp [denote_castLTm, Fin.last, injLD, LetCase.LocallyNameless.Derivation.denote, denote_castLD_eq, valD, valTm]
      rfl

/-- The one-block loop's continuation. -/
def KA (v : CVal Unit PollOp UU) (s : CVal Unit PollOp SA) (e : CEvent Unit PollOp) : CVal Unit PollOp (.coprod PE SA) :=
  match s with
  | .inl x => readK (T := SA) (.inl ()) v x e
  | .inr z => (z : PEmpty).elim

/-- The two-block loop's continuation. -/
def KB (v : CVal Unit PollOp UU) (s : CVal Unit PollOp SB) (e : CEvent Unit PollOp) : CVal Unit PollOp (.coprod PE SB) :=
  match s with
  | .inl x => readK (nextRB 0) v x e
  | .inr (.inl x) => readK (nextRB 1) v x e
  | .inr (.inr z) => (z : PEmpty).elim

theorem bodyA_step (v : CVal Unit PollOp UU) (ch : Choice Unit PollOp) (s : CVal Unit PollOp SA) :
    mrun (choiceModel false ch) (graphBodyD (readAW' v)) (Isotope.Semantics.BoundEnv.snoc env₀ s) =
      oneStep oneReq (KA v) s := by
  rcases s with x | z
  · refine (mrun_dispLD_inl _ _ _ [] env₀ x).trans ?_
    refine (mrun_underIterLD _ ((readAW' v).block 0).letD _ _ x).trans ?_
    exact (blockA_run v 0 ch x).trans rfl
  · exact (z : PEmpty).elim

theorem bodyB_step (v : CVal Unit PollOp UU) (ch : Choice Unit PollOp) (s : CVal Unit PollOp SB) :
    mrun (choiceModel false ch) (graphBodyD (readBW' v)) (Isotope.Semantics.BoundEnv.snoc env₀ s) =
      oneStep oneReq (KB v) s := by
  rcases s with x | x | z
  · refine (mrun_dispLD_inl _ _ _ [] env₀ x).trans ?_
    refine (mrun_underIterLD _ ((readBW' v).block 0).letD _ _ x).trans ?_
    exact (blockB_run v 0 ch x).trans rfl
  · refine (mrun_dispLD_inr _ _ _ [] env₀ _).trans ?_
    refine (mrun_dispLD_inl _ _ _ _ _ x).trans ?_
    refine (mrun_underIterLD _ ((readBW' v).block 1).letD _ _ x).trans ?_
    exact (blockB_run v 1 ch x).trans rfl
  · exact (z : PEmpty).elim

/-- **Forgetting the block** (Elgot uniformity): both loops poll until a
terminal reply, then exit with the captured value. -/
theorem iterB_iterA (v : CVal Unit PollOp UU) :
    Silmaril.Elgot.iter (oneStep (oneReq (T := SB)) (KB v)) (.inl ()) =
      Silmaril.Elgot.iter (oneStep (oneReq (T := SA)) (KA v)) (.inl ()) := by
  have := Silmaril.Elgot.LawfulElgotMonad.uniformity (oneStep (oneReq (T := SB)) (KB v))
    (oneStep (oneReq (T := SA)) (KA v))
    (fun s : CVal Unit PollOp SB => match s with
      | .inl x => (.inl x : CVal Unit PollOp SA)
      | .inr (.inl x) => .inl x
      | .inr (.inr z) => (z : PEmpty).elim) (by
      funext x
      simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, oneStep, bind_assoc, pure_bind]
      rcases x with x | x | z
      · refine bind_congr fun y => ?_
        rcases y with u | u <;> rfl
      · refine bind_congr fun y => ?_
        rcases y with u | u <;> rfl
      · exact (z : PEmpty).elim)
  rw [this]
  simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, pure_bind]

def unitD0 : LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
    (.unit : LetCase.LocallyNameless.Tm Empty PollOp 0) Un := .unit

theorem irunA (v : CVal Unit PollOp UU) (ch : Choice Unit PollOp)
    (htot : LetCase.Structural.Finite.Stop.PureAtom.ChoiceTotal false ch) :
    irun (choiceModel false ch) (readAW' v).graphD env₀ =
      Silmaril.Elgot.iter (oneStep (oneReq (T := SA)) (KA v)) (.inl ()) := by
  have hA := LambdaSSA.Acyclic.Positional.Iter.ofFn_at rowRA 0 rfl
  have E := graphTm_equiv_loop' (pe := (false : Bool)) (readAW' v) (i := 0) (a := .unit) rfl (by decide) hA unitD0
  rw [irun_choice_eq_of_abortEquiv htot (readAW' v).graphD
    (LetIter.LocallyNameless.Derivation.iter (Morphism.CaseIter.derivation (injLD 0 hA unitD0))
      (Morphism.CaseIter.derivation (graphBodyD (readAW' v)))) (.equiv E) env₀]
  refine irun_iter_oneStep' _ _ ?_ (bodyA_step v ch)
  simp only [mrun, injLD, castLD, unitD0, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  rfl

theorem irunB (v : CVal Unit PollOp UU) (ch : Choice Unit PollOp)
    (htot : LetCase.Structural.Finite.Stop.PureAtom.ChoiceTotal false ch) :
    irun (choiceModel false ch) (readBW' v).graphD env₀ =
      Silmaril.Elgot.iter (oneStep (oneReq (T := SB)) (KB v)) (.inl ()) := by
  have hA := LambdaSSA.Acyclic.Positional.Iter.ofFn_at rowRB 0 rfl
  have E := graphTm_equiv_loop' (pe := (false : Bool)) (readBW' v) (i := 0) (a := .unit) rfl (by decide) hA unitD0
  rw [irun_choice_eq_of_abortEquiv htot (readBW' v).graphD
    (LetIter.LocallyNameless.Derivation.iter (Morphism.CaseIter.derivation (injLD 0 hA unitD0))
      (Morphism.CaseIter.derivation (graphBodyD (readBW' v)))) (.equiv E) env₀]
  refine irun_iter_oneStep' _ _ ?_ (bodyB_step v ch)
  simp only [mrun, injLD, castLD, unitD0, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  rfl

open LetCase.Structural.Finite.Stop.PureAtom (ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)
open ObserveExample (N)

theorem readHβ : ∀ i, IsEnum (readCtx.get i) := fun i => by
  fin_cases i
  exact .coprod .unit .unit

/-- **Equal typed weak observations of the actual RTL runs**, at every
valuation of the capture and from any stores holding it. -/
theorem read_choiceObs_proof (ch : Choice Unit PollOp) (htot : ChoiceTotal false ch)
    (ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) readCtx)
    (store store' : ULift.{1} Nat → Value (ULift.{1} (RAtom Unit PollOp)))
    (hs : ∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store (![N 7] i))
    (hs' : ∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store' (![N 7] i)) :
    choiceObs false ch readRA [N 9] store (packedExitType (List.ofFn (fun _ : Fin 1 => UU))) =
      choiceObs false ch readRB [N 9] store' (packedExitType (List.ofFn (fun _ : Fin 1 => UU))) := by
  unfold choiceObs
  rw [choiceRun_eq_captures ch readRA [N 9] ![N 7] readRA_elaborateCaptures readRA_readOnly store (encEnv ρ) hs,
    choiceRun_eq_captures ch readRB [N 9] ![N 7] readRB_elaborateCaptures readRB_readOnly store' (encEnv ρ) hs',
    ← obs_specialize' htot readAW readHβ ρ, ← obs_specialize' htot readBW readHβ ρ, specA, specB,
    ← obs_runTm_graphTm (false : Bool) ch _ (readA' _) rowRA, ← obs_runTm_graphTm (false : Bool) ch _ (readB' _) rowRB,
    irun_obs htot (readAW' (ρ 0)).graphD env₀, irun_obs htot (readBW' (ρ 0)).graphD env₀,
    irunA _ ch htot, irunB _ ch htot, iterB_iterA]

end Silmaril.Isotope.Bridge.NamedFlat.RowsExample
