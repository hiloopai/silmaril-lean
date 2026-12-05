module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Example
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Runs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Run.Thms

/-! # Proofs: the polling graphs have equal runs -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.OneRequestExample

open RunExample (PollOp)
open QuotientExample (oneReq eval_poll poll_visible)
open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CEvent Choice choiceModel mrun)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "P3" => (Ty.coprod Ty.unit (Ty.coprod Ty.unit (Ty.coprod Ty.unit Ty.empty)) : Ty Unit)
local notation "P1" => (Ty.coprod Ty.unit Ty.empty : Ty Unit)

theorem mrun_dispLD_inl (M : Isotope.Semantics.InstructionModel (CVal Unit PollOp) PollOp
      (LetCase.Structural.Finite.Stop.PureAtom.CObs Unit PollOp)) {T B : Ty Unit} {Ls : List (Ty Unit)}
    (code : (i : Nat) → i < (B :: Ls).length → (k : Nat) → LetCase.LocallyNameless.Tm Empty PollOp (0 + k + 1))
    (hc : ∀ (i : Nat) (h : i < (B :: Ls).length) (xs : List (Ty Unit)),
      LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit))
        ((extendCtx (BoundCtx.nil : BoundCtx (Ty Unit) 0) xs).snoc (B :: Ls)[i]) (code i h xs.length) T)
    (xs : List (Ty Unit)) (ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) (extendCtx BoundCtx.nil xs))
    (x : CVal Unit PollOp B) :
    mrun M (dispLD (β := BoundCtx.nil) (B :: Ls) code hc xs)
        (ρ.snoc (A := packedExitType (B :: Ls)) (Sum.inl x)) =
      mrun M (hc 0 (by simp) (packedExitType (B :: Ls) :: xs))
        ((ρ.snoc (A := packedExitType (B :: Ls)) (Sum.inl x)).snoc x) := by
  simp only [mrun, dispLD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  rfl

theorem mrun_dispLD_inr (M : Isotope.Semantics.InstructionModel (CVal Unit PollOp) PollOp
      (LetCase.Structural.Finite.Stop.PureAtom.CObs Unit PollOp)) {T B : Ty Unit} {Ls : List (Ty Unit)}
    (code : (i : Nat) → i < (B :: Ls).length → (k : Nat) → LetCase.LocallyNameless.Tm Empty PollOp (0 + k + 1))
    (hc : ∀ (i : Nat) (h : i < (B :: Ls).length) (xs : List (Ty Unit)),
      LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit))
        ((extendCtx (BoundCtx.nil : BoundCtx (Ty Unit) 0) xs).snoc (B :: Ls)[i]) (code i h xs.length) T)
    (xs : List (Ty Unit)) (ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) (extendCtx BoundCtx.nil xs))
    (y : CVal Unit PollOp (packedExitType Ls)) :
    mrun M (dispLD (β := BoundCtx.nil) (B :: Ls) code hc xs)
        (ρ.snoc (A := packedExitType (B :: Ls)) (Sum.inr y)) =
      mrun M (dispLD (β := BoundCtx.nil) Ls (fun i h => code (i + 1) (by simpa using h))
        (fun i h xs' => hc (i + 1) (by simpa using h) xs') (packedExitType (B :: Ls) :: xs))
        ((ρ.snoc (A := packedExitType (B :: Ls)) (Sum.inr y)).snoc y) := by
  simp only [mrun, dispLD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  rfl

/-- The next block's packed state, from block `j`. -/
def next3 : Fin 3 → CVal Unit PollOp P3
  | 0 => .inr (.inl ())
  | 1 => .inr (.inr (.inl ()))
  | 2 => .inl ()

theorem block3_run (j : Fin 3) (ch : Choice Unit PollOp) (s : CVal Unit PollOp Un) :
    mrun (choiceModel false ch) (poll3W.block j).letD (env₀.snoc s) = oneExchange oneReq (pollK' (next3 j)) s := by
  fin_cases j <;>
  · simp only [mrun, poll3W, pollBlockW, Body.letD, LetCase.LocallyNameless.Derivation.denote, pure_bind, eval_poll]
    refine bind_congr fun y => ?_
    rcases y with u | u <;>
    · simp [denote_castLTm, Fin.last, injLD, LetCase.LocallyNameless.Derivation.denote, denote_castLD]
      rfl

theorem block1_run (j : Fin 1) (ch : Choice Unit PollOp) (s : CVal Unit PollOp Un) :
    mrun (choiceModel false ch) (poll1W.block j).letD (env₀.snoc s) =
      oneExchange oneReq (pollK' (T := P1) (.inl ())) s := by
  simp only [mrun, poll1W, pollBlockW, Body.letD, LetCase.LocallyNameless.Derivation.denote, pure_bind, eval_poll]
  refine bind_congr fun y => ?_
  rcases y with u | u <;>
  · simp [denote_castLTm, Fin.last, injLD, LetCase.LocallyNameless.Derivation.denote, denote_castLD]
    rfl

/-- The next packed state of the three-block loop. -/
def nextOf3 : CVal Unit PollOp P3 → CVal Unit PollOp P3
  | .inl _ => next3 0
  | .inr (.inl _) => next3 1
  | .inr (.inr (.inl _)) => next3 2
  | .inr (.inr (.inr z)) => (z : PEmpty).elim

/-- The three-block loop's continuation. -/
def K3 (s : CVal Unit PollOp P3) (e : CEvent Unit PollOp) : CVal Unit PollOp (.coprod P1 P3) :=
  pollK' (nextOf3 s) s e

/-- The one-block loop's continuation. -/
def K1 (s : CVal Unit PollOp P1) (e : CEvent Unit PollOp) : CVal Unit PollOp (.coprod P1 P1) :=
  pollK' (.inl ()) s e

theorem body3_step (ch : Choice Unit PollOp) (s : CVal Unit PollOp P3) :
    mrun (choiceModel false ch) (graphBodyD poll3W) (env₀.snoc s) = oneStep oneReq K3 s := by
  rcases s with x | x | x | z
  · refine (mrun_dispLD_inl _ _ _ [] env₀ x).trans ?_
    refine (mrun_underIterLD _ (poll3W.block 0).letD _ _ x).trans ?_
    exact (block3_run 0 ch x).trans rfl
  · refine (mrun_dispLD_inr _ _ _ [] env₀ _).trans ?_
    refine (mrun_dispLD_inl _ _ _ _ _ x).trans ?_
    refine (mrun_underIterLD _ (poll3W.block 1).letD _ _ x).trans ?_
    exact (block3_run 1 ch x).trans rfl
  · refine (mrun_dispLD_inr _ _ _ [] env₀ _).trans ?_
    refine (mrun_dispLD_inr _ _ _ _ _ _).trans ?_
    refine (mrun_dispLD_inl _ _ _ _ _ x).trans ?_
    refine (mrun_underIterLD _ (poll3W.block 2).letD _ _ x).trans ?_
    exact (block3_run 2 ch x).trans rfl
  · exact (z : PEmpty).elim

theorem body1_step (ch : Choice Unit PollOp) (s : CVal Unit PollOp P1) :
    mrun (choiceModel false ch) (graphBodyD poll1W) (env₀.snoc s) = oneStep oneReq K1 s := by
  rcases s with x | z
  · refine (mrun_dispLD_inl _ _ _ [] env₀ x).trans ?_
    refine (mrun_underIterLD _ (poll1W.block 0).letD _ _ x).trans ?_
    exact (block1_run 0 ch x).trans rfl
  · exact (z : PEmpty).elim

/-- **Forgetting the phase**: the three-block loop and the one-block loop
iterate to the same computation (Elgot uniformity of `CObs`). -/
theorem iter3_iter1 :
    Silmaril.Elgot.iter (oneStep (oneReq (T := P3)) K3) (.inl ()) =
      Silmaril.Elgot.iter (oneStep (oneReq (T := P1)) K1) (.inl ()) := by
  have := Silmaril.Elgot.LawfulElgotMonad.uniformity (oneStep (oneReq (T := P3)) K3)
    (oneStep (oneReq (T := P1)) K1) (fun _ => .inl ()) (by
      funext x
      simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, oneStep, bind_assoc, pure_bind]
      refine bind_congr fun y => ?_
      rcases y with v | v <;> rfl)
  rw [this]
  simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, pure_bind]

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitValue)
open LetCase.Structural.Finite.Stop.PureAtom (ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)
open LetIter.LocallyNameless renaming Derivation → IDer

def unitD0 : LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
    (.unit : LetCase.LocallyNameless.Tm Empty PollOp 0) Un := .unit

theorem irun_poll3 (ch : Choice Unit PollOp) (htot : ChoiceTotal false ch) :
    irun (choiceModel false ch) poll3W.graphD env₀ =
      Silmaril.Elgot.iter (oneStep (oneReq (T := P3)) K3) (.inl ()) := by
  have hA := Positional.Iter.ofFn_at row3 0 rfl
  have E := graphTm_equiv_loop' (pe := (false : Bool)) poll3W (i := 0) (a := .unit) rfl (by decide) hA unitD0
  rw [irun_choice_eq_of_abortEquiv htot poll3W.graphD
    (IDer.iter (Morphism.CaseIter.derivation (injLD 0 hA unitD0)) (Morphism.CaseIter.derivation (graphBodyD poll3W)))
    (.equiv E) env₀]
  exact irun_iter_oneStep' _ _ (by simp only [mrun, injLD, castLD, unitD0,
    LetCase.LocallyNameless.Derivation.denote, pure_bind]; rfl) (body3_step ch)

theorem irun_poll1 (ch : Choice Unit PollOp) (htot : ChoiceTotal false ch) :
    irun (choiceModel false ch) poll1W.graphD env₀ =
      Silmaril.Elgot.iter (oneStep (oneReq (T := P1)) K1) (.inl ()) := by
  have hA := Positional.Iter.ofFn_at row1 0 rfl
  have E := graphTm_equiv_loop' (pe := (false : Bool)) poll1W (i := 0) (a := .unit) rfl (by decide) hA unitD0
  rw [irun_choice_eq_of_abortEquiv htot poll1W.graphD
    (IDer.iter (Morphism.CaseIter.derivation (injLD 0 hA unitD0)) (Morphism.CaseIter.derivation (graphBodyD poll1W)))
    (.equiv E) env₀]
  exact irun_iter_oneStep' _ _ (by simp only [mrun, injLD, castLD, unitD0,
    LetCase.LocallyNameless.Derivation.denote, pure_bind]; rfl) (body1_step ch)

/-- **The two original graphs have equal typed weak observations** under
every total choice, computed without any validity premise. -/
theorem poll3_poll1_region_obs (ch : Choice Unit PollOp) (htot : ChoiceTotal false ch) :
    obs (packedExitType (List.ofFn (fun _ : Fin 1 => Un)))
        ((region (choicePrimitive false ch) (encEnv (env₀ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) BoundCtx.nil))
          poll3G.erase >>= fun out => pure (packedExitValue out.1 out.2) :
            Silmaril.Elgot.ITree.Tree (Event PollOp (RAtom Unit PollOp)) (Silmaril.Isotope.Value (RAtom Unit PollOp)))) =
      obs (packedExitType (List.ofFn (fun _ : Fin 1 => Un)))
        ((region (choicePrimitive false ch) (encEnv (env₀ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) BoundCtx.nil))
          poll1G.erase >>= fun out => pure (packedExitValue out.1 out.2) :
            Silmaril.Elgot.ITree.Tree (Event PollOp (RAtom Unit PollOp)) (Silmaril.Isotope.Value (RAtom Unit PollOp)))) := by
  rw [← obs_runTm_graphTm (false : Bool) ch _ poll3G row3, ← obs_runTm_graphTm (false : Bool) ch _ poll1G row1,
    irun_obs htot poll3W.graphD env₀, irun_obs htot poll1W.graphD env₀, irun_poll3 ch htot, irun_poll1 ch htot,
    iter3_iter1]

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.OneRequestExample
