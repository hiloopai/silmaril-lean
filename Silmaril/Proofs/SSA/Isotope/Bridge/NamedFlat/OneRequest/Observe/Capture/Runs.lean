module

public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Capture.Elab
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.ExampleValid
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Lift.Defs

/-! # Proofs: the capture tables' runs, at every valuation -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.CaptureExample

open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.RunExample (PollOp)
open LambdaSSA.Acyclic.FlatLetCase.QuotientExample (oneReq eval_poll poll_visible)
open LambdaSSA.Acyclic.FlatLetCase.OneRequestExample (denote_castLTm mrun_dispLD_inl mrun_dispLD_inr)
open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CEvent Choice choiceModel mrun)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)
local notation "PA" => (Ty.coprod UU Ty.empty : Ty Unit)
local notation "PB" => (Ty.coprod UU (Ty.coprod UU Ty.empty) : Ty Unit)

theorem denote_castLD_UU (M : Isotope.Semantics.InstructionModel (CVal Unit PollOp) PollOp
      (LetCase.Structural.Finite.Stop.PureAtom.CObs Unit PollOp)) {m : Nat} {β : BoundCtx (Ty Unit) m}
    {t : LetCase.LocallyNameless.Tm Empty PollOp m} (e : UU = UU)
    (d : LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit)) β t UU) γ ρ :
    LetCase.LocallyNameless.Derivation.denote (CVal Unit PollOp) M (castLD e d) γ ρ =
      LetCase.LocallyNameless.Derivation.denote (CVal Unit PollOp) M d γ ρ := rfl

/-- On `inl`, continue at `t s`; on `inr`, exit with the parameter `s`. -/
def capK {T : Ty Unit} (t : CVal Unit PollOp UU → CVal Unit PollOp T) (s : CVal Unit PollOp UU)
    (e : CEvent Unit PollOp) : CVal Unit PollOp (.coprod PA T) :=
  match (e.reply : PUnit ⊕ PUnit) with
  | .inl _ => .inr (t s)
  | .inr _ => .inl (.inl s)

theorem specA (ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) capCtx) :
    flatA.bsubst (valσ capCtx ρ) = flatA' (valTm UU (ρ 0)) := by
  simp only [LambdaSSA.FiniteCFG.bsubst, flatA, flatA']
  congr 1

theorem specB (ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) capCtx) :
    flatB.bsubst (valσ capCtx ρ) = flatB' (valTm UU (ρ 0)) := by
  simp only [LambdaSSA.FiniteCFG.bsubst, flatB, flatB']
  congr 1

variable {t : LetCase.LocallyNameless.Tm Empty PollOp 0}
  (dt : LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil t UU)

theorem blockA_run (j : Fin 1) (ch : Choice Unit PollOp) (s : CVal Unit PollOp UU) :
    mrun (choiceModel false ch) ((flatAW' dt).block j).letD (Isotope.Semantics.BoundEnv.snoc env₀ s) =
      oneExchange oneReq (capK (T := PA) .inl) s := by
  simp only [mrun, flatAW', capBlockW, Body.letD, LetCase.LocallyNameless.Derivation.denote, pure_bind, eval_poll]
  refine bind_congr fun y => ?_
  rcases y with u | u <;>
  · simp [denote_castLTm, Fin.last, injLD, LetCase.LocallyNameless.Derivation.denote, denote_castLD_UU]
    rfl

/-- The next block's packed state in the two-block loop. -/
def nextB : Fin 2 → CVal Unit PollOp UU → CVal Unit PollOp PB
  | 0 => fun s => .inr (.inl s)
  | 1 => fun s => .inl s

theorem blockB_run (j : Fin 2) (ch : Choice Unit PollOp) (s : CVal Unit PollOp UU) :
    mrun (choiceModel false ch) ((flatBW' dt).block j).letD (Isotope.Semantics.BoundEnv.snoc env₀ s) =
      oneExchange oneReq (capK (nextB j)) s := by
  fin_cases j <;>
  · simp only [mrun, flatBW', capBlockW, Body.letD, LetCase.LocallyNameless.Derivation.denote, pure_bind,
      eval_poll]
    refine bind_congr fun y => ?_
    rcases y with u | u <;>
    · simp [denote_castLTm, Fin.last, injLD, LetCase.LocallyNameless.Derivation.denote, denote_castLD_UU]
      rfl

/-- The one-block loop's continuation. -/
def KA (s : CVal Unit PollOp PA) (e : CEvent Unit PollOp) : CVal Unit PollOp (.coprod PA PA) :=
  match s with
  | .inl x => capK (T := PA) .inl x e
  | .inr z => (z : PEmpty).elim

/-- The two-block loop's continuation. -/
def KB (s : CVal Unit PollOp PB) (e : CEvent Unit PollOp) : CVal Unit PollOp (.coprod PA PB) :=
  match s with
  | .inl x => capK (nextB 0) x e
  | .inr (.inl x) => capK (nextB 1) x e
  | .inr (.inr z) => (z : PEmpty).elim

theorem bodyA_step (ch : Choice Unit PollOp) (s : CVal Unit PollOp PA) :
    mrun (choiceModel false ch) (graphBodyD (flatAW' dt)) (Isotope.Semantics.BoundEnv.snoc env₀ s) =
      oneStep oneReq KA s := by
  rcases s with x | z
  · refine (mrun_dispLD_inl _ _ _ [] env₀ x).trans ?_
    refine (mrun_underIterLD _ ((flatAW' dt).block 0).letD _ _ x).trans ?_
    exact (blockA_run dt 0 ch x).trans rfl
  · exact (z : PEmpty).elim

theorem bodyB_step (ch : Choice Unit PollOp) (s : CVal Unit PollOp PB) :
    mrun (choiceModel false ch) (graphBodyD (flatBW' dt)) (Isotope.Semantics.BoundEnv.snoc env₀ s) =
      oneStep oneReq KB s := by
  rcases s with x | x | z
  · refine (mrun_dispLD_inl _ _ _ [] env₀ x).trans ?_
    refine (mrun_underIterLD _ ((flatBW' dt).block 0).letD _ _ x).trans ?_
    exact (blockB_run dt 0 ch x).trans rfl
  · refine (mrun_dispLD_inr _ _ _ [] env₀ _).trans ?_
    refine (mrun_dispLD_inl _ _ _ _ _ x).trans ?_
    refine (mrun_underIterLD _ ((flatBW' dt).block 1).letD _ _ x).trans ?_
    exact (blockB_run dt 1 ch x).trans rfl
  · exact (z : PEmpty).elim

/-- **Forgetting the block, keeping the parameter.** -/
theorem iterB_iterA (v : CVal Unit PollOp UU) :
    Silmaril.Elgot.iter (oneStep (oneReq (T := PB)) KB) (.inl v) =
      Silmaril.Elgot.iter (oneStep (oneReq (T := PA)) KA) (.inl v) := by
  have := Silmaril.Elgot.LawfulElgotMonad.uniformity (oneStep (oneReq (T := PB)) KB)
    (oneStep (oneReq (T := PA)) KA)
    (fun s : CVal Unit PollOp PB => match s with
      | .inl x => (.inl x : CVal Unit PollOp PA)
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

variable {v : CVal Unit PollOp UU} (hdt : ∀ ch, mrun (choiceModel false ch) dt env₀ = pure v)

include hdt in
theorem irunA (ch : Choice Unit PollOp) (htot : LetCase.Structural.Finite.Stop.PureAtom.ChoiceTotal false ch) :
    irun (choiceModel false ch) (flatAW' dt).graphD env₀ = Silmaril.Elgot.iter (oneStep (oneReq (T := PA)) KA) (.inl v) := by
  have hA := LambdaSSA.Acyclic.Positional.Iter.ofFn_at rowA 0 rfl
  have E := graphTm_equiv_loop' (pe := (false : Bool)) (flatAW' dt) (i := 0) (a := t) rfl (by decide) hA dt
  rw [irun_choice_eq_of_abortEquiv htot (flatAW' dt).graphD
    (LetIter.LocallyNameless.Derivation.iter (Morphism.CaseIter.derivation (injLD 0 hA dt))
      (Morphism.CaseIter.derivation (graphBodyD (flatAW' dt)))) (.equiv E) env₀]
  refine irun_iter_oneStep' _ _ ?_ (bodyA_step dt ch)
  have h := hdt ch
  simp only [mrun] at h ⊢
  simp only [injLD, castLD, LetCase.LocallyNameless.Derivation.denote]
  rw [h, pure_bind]
  rfl

include hdt in
theorem irunB (ch : Choice Unit PollOp) (htot : LetCase.Structural.Finite.Stop.PureAtom.ChoiceTotal false ch) :
    irun (choiceModel false ch) (flatBW' dt).graphD env₀ = Silmaril.Elgot.iter (oneStep (oneReq (T := PB)) KB) (.inl v) := by
  have hA := LambdaSSA.Acyclic.Positional.Iter.ofFn_at rowB 0 rfl
  have E := graphTm_equiv_loop' (pe := (false : Bool)) (flatBW' dt) (i := 0) (a := t) rfl (by decide) hA dt
  rw [irun_choice_eq_of_abortEquiv htot (flatBW' dt).graphD
    (LetIter.LocallyNameless.Derivation.iter (Morphism.CaseIter.derivation (injLD 0 hA dt))
      (Morphism.CaseIter.derivation (graphBodyD (flatBW' dt)))) (.equiv E) env₀]
  refine irun_iter_oneStep' _ _ ?_ (bodyB_step dt ch)
  have h := hdt ch
  simp only [mrun] at h ⊢
  simp only [injLD, castLD, LetCase.LocallyNameless.Derivation.denote]
  rw [h, pure_bind]
  rfl

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitValue)
open LetCase.Structural.Finite.Stop.PureAtom (ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)
open ObserveExample (N)

theorem hβ : ∀ i, IsEnum (capCtx.get i) := fun i => by
  fin_cases i
  exact .coprod .unit .unit

/-- **Equal typed weak observations of the actual RTL runs, at every
valuation of the capture, from any stores holding it.** -/
theorem capture_choiceObs_proof (ch : Choice Unit PollOp) (htot : ChoiceTotal false ch)
    (ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) capCtx)
    (store store' : ULift.{1} Nat → Value (ULift.{1} (RAtom Unit PollOp)))
    (hs : ∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store (![N 7] i))
    (hs' : ∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store' (![N 7] i)) :
    choiceObs false ch rtlA [N 9] store (packedExitType (List.ofFn (fun _ : Fin 1 => UU))) =
      choiceObs false ch rtlB [N 9] store' (packedExitType (List.ofFn (fun _ : Fin 1 => UU))) := by
  unfold choiceObs
  rw [choiceRun_eq_inputs' ch rtlA [N 9] ![N 7] rtlA_elaborate rtlA_closed store (encEnv ρ) hs,
    choiceRun_eq_inputs' ch rtlB [N 9] ![N 7] rtlB_elaborate rtlB_closed store' (encEnv ρ) hs',
    ← obs_specialize' htot flatAW hβ ρ, ← obs_specialize' htot flatBW hβ ρ, specA, specB,
    ← obs_runTm_graphTm (false : Bool) ch _ (flatA' _) rowA, ← obs_runTm_graphTm (false : Bool) ch _ (flatB' _) rowB]
  have hdt : ∀ ch, mrun (choiceModel false ch) (valD (β := BoundCtx.nil) UU (.coprod .unit .unit) (ρ 0)) env₀ =
      pure (ρ 0) := fun ch => mrun_valD (choiceModel false ch) UU (.coprod .unit .unit) (ρ 0) env₀
  rw [irun_obs htot (flatAW' (valD (β := BoundCtx.nil) UU (.coprod .unit .unit) (ρ 0))).graphD env₀,
    irun_obs htot (flatBW' (valD (β := BoundCtx.nil) UU (.coprod .unit .unit) (ρ 0))).graphD env₀,
    irunA _ hdt ch htot, irunB _ hdt ch htot, iterB_iterA]

/-- **Compiled region validity of the two capture tables**, from the
all-valuation run equality. -/
theorem capture_valid_proof :
    RepairedRegionValidity (false : Bool) (LambdaSSA.FiniteCFG.HasType.erase flatAW.typed)
      (LambdaSSA.FiniteCFG.HasType.erase flatBW.typed) :=
  (compiledRegionValidity_iff_choiceObs_open poll_visible rtlA rtlB [N 9] ![N 7]
    (fun a b _ => Subsingleton.elim a b) rtlA_elaborate rtlB_elaborate rtlA_closed rtlB_closed rfl rfl
    flatAW flatBW _ _ hβ (fun _ => .coprod .unit .unit) (fun _ => .coprod .unit .unit)
    (i := 0) (a := .bv 0) rfl (by decide) rfl .bv (i' := 0) (a' := .bv 0) rfl (by decide) rfl .bv).mpr
    fun ch htot ρ store store' hs hs' => capture_choiceObs_proof ch htot ρ store store' hs hs'

section Varies

open Silmaril.Semantics.NondeterministicTrace
open LambdaSSA.Acyclic.FlatLetCase.RunExample (evInr)

theorem iterA_fix (a : CVal Unit PollOp PA) :
    Silmaril.Elgot.iter (oneStep (oneReq (T := PA)) KA) a =
      (oneStep oneReq KA a >>= Sum.elim pure (Silmaril.Elgot.iter (oneStep (oneReq (T := PA)) KA))) :=
  congrFun (Silmaril.Elgot.LawfulElgotMonad.fixpoint _) a

/-- After one terminal reply, the one-block loop exits with its parameter. -/
theorem iterA_mem (v : CVal Unit PollOp UU) :
    ((Except.ok (.inl v), FreeMonoid.of evInr) : Except _ (CVal Unit PollOp PA) × _) ∈
      (Silmaril.Elgot.iter (oneStep (oneReq (T := PA)) KA) (.inl v)).outcomes := by
  rw [iterA_fix]
  refine Tagged.mem_bind.mpr (Or.inr ⟨.inl (.inl v), FreeMonoid.of evInr, 1, ?_, rfl, mul_one _⟩)
  refine Tagged.mem_bind.mpr (Or.inr ⟨.inr (), FreeMonoid.of evInr, 1, Or.inr ⟨.inr (), rfl⟩, rfl, mul_one _⟩)

/-- No other parameter produces that history and result. -/
theorem iterA_not_mem {v w : CVal Unit PollOp UU} (hne : v ≠ w) :
    ((Except.ok (.inl v), FreeMonoid.of evInr) : Except _ (CVal Unit PollOp PA) × _) ∉
      (Silmaril.Elgot.iter (oneStep (oneReq (T := PA)) KA) (.inl w)).outcomes := by
  intro h
  rw [iterA_fix] at h
  rcases Tagged.mem_bind.mp h with ⟨t, ht, -⟩ | ⟨a, u, v', ha, hk, huv⟩
  · cases ht
  rcases Tagged.mem_bind.mp ha with ⟨t, ht, -⟩ | ⟨y, u₁, v₁, hy, hp, hu⟩
  · cases ht
  rcases hy with hy | ⟨y', hy'⟩
  · cases hy
  · cases hy'
    have hp' : ((Except.ok a, v₁) : Except _ (CVal Unit PollOp (.coprod PA PA)) × _) =
        (.ok (KA (.inl w) ⟨PollOp.poll, (), y⟩), 1) := hp
    obtain ⟨ha', rfl⟩ := Prod.mk.inj hp'
    cases ha'
    rw [mul_one] at hu
    subst hu
    have hl : (FreeMonoid.of (⟨PollOp.poll, (), y⟩ : CEvent Unit PollOp) * v').toList =
        (FreeMonoid.of evInr).toList := congrArg FreeMonoid.toList huv
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.cons.injEq] at hl
    obtain ⟨hev, hv⟩ := hl
    have hy : y = .inr () := by
      cases y with
      | inl u => cases hev
      | inr u => rfl
    subst hy
    have hv1 : v' = 1 := by rw [← FreeMonoid.ofList_toList v', show FreeMonoid.toList v' = [] by simpa using hv]; rfl
    subst hv1
    simp [KA, capK] at hk
    have hk' : ((Except.ok (Sum.inl v), (1 : FreeMonoid (CEvent Unit PollOp))) :
        Except (LetCase.Structural.Finite.Stop.PureAtom.CCall Unit PollOp) (CVal Unit PollOp PA) × _) =
        (Except.ok (Sum.inl w), 1) := hk
    exact hne (Sum.inl.inj (Except.ok.inj (Prod.mk.inj hk').1))

end Varies

/-- The actual run of `rtlA` from a store holding `ρ`, as a one-request iteration. -/
theorem choiceObsA_eq (ch : Choice Unit PollOp) (htot : ChoiceTotal false ch)
    (ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) capCtx)
    (store : ULift.{1} Nat → Value (ULift.{1} (RAtom Unit PollOp)))
    (hs : ∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store (![N 7] i)) :
    choiceObs false ch rtlA [N 9] store (packedExitType (List.ofFn (fun _ : Fin 1 => UU))) =
      (Silmaril.Elgot.iter (oneStep (oneReq (T := PA)) KA) (.inl (ρ 0))).outcomes := by
  unfold choiceObs
  rw [choiceRun_eq_inputs' ch rtlA [N 9] ![N 7] rtlA_elaborate rtlA_closed store (encEnv ρ) hs,
    ← obs_specialize' htot flatAW hβ ρ, specA, ← obs_runTm_graphTm (false : Bool) ch _ (flatA' _) rowA,
    irun_obs htot (flatAW' (valD (β := BoundCtx.nil) UU (.coprod .unit .unit) (ρ 0))).graphD env₀,
    irunA _ (fun ch => mrun_valD (choiceModel false ch) UU (.coprod .unit .unit) (ρ 0) env₀) ch htot]

/-- **The capture is observable**: from stores holding different values of
the capture, the actual runs have different typed weak observations. A
mismatched store pairing therefore breaks the equality. -/
theorem capture_varies_proof (ch : Choice Unit PollOp) (htot : ChoiceTotal false ch)
    (ρ ρ' : Isotope.Semantics.BoundEnv (CVal Unit PollOp) capCtx) (hne : ρ 0 ≠ ρ' 0)
    (store store' : ULift.{1} Nat → Value (ULift.{1} (RAtom Unit PollOp)))
    (hs : ∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store (![N 7] i))
    (hs' : ∀ i : Fin 1, (encEnv ρ' i.val).map ULift.up = store' (![N 7] i)) :
    choiceObs false ch rtlA [N 9] store (packedExitType (List.ofFn (fun _ : Fin 1 => UU))) ≠
      choiceObs false ch rtlB [N 9] store' (packedExitType (List.ofFn (fun _ : Fin 1 => UU))) := by
  rw [← capture_choiceObs_proof ch htot ρ' store' store' hs' hs', choiceObsA_eq ch htot ρ store hs,
    choiceObsA_eq ch htot ρ' store' hs']
  intro h
  have hm := iterA_mem (ρ 0)
  rw [h] at hm
  exact iterA_not_mem hne hm

end Silmaril.Isotope.Bridge.NamedFlat.CaptureExample
