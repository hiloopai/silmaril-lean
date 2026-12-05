module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Branch.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Branch.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Example.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Example.Thms

/-! # Proofs: the capture-branch RTL regression -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.BranchExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.ForwardExample (QOp exitD)
open LambdaSSA (diverges)
open ObserveExample (N)
open LetCase.Structural.Finite.Stop.PureAtom (CVal)
open Silmaril.Isotope.Semantics (BoundEnv)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

theorem spinR_accepted : elaborateCaptures spinR exits ![N 7] = some spinG := by
  have h : ∃ g, elaborateCaptures spinR exits ![N 7] = some g ∧ g.entry = spinG.entry ∧
      ∀ j, g.block j = spinG.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j <;> rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  have e : g = spinG := by
    cases g
    simp only at he hb
    simp only [spinG, he]
    congr 1
    funext j
    exact hb j
  rw [hg, e]

theorem retR_accepted : elaborateCaptures retR exits ![N 7] = some retG := by
  have h : ∃ g, elaborateCaptures retR exits ![N 7] = some g ∧ g.entry = retG.entry ∧
      ∀ j, g.block j = retG.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j; rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  have e : g = retG := by
    cases g
    simp only at he hb
    simp only [retG, he]
    congr 1
    funext j
    exact hb j
  rw [hg, e]

theorem spinR_readOnly : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image ![N 7]) spinR := by
  unfold CFG.Cyclic.Captures.ReadOnly
  decide

theorem retR_readOnly : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image ![N 7]) retR := by
  unfold CFG.Cyclic.Captures.ReadOnly
  decide

theorem valσ_eq (ρ : BoundEnv (CVal Unit QOp) capβ) : valσ capβ ρ = fun _ => valTm UU (ρ 0) := by
  funext i
  fin_cases i
  rfl

theorem spin_hspin : ∀ ρ : BoundEnv (CVal Unit QOp) capβ, ∀ c',
    diverges ((spinG.bsubst (valσ capβ ρ)).branchNorm spinSilent) spinSilent c' = true →
      diverges ((spinG.bsubst (valσ capβ ρ)).branchNorm spinSilent) spinSilent 2 = true := by
  intro ρ _ _
  rw [valσ_eq]
  generalize ρ 0 = x
  rcases x with u | u <;> rfl

theorem ret_hspin : ∀ ρ : BoundEnv (CVal Unit QOp) capβ, ∀ c',
    diverges ((retG.bsubst (valσ capβ ρ)).branchNorm retSilent) retSilent c' = true →
      diverges ((retG.bsubst (valσ capβ ρ)).branchNorm retSilent) retSilent 0 = true := by
  intro ρ c' h
  fin_cases c'
  exact h

/-- **`spinR`, source-certified.** -/
def spinT : BranchTable Reg Reg Unit QOp (.term (.br (N 0) .unit)) (N 0, reqBlock)
    [(N 1, routeBlock), (N 2, cycA), (N 3, cycB)] exits ![N 7] capβ exitD where
  R _ := Un
  g := spinG
  accepted := spinR_accepted
  silent := spinSilent
  spin := 2
  hunit _ _ := rfl
  hsrc s hs := by
    fin_cases s
    · cases hs
    · exact ⟨_, rfl, by decide⟩
    · exact ⟨_, rfl, by decide⟩
    · exact ⟨_, rfl, by decide⟩
  hparam s hs := by
    fin_cases s
    · cases hs
    all_goals decide
  hvisB j hj := by
    fin_cases j
    · rfl
    all_goals cases hj
  hcheck j := by fin_cases j <;> rfl
  hrow _ := .unit
  entryRow := 0
  entryArg := .unit
  hentry := rfl
  hv := rfl
  da := .unit
  hfa := rfl
  hspin := spin_hspin

/-- **`retR`, source-certified.** It has no silent row. -/
def retT : BranchTable Reg Reg Unit QOp (.term (.br (N 0) .unit)) (N 0, retBlock) [] exits ![N 7] capβ exitD where
  R _ := Un
  g := retG
  accepted := retR_accepted
  silent := retSilent
  spin := 0
  hunit _ _ := rfl
  hsrc s hs := by
    fin_cases s
    cases hs
  hparam s hs := by
    fin_cases s
    cases hs
  hvisB j _ := by
    fin_cases j
    rfl
  hcheck j := by fin_cases j; rfl
  hrow _ := .unit
  entryRow := 0
  entryArg := .unit
  hentry := rfl
  hv := rfl
  da := .unit
  hfa := rfl
  hspin := ret_hspin

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CCall CEvent CObs Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)
open LambdaSSA.Acyclic.FlatLetCase.ClassifyExample (unitJump)
open LambdaSSA.Acyclic.FlatLetCase.PruneExample (mrun_unitJump_local' mrun_unitJump_exit')
open LambdaSSA.Acyclic.FlatLetCase.SpinExample (argL)
open SSA.FiniteSum (append)

local notation "PE" => packedExitType (List.ofFn exitD)
local notation "RT" => Tree (Event QOp (RAtom Unit QOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit QOp))

theorem q_visible : ∀ f : QOp, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

theorem q_total (ch : Choice Unit QOp) : ChoiceTotal false ch := fun f hf => (q_visible f hf).elim

theorem capβ_enum : ∀ i, IsEnum (capβ.get i) := fun i => by
  fin_cases i
  exact .coprod .unit .unit

theorem capβ_sum : ∀ i, ∃ A B, capβ.get i = .coprod A B := fun i => by
  fin_cases i
  exact ⟨_, _, rfl⟩

theorem cap_inj : Function.Injective (![N 7] : Fin 1 → Reg) := fun i j _ => Subsingleton.elim i j

/-- **The compiled RTL iff, instantiated** on `spinR` and `retR`. -/
theorem spin_ret_iff (hg : LambdaSSA.Region.HasType capβ.toList spinG.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType capβ.toList retG.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QOp) capβ, ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QOp)),
        (∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store (![N 7] i)) →
        (∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store' (![N 7] i)) →
        choiceObs false ch spinR exits store PE = choiceObs false ch retR exits store' PE :=
  compiledRegionValidity_iff_choiceObs_branch q_visible cap_inj capβ_enum capβ_sum spinT retT
    spinR_readOnly retR_readOnly hg hg'

/-- The valuation `κ = inl ()`. -/
def ρL : BoundEnv (CVal Unit QOp) capβ :=
  Fin.cases (motive := fun i => CVal Unit QOp (capβ.get i)) (Sum.inl PUnit.unit) (fun j => j.elim0)

abbrev R4 : Fin 4 → Ty Unit := fun _ => Un
abbrev R1 : Fin 1 → Ty Unit := fun _ => Un

/-- `spinR` at `κ = inl`, normalized: the request, then the silent cycle. -/
def spinL : LambdaSSA.FiniteCFG QOp 4 2 0 :=
  ⟨.br 0 .unit, ![.let₁ (.op .query (.inl .unit)) (.br 1 .unit), .br 2 .unit, .br 3 .unit, .br 2 .unit]⟩

def spinL0W : Body QOp (append R4 exitD) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un)
    (.let₁ (.op .query (.inl .unit)) (.br 1 .unit)) :=
  Body.let₁ (A := UU) ⟨.op QOp.query (.inl .unit), .op (.inl .unit)⟩ (unitJump R4 1 rfl)

def spinLW : Witness spinL BoundCtx.nil R4 exitD where
  entry := unitJump R4 0 rfl
  block j := Fin.cases spinL0W (fun k => Fin.cases (unitJump R4 2 rfl) (fun k => Fin.cases (unitJump R4 3 rfl)
    (fun k => Fin.cases (unitJump R4 2 rfl) (fun k => k.elim0) k) k) k) j

/-- `retR` at `κ = inl`: the request, then exit `0`. -/
def retL : LambdaSSA.FiniteCFG QOp 1 2 0 := ⟨.br 0 .unit, ![.let₁ (.op .query (.inl .unit)) (.br 1 .unit)]⟩

def retL0W : Body QOp (append R1 exitD) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un)
    (.let₁ (.op .query (.inl .unit)) (.br 1 .unit)) :=
  Body.let₁ (A := UU) ⟨.op QOp.query (.inl .unit), .op (.inl .unit)⟩ (unitJump R1 1 rfl)

def retLW : Witness retL BoundCtx.nil R1 exitD where
  entry := unitJump R1 0 rfl
  block j := Fin.cases retL0W (fun k => k.elim0) j

theorem spinL_eq : (spinG.bsubst (valσ capβ ρL)).branchNorm spinSilent = spinL := by
  show (⟨_, _⟩ : LambdaSSA.FiniteCFG QOp 4 2 0) = ⟨_, _⟩
  congr 1
  funext j
  fin_cases j <;> rfl

theorem retL_eq : (retG.bsubst (valσ capβ ρL)).branchNorm retSilent = retL := by
  show (⟨_, _⟩ : LambdaSSA.FiniteCFG QOp 1 2 0) = ⟨_, _⟩
  congr 1
  funext j
  fin_cases j
  rfl

theorem spinL_rows : SpinRowsSyn spinL spinSilent := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · fin_cases j
    · rfl
    all_goals cases hj
  · fin_cases j
    · cases hj
    · exact ⟨2, .unit, rfl, rfl, rfl⟩
    · exact ⟨3, .unit, rfl, rfl, rfl⟩
    · exact ⟨2, .unit, rfl, rfl, rfl⟩

theorem retL_rows : SpinRowsSyn retL retSilent := by
  refine ⟨fun j _ => ?_, fun j hj => ?_⟩
  · fin_cases j
    rfl
  · fin_cases j
    cases hj

/-- The exchange `query(inl ()) ↦ inl ()`. -/
abbrev eL : CEvent Unit QOp :=
  ⟨QOp.query, argL, (Sum.inl PUnit.unit : CVal Unit QOp (instrTrg (τ := Ty Unit) QOp.query))⟩

/-- After the request, the spin branch never exits. -/
theorem spinL0_no_exit (ch : Choice Unit QOp) (b : CVal Unit QOp PE) :
    ((Except.ok (Sum.inl b : CVal Unit QOp (flatTy R4 exitD)), FreeMonoid.of eL) :
        Except (CCall Unit QOp) (CVal Unit QOp (flatTy R4 exitD)) × FreeMonoid (CEvent Unit QOp)) ∉
      (mrun (choiceModel false ch) spinL0W.letD (env₀.snoc PUnit.unit)).outcomes := by
  simp only [mrun, spinL0W, Body.letD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  rw [eval_visible' q_visible]
  intro hm
  rcases (mem_pending_bind' (c := (⟨QOp.query, argL⟩ : CCall Unit QOp)) _ _ _).mp hm with ⟨he, -⟩ | ⟨y, v, hv, hw⟩
  · cases he
  · obtain ⟨-, rfl⟩ := (of_eq_of_mul_iff' _ _ _).mp hw
    obtain ⟨s', hs'⟩ := mrun_unitJump_local' (n := 4) R4 1 rfl (by decide) (choiceModel false ch)
      (BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := Un) (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil) PUnit.unit) y)
    simp only [mrun] at hs'
    rw [hs'] at hv
    have hv' : ((Except.ok (Sum.inl b : CVal Unit QOp (flatTy R4 exitD)), (1 : FreeMonoid (CEvent Unit QOp))) :
        Except (CCall Unit QOp) (CVal Unit QOp (flatTy R4 exitD)) × FreeMonoid (CEvent Unit QOp)) =
        (Except.ok (Sum.inr s'), 1) := hv
    simp at hv'

/-- After the same request, the variant returns. -/
theorem retL0_exit (ch : Choice Unit QOp) :
    ∃ b : CVal Unit QOp PE, ((Except.ok (Sum.inl b : CVal Unit QOp (flatTy R1 exitD)), FreeMonoid.of eL) :
        Except (CCall Unit QOp) (CVal Unit QOp (flatTy R1 exitD)) × FreeMonoid (CEvent Unit QOp)) ∈
      (mrun (choiceModel false ch) retL0W.letD (env₀.snoc PUnit.unit)).outcomes := by
  obtain ⟨b, hb⟩ := mrun_unitJump_exit' (n := 1) R1 1 rfl (by decide) (choiceModel false ch)
    (BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := Un) (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil) PUnit.unit)
      (Sum.inl PUnit.unit))
  refine ⟨b, ?_⟩
  simp only [mrun, retL0W, Body.letD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  rw [eval_visible' q_visible]
  refine (mem_pending_bind' (c := (⟨QOp.query, argL⟩ : CCall Unit QOp)) _ _ _).mpr
    (Or.inr ⟨Sum.inl PUnit.unit, 1, ?_, (mul_one _).symm⟩)
  simp only [mrun] at hb
  rw [hb]
  rfl

/-- **A spin branch after the request is not a return after it**: the
elaborated tables are not valid. -/
theorem spin_ret_invalid (hg : LambdaSSA.Region.HasType capβ.toList spinG.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType capβ.toList retG.erase (List.ofFn exitD)) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' := by
  intro hv
  let ch₀ : Choice Unit QOp := fun _ _ => none
  have h := spinT.w.region_obs_eq_of_regionValidity (q_total ch₀) retT.w hg hg' hv ρL
  rw [region_obs_branchNorm' capβ_enum capβ_sum spinT.w (spinT.fwd') (q_total ch₀) ρL,
    region_obs_branchNorm' capβ_enum capβ_sum retT.w (retT.fwd') (q_total ch₀) ρL] at h
  change obs PE ((region (choicePrimitive false ch₀) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
      ((spinG.bsubst (valσ capβ ρL)).branchNorm spinSilent).erase >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) =
    obs PE ((region (choicePrimitive false ch₀) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
      ((retG.bsubst (valσ capβ ρL)).branchNorm retSilent).erase >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) at h
  rw [spinL_eq, retL_eq] at h
  obtain ⟨b, hb⟩ := retL0_exit ch₀
  have hm := (Witness.region_exit_one_iff (q_total ch₀) retLW (SpinRowsSyn.spinRows' q_visible retLW retL_rows)
    (i := 0) (a := .unit) rfl (by decide) .unit (v := ()) (fun _ => rfl) b eL).mpr (by exact hb)
  rw [← h, Witness.region_exit_one_iff (q_total ch₀) spinLW (SpinRowsSyn.spinRows' q_visible spinLW spinL_rows)
    (i := 0) (a := .unit) rfl (by decide) .unit (v := ()) (fun _ => rfl)] at hm
  exact spinL0_no_exit ch₀ b hm

/-- **The actual mutable RTL runs disagree** for some total choice,
valuation and matching stores. -/
theorem spin_ret_choiceObs_ne :
    ¬ ∀ ch, ChoiceTotal false ch → ∀ ρ : BoundEnv (CVal Unit QOp) capβ,
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QOp)),
        (∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store (![N 7] i)) →
        (∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store' (![N 7] i)) →
        choiceObs false ch spinR exits store PE = choiceObs false ch retR exits store' PE := fun h =>
  spin_ret_invalid (LambdaSSA.FiniteCFG.HasType.erase spinT.w.typed) (LambdaSSA.FiniteCFG.HasType.erase retT.w.typed)
    ((spin_ret_iff _ _).mpr h)

end Silmaril.Isotope.Bridge.NamedFlat.BranchExample
