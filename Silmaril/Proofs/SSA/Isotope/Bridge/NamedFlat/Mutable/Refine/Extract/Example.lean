module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Extract.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Extract.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Example.Thms
public import Silmaril.Semantics.ITree.Signature.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Next.Thms

/-! # Proofs: categorical refutations in the carried-register example -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.RefineExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv encodeValue)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CCall CEvent Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive encEnv obs_vis_pending_iff)
open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis vis_bind iterate_fixpoint)
open LambdaSSA.Semantics.Interaction (Event liftPrim mapTree mapTransfer request)
open Morphism.SSAIter (OrderedRegionValidity)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)
local notation "PE" => packedExitType (List.ofFn exitD)

theorem le_refl' : ∀ f : QR, le f f = true := by intro f; cases f <;> rfl

theorem le_trans' : ∀ f g h : QR, le f g = true → le g h = true → le f h = true := by
  intro f g h; cases f <;> cases g <;> cases h <;> simp [le]

/-- The wrong-operand table in the fragment. -/
def opS : SilentExitSource Reg Reg QR opR regs (N 10) (fun _ => 0) (fun _ => false) where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  hE := by decide
  entryLabel := N 0
  entryBlock := blockA .lo (N 7) (N 10)
  hentry := rfl
  hlookup := rfl
  hentryE := by decide

theorem op_typed : argsTypedD opR exits regs ptys exitD (fun _ => none) = true := by decide

abbrev V1 := Value (ULift.{1} (RAtom Unit QR))

noncomputable abbrev M (ch : Choice Unit QR) :=
  treeModel (liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch))

theorem call_eq (ch : Choice Unit QR) (f : QR) (x : V1) :
    liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch) f x =
      vis (Event.call f (x.map ULift.down)) (fun y => pure (y.map ULift.up)) := by
  simp only [liftPrim, choicePrimitive, qr_visible', ↓reduceIte, request, mapTree,
    Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  congr 1
  funext r
  exact Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

theorem mapTree_vis'.{u, v} {A : Type u} {B : Type v} (a : A → B) {R : Type} (e : Event QR (RAtom Unit QR) R)
    (k : R → Tree (Event QR (RAtom Unit QR)) A) :
    mapTree a (vis e k) = vis e fun r => mapTree a (k r) := by
  simp only [mapTree, Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  rfl

/-- **The first request of `table f x y`** is `f((x, y))` on the initial
store. -/
theorem choiceObs_first' (ch : Choice Unit QR) (f : QR) (x y : Reg) (store : Reg → V1) (D : Ty Unit) :
    ∃ k, choiceObs (false : Bool) ch (table f x y) exits store D =
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs D
        (vis (Event.call f ((Value.pair (store x) (store y)).map ULift.down)) k) := by
  have h : (table f x y).blocks.lookup (N 0) = some (blockA f x y) := rfl
  unfold choiceObs choiceRun
  rw [show CFG.Cyclic.run (M ch) (table f x y) store =
      iter (CFG.Cyclic.step (M ch) (table f x y).blocks) (N 0, store (N 10), store) by
    simp [CFG.Cyclic.run, table, CFG.Body.exec, CFG.Term.exec, Val.eval, treeModel],
    congrFun (iterate_fixpoint _) _]
  have hu : ∀ z, upd store (N 10) (store (N 10)) z = store z := fun z => by
    simp only [upd]
    split <;> simp_all
  simp only [CFG.Cyclic.step, h, blockA, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind,
    mapTree_vis', hu]
  exact ⟨_, rfl⟩

/-- **The wrong operand fails the observation order.** From `p = inl ()` and
`a = inr ()`, `opR` can stop pending on `lo((inr (), inl ()))`. Every pending
stop of `hiR` at that point is `hi((inl (), inr ()))`, a different operand. -/
theorem not_op_obs_le_hi (ch : Choice Unit QR) (D : Ty Unit) :
    ¬ ObsLe le (choiceObs (false : Bool) ch opR exits splitStore D)
      (choiceObs (false : Bool) ch hiR exits splitStore D) := by
  intro H
  obtain ⟨k, hk⟩ := choiceObs_first' ch .lo (N 7) (N 10) splitStore D
  obtain ⟨k', hk'⟩ := choiceObs_first' ch .hi (N 10) (N 7) splitStore D
  have e : (Value.pair (splitStore (N 7)) (splitStore (N 10))).map ULift.down =
      encodeValue _ (.product UU UU) ((Sum.inr PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QR (.product UU UU)) := by
    simp [splitStore, upd, Value.map]; rfl
  have e' : (Value.pair (splitStore (N 10)) (splitStore (N 7))).map ULift.down =
      encodeValue _ (.product UU UU) ((Sum.inl PUnit.unit, Sum.inr PUnit.unit) : CVal Unit QR (.product UU UU)) := by
    simp [splitStore, upd, Value.map]; rfl
  rw [e] at hk
  rw [e'] at hk'
  have hm : ((.error ⟨QR.lo, ((Sum.inr PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QR (.product UU UU))⟩, 1) :
      Except (CCall Unit QR) (CVal Unit QR D) × FreeMonoid (CEvent Unit QR)) ∈
      choiceObs (false : Bool) ch opR exits splitStore D := by
    rw [hk]
    exact (obs_vis_pending_iff (A := D) (f := QR.lo) _ _ _).mpr rfl
  obtain ⟨⟨r', w'⟩, ho', hr, hw⟩ := H _ hm
  have hw' : w' = 1 := by
    simp only [FreeMonoid.toList_one, List.forall₂_nil_left_iff] at hw
    exact FreeMonoid.ext_iff.mpr (by simpa using hw)
  subst hw'
  cases r' with
  | ok v => exact hr.elim
  | error c' =>
    rw [hk'] at ho'
    have := (obs_vis_pending_iff (A := D) (f := QR.hi) _ _ c').mp ho'
    subst this
    have h3 : (Value.pair (.inr .unit) (.inl .unit) : Value (RAtom Unit QR)) = .pair (.inl .unit) (.inr .unit) :=
      hr.2
    cases h3

theorem allInl_matches : ∀ i : Fin ((entryIns (N 10) UU regs).map Prod.fst).length,
    (encEnv (BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := UU) (fun i => i.elim0) (Sum.inl PUnit.unit))
      (Sum.inl PUnit.unit) : BoundEnv (CVal Unit QR) (regsβ (entryIns (N 10) UU regs))) i.val).map ULift.up =
      allInl ((entryIns (N 10) UU regs).map Prod.fst)[i] := by
  intro i
  fin_cases i
  · simp [encEnv]; rfl
  · simp [encEnv]; rfl

theorem split_matches : ∀ i : Fin ((entryIns (N 10) UU regs).map Prod.fst).length,
    (encEnv (BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := UU) (fun i => i.elim0) (Sum.inr PUnit.unit))
      (Sum.inl PUnit.unit) : BoundEnv (CVal Unit QR) (regsβ (entryIns (N 10) UU regs))) i.val).map ULift.up =
      splitStore ((entryIns (N 10) UU regs).map Prod.fst)[i] := by
  intro i
  fin_cases i
  · simp [encEnv, splitStore, upd]; rfl
  · simp [encEnv, splitStore, upd]; rfl

/-- **`hi ≤ lo` is refuted categorically**: the compiled `hiR` is not below
the compiled `loR` in ordered compiled validity. -/
theorem hi_lo_not_ordered
    {gP : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile loR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile hiR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accP : compile loR exits (fun i => (ins.map Prod.fst)[i]) = some gP)
    (accQ : compile hiR exits (fun i => (ins.map Prod.fst)[i]) = some gQ) :
    ¬ OrderedRegionValidity (false : Bool) (labelRel le)
      (hiS'.compiled_hasType' (ptys := ptys) rfl hi_typed' accQ)
      (loS'.compiled_hasType' (ptys := ptys) rfl lo_typed' accP) :=
  SilentExitSource.not_orderedRegionValidity_of_not_obsLe qr_visible' le_refl' le_trans' le_sig' hiS' loS' UU rfl rfl
    hi_typed' lo_typed' accQ accP _ _ (fun _ _ => none) _ allInl allInl_matches (not_hi_obs_le_lo' _ PE)

/-- **The wrong operand is refuted categorically**: the compiled `opR` is
not below the compiled `hiR`, although `lo ≤ hi`. -/
theorem op_hi_not_ordered
    {gO : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile opR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile hiR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accO : compile opR exits (fun i => (ins.map Prod.fst)[i]) = some gO)
    (accQ : compile hiR exits (fun i => (ins.map Prod.fst)[i]) = some gQ) :
    ¬ OrderedRegionValidity (false : Bool) (labelRel le)
      (opS.compiled_hasType' (ptys := ptys) rfl op_typed accO)
      (hiS'.compiled_hasType' (ptys := ptys) rfl hi_typed' accQ) :=
  SilentExitSource.not_orderedRegionValidity_of_not_obsLe qr_visible' le_refl' le_trans' le_sig' opS hiS' UU rfl rfl
    op_typed hi_typed' accO accQ _ _ (fun _ _ => none) _ splitStore split_matches (not_op_obs_le_hi _ PE)

end Silmaril.Isotope.Bridge.NamedFlat.RefineExample
