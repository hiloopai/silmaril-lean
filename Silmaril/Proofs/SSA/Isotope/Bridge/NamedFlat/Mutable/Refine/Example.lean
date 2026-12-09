module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentExit.Thms
public import Silmaril.Semantics.ITree.Signature.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Next.Thms

/-! # Proofs: ordered request labels with carried state -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.RefineExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- **The native judgment accepts `lo ⊑ hi`.** -/
theorem lo_refines_hi : RTLRefines le loR hiR = true := by decide

/-- **The reverse fails.** -/
theorem not_hi_refines_lo : RTLRefines le hiR loR = false := by decide

/-- **A changed register operand is rejected**, even with the lower label. -/
theorem op_not_refines_hi : RTLRefines le opR hiR = false := by decide

theorem le_sig : LabelSig (α := Unit) le := fun _ _ _ => ⟨rfl, rfl⟩

theorem qr_visible : ∀ f : QR, ¬ IsPure false f := fun f hf => by
  cases f <;> exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

theorem lo_oneRequest : loR.oneRequestBlocks = true := by decide

open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (encodeValue)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CCall CEvent Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive obs_vis_pending_iff)
open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis vis_bind iterate_fixpoint)
open LambdaSSA.Semantics.Interaction (Event liftPrim mapTree mapTransfer request)

/-- **Actual observations are ordered**, for every choice, store and packed
exit type. -/
theorem lo_obs_le_hi (ch : Choice Unit QR) (store : Reg → Value (ULift.{1} (RAtom Unit QR))) (D : Ty Unit) :
    ObsLe le (choiceObs (false : Bool) ch loR exits store D) (choiceObs (false : Bool) ch hiR exits store D) :=
  RTLRefines.choiceObs_le qr_visible le_sig lo_refines_hi lo_oneRequest rfl ch exits store D

abbrev V1 := Value (ULift.{1} (RAtom Unit QR))

noncomputable abbrev M (ch : Choice Unit QR) :=
  treeModel (liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch))

theorem call_eq (ch : Choice Unit QR) (f : QR) (x : V1) :
    liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch) f x =
      vis (Event.call f (x.map ULift.down)) (fun y => pure (y.map ULift.up)) := by
  simp only [liftPrim, choicePrimitive, qr_visible, ↓reduceIte, request, mapTree,
    Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  congr 1
  funext r
  exact Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

theorem mapTree_vis'.{u, v} {A : Type u} {B : Type v} (a : A → B) {R : Type} (e : Event QR (RAtom Unit QR) R)
    (k : R → Tree (Event QR (RAtom Unit QR)) A) :
    mapTree a (vis e k) = vis e fun r => mapTree a (k r) := by
  simp only [mapTree, Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  rfl

/-- **The first request of each table** is its own label on `(p, a)`. -/
theorem choiceObs_first (ch : Choice Unit QR) (f : QR) (store : Reg → V1) (D : Ty Unit) :
    ∃ k, choiceObs (false : Bool) ch (table f (N 10) (N 7)) exits store D =
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs D
        (vis (Event.call f ((Value.pair (store (N 10)) (store (N 7))).map ULift.down)) k) := by
  have h : (table f (N 10) (N 7)).blocks.lookup (N 0) = some (blockA f (N 10) (N 7)) := rfl
  unfold choiceObs choiceRun
  rw [show CFG.Cyclic.run (M ch) (table f (N 10) (N 7)) store =
      iter (CFG.Cyclic.step (M ch) (table f (N 10) (N 7)).blocks) (N 0, store (N 10), store) by
    simp [CFG.Cyclic.run, table, CFG.Body.exec, CFG.Term.exec, Val.eval, treeModel],
    congrFun (iterate_fixpoint _) _]
  simp only [CFG.Cyclic.step, h, blockA, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind,
    mapTree_vis']
  simp [upd]
  exact ⟨_, rfl⟩

/-- **The reverse order fails on actual observations.** From `p = a = inl ()`,
`hiR` can stop pending on `hi((inl (), inl ()))`; every pending stop of `loR`
at that point is on `lo`, and `hi ≤ lo` fails. -/
theorem not_hi_obs_le_lo (ch : Choice Unit QR) (D : Ty Unit) :
    ¬ ObsLe le (choiceObs (false : Bool) ch hiR exits (fun _ => .inl .unit) D)
      (choiceObs (false : Bool) ch loR exits (fun _ => .inl .unit) D) := by
  intro H
  obtain ⟨k, hk⟩ := choiceObs_first ch .hi (fun _ => .inl .unit) D
  obtain ⟨k', hk'⟩ := choiceObs_first ch .lo (fun _ => .inl .unit) D
  have e : (Value.pair (.inl .unit : V1) (.inl .unit)).map ULift.down =
      encodeValue _ (.product UU UU) ((Sum.inl PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QR (.product UU UU)) := rfl
  rw [e] at hk hk'
  have hm : ((.error ⟨QR.hi, ((Sum.inl PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QR (.product UU UU))⟩, 1) :
      Except (CCall Unit QR) (CVal Unit QR D) × FreeMonoid (CEvent Unit QR)) ∈
      choiceObs (false : Bool) ch hiR exits (fun _ => .inl .unit) D := by
    rw [hk]
    exact (obs_vis_pending_iff (A := D) (f := QR.hi) _ _ _).mpr rfl
  obtain ⟨⟨r', w'⟩, ho', hr, hw⟩ := H _ hm
  have hw' : w' = 1 := by
    simp only [FreeMonoid.toList_one, List.forall₂_nil_left_iff] at hw
    exact FreeMonoid.ext_iff.mpr (by simpa using hw)
  subst hw'
  cases r' with
  | ok v => exact hr.elim
  | error c' =>
    rw [hk'] at ho'
    have := (obs_vis_pending_iff (A := D) (f := QR.lo) _ _ c').mp ho'
    subst this
    exact absurd hr.1 (by decide)

/-! ## Ordered compiled categorical validity -/

open Morphism.SSAIter (OrderedRegionValidity)

/-- `loR` in the fragment of #8357, with no silent rows. -/
def loS : SilentExitSource Reg Reg QR loR regs (N 10) (fun _ => 0) (fun _ => false) where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  hE := by decide
  entryLabel := N 0
  entryBlock := blockA .lo (N 10) (N 7)
  hentry := rfl
  hlookup := rfl
  hentryE := by decide

def hiS : SilentExitSource Reg Reg QR hiR regs (N 10) (fun _ => 0) (fun _ => false) where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  hE := by decide
  entryLabel := N 0
  entryBlock := blockA .hi (N 10) (N 7)
  hentry := rfl
  hlookup := rfl
  hentryE := by decide

theorem lo_typed : argsTypedD loR exits regs ptys exitD (fun _ => none) = true := by decide
theorem hi_typed : argsTypedD hiR exits regs ptys exitD (fun _ => none) = true := by decide

theorem loR_accepted :
    (compile loR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by decide
theorem hiR_accepted :
    (compile hiR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by decide

/-- **Ordered compiled categorical validity of `loR ⊑ hiR`**, at the
compilations' derived region typings. -/
theorem lo_hi_ordered
    {gP : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile loR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile hiR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accP : compile loR exits (fun i => (ins.map Prod.fst)[i]) = some gP)
    (accQ : compile hiR exits (fun i => (ins.map Prod.fst)[i]) = some gQ) :
    OrderedRegionValidity (false : Bool) (labelRel le)
      (loS.compiled_hasType' (ptys := ptys) rfl lo_typed accP) (hiS.compiled_hasType' (ptys := ptys) rfl hi_typed accQ) :=
  RTLRefines.orderedRegionValidity le_sig lo_refines_hi accP accQ _ _

end Silmaril.Isotope.Bridge.NamedFlat.RefineExample
