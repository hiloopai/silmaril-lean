module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Reify.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Reify.Thms
public import Silmaril.Semantics.ITree.Signature.Thms

/-! # Proofs: a reified witness for a refinement that lockstep rejects -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.ReifyExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- **The lockstep check rejects `twoR ⊑ loopR`.** -/
theorem two_loop_not_lockstep : RTLRefines le twoR loopR = false := by decide



theorem lo_typed : argsTypedD loR exits [] ptys exitD ann = true := by decide

theorem lo_accepted :
    (compile loR exits (fun i : Fin ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst).length =>
      ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst)[i])).isSome = true := by decide


theorem hi_typed : argsTypedD hiR exits [] ptys exitD ann = true := by decide

theorem hi_accepted : (compile hiR exits (fun i : Fin ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst).length =>
      ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst)[i])).isSome = true := by decide


theorem two_typed : argsTypedD twoR exits [] ptys exitD ann = true := by decide

theorem two_accepted : (compile twoR exits (fun i : Fin ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst).length =>
      ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst)[i])).isSome = true := by decide


theorem loop_typed : argsTypedD loopR exits [] ptys exitD ann = true := by decide

theorem loop_accepted : (compile loopR exits (fun i : Fin ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst).length =>
      ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst)[i])).isSome = true := by decide

/-! ## Actual trees -/

open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (encodeValue)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RTree RAtom choicePrimitive obs)
open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis vis_bind iterate_fixpoint)
open LambdaSSA.Semantics.Interaction (Event liftPrim mapTree mapTransfer request)

theorem ql_visible : ∀ f : QL, ¬ IsPure false f := fun f hf => by
  cases f <;> exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

abbrev W := _root_.Silmaril.Isotope.Value (ULift.{1} (RAtom Unit QL))

noncomputable abbrev Mo (ch : Choice Unit QL) :=
  treeModel (liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch))

theorem call_eq (ch : Choice Unit QL) (f : QL) (x : W) :
    liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch) f x =
      vis (Event.call f (x.map ULift.down)) (fun y => pure (y.map ULift.up)) := by
  simp only [liftPrim, choicePrimitive, ql_visible, ↓reduceIte, request, mapTree,
    Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  congr 1
  funext r
  exact Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

theorem mapTree_vis.{u, v} {A : Type u} {B : Type v} (a : A → B) {R : Type} (e : Event QL (RAtom Unit QL) R)
    (k : R → Tree (Event QL (RAtom Unit QL)) A) :
    mapTree a (vis e k) = vis e fun r => mapTree a (k r) := by
  simp only [mapTree, Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  rfl

theorem map_down_up (y : _root_.Silmaril.Isotope.Value (RAtom Unit QL)) : (y.map ULift.up.{1}).map ULift.down = y := by
  induction y <;> simp_all [_root_.Silmaril.Isotope.Value.map]

theorem choiceObs_two (ch : Choice Unit QL) (store : Reg → W) (hv : store (N 10) = .unit) (D : Ty Unit) :
    choiceObs (false : Bool) ch twoR exits store D = obs D (twoTree .lo 0) := by
  have h0 : twoR.blocks.lookup (N 0) = some ⟨N 10, .let1 (N 1) (.app .lo (.var (N 10))) (.term (.br (N 2) (.var (N 10))))⟩ := rfl
  have h2 : twoR.blocks.lookup (N 2) = some ⟨N 10, .let1 (N 3) (.app .lo (.var (N 10))) (.term (.br (N 9) (.var (N 3))))⟩ := rfl
  have hX : twoR.blocks.lookup (N 9) = none := rfl
  unfold choiceObs choiceRun
  rw [show CFG.Cyclic.run (Mo ch) twoR store = iter (CFG.Cyclic.step (Mo ch) twoR.blocks) (N 0, store (N 10), store) by
    simp [CFG.Cyclic.run, twoR, CFG.Body.exec, CFG.Term.exec, Val.eval, treeModel],
    congrFun (iterate_fixpoint _) _]
  simp only [CFG.Cyclic.step, h0, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, mapTree_vis]
  simp only [upd, ↓reduceIte, hv]
  unfold twoTree
  congr 2
  funext r
  simp only [pure_bind, CFG.Term.exec, Val.eval, Sum.elim_inr]
  rw [congrFun (iterate_fixpoint _) _]
  simp only [CFG.Cyclic.step, h2, CFG.Body.exec, Op.eval, Val.eval, call_eq, vis_bind, mapTree_vis]
  congr 1
  funext w
  simp only [pure_bind, CFG.Term.exec, Val.eval, Sum.elim_inr]
  rw [congrFun (iterate_fixpoint _) _]
  simp [CFG.Cyclic.step, hX, upd]
  simp only [mapTree]
  erw [Silmaril.Elgot.ITree.Signature.Hom.tree_ret]
  simp only [treeExitNumber, treeNumber, SSA.LambdaRTL.obs]
  simp
  rw [show (Elgot.ITree.ret _ : Tree (Event QL (RAtom Unit QL)) _) = pure _ from rfl, map_pure]
  simp [mapTransfer, map_down_up, packedExitValue]

theorem choiceObs_loop (ch : Choice Unit QL) (store : Reg → W) (D : Ty Unit) :
    choiceObs (false : Bool) ch loopR exits store D = obs D (twoTree .hi 0) := by
  have hE : loopR.blocks.lookup (N 4) = some loopE := rfl
  have hC : loopR.blocks.lookup (N 6) = some loopC := rfl
  have hD : loopR.blocks.lookup (N 11) = some loopD := rfl
  have hX : loopR.blocks.lookup (N 9) = none := rfl
  unfold choiceObs choiceRun
  rw [show CFG.Cyclic.run (Mo ch) loopR store = iter (CFG.Cyclic.step (Mo ch) loopR.blocks) (N 4, store (N 10), store) by
    simp [CFG.Cyclic.run, loopR, CFG.Body.exec, CFG.Term.exec, Val.eval, treeModel],
    congrFun (iterate_fixpoint _) _]
  simp only [CFG.Cyclic.step, hE, loopE, CFG.Body.exec, Op.eval, Val.eval, CFG.Term.exec, pure_bind, Sum.elim_inr]
  rw [congrFun (iterate_fixpoint _) _]
  simp only [CFG.Cyclic.step, hC, loopC, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, mapTree_vis]
  unfold twoTree
  congr 2
  funext r
  simp only [pure_bind, CFG.Term.exec, Op.eval, Val.eval, upd, ↓reduceIte, ObserveExample.N, ULift.up.injEq,
    Nat.reduceEqDiff, Sum.elim_inr]
  rw [congrFun (iterate_fixpoint _) _]
  simp only [CFG.Cyclic.step, hD, loopD, CFG.Body.exec, Op.eval, Val.eval, CFG.Term.exec, pure_bind, Sum.elim_inr]
  rw [congrFun (iterate_fixpoint _) _]
  simp only [CFG.Cyclic.step, hC, loopC, CFG.Body.exec, Op.eval, Val.eval, call_eq, vis_bind, mapTree_vis]
  congr 1
  funext w
  simp only [pure_bind, CFG.Term.exec, Op.eval, Val.eval, upd, ↓reduceIte, ObserveExample.N, ULift.up.injEq,
    Nat.reduceEqDiff, Sum.elim_inr]
  rw [congrFun (iterate_fixpoint _) _]
  simp [CFG.Cyclic.step, hX]
  simp only [mapTree]
  erw [Silmaril.Elgot.ITree.Signature.Hom.tree_ret]
  simp only [treeExitNumber, treeNumber, SSA.LambdaRTL.obs]
  simp
  rw [show (Elgot.ITree.ret _ : Tree (Event QL (RAtom Unit QL)) _) = pure _ from rfl, map_pure]
  simp [mapTransfer, map_down_up, packedExitValue]

/-! ## The reified witness -/

open Morphism.SSAIter (OrderedRegionValidity)

theorem le_sig : LabelSig (α := Unit) le := fun _ _ _ => ⟨rfl, rfl⟩

/-- The projection fragment holds for the slot labels. -/
theorem two_hyps : ReifyHyps QL (false : Bool) exits exitD Ty.unit twoLab where
  hvis := ql_visible
  hlab := fun a b h => slot_code_injective' (by have := congrArg ULift.down h; simpa [twoLab] using this)
  hex := fun s k h => by
    have := congrArg ULift.down h
    obtain ⟨k, hk⟩ := k
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp [twoLab] at this
    omega
  hnd := by decide
  hP := .unit
  hD := fun _ => .coprod .unit .unit
  hsrc := fun _ => .unit
  htrg := fun _ => .coprod .unit .unit

/-- **The machine realizes `twoTree f`** at either reading. -/
theorem two_realizes (rd : LePair le → QL) (f : QL) (hf : rd loHi = f) : Realizes twoM rd (twoTree f) := by
  intro i
  subst hf
  fin_cases i
  · exact ⟨_, rfl, fun _ => rfl⟩
  · exact ⟨_, rfl, fun y => by cases y <;> rfl⟩
  · rfl
  · rfl

/-- **`twoR ⊑ loopR` in ordered compiled validity**, through the reified
witness, although the literal lockstep check rejects it. -/
theorem two_loop_ordered
    {gP : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile twoR).blocks.length exits.length
      ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile loopR).blocks.length exits.length
      ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst).length}
    (accP : compile twoR exits (fun i => ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst)[i]) = some gP)
    (accQ : compile loopR exits (fun i => ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst)[i]) = some gQ) :
    OrderedRegionValidity (false : Bool) (labelRel le) (twoS.compiled_hasType' (ptys := ptys) (P := Ty.unit) rfl two_typed accP)
      (loopS.compiled_hasType' (ptys := ptys) (P := Ty.unit) rfl loop_typed accQ) := by
  obtain ⟨gL, accL⟩ := Option.isSome_iff_exists.mp lo_accepted
  obtain ⟨gH, accH⟩ := Option.isSome_iff_exists.mp hi_accepted
  exact orderedRegionValidity_of_machine' le_sig twoM twoLab twoName two_hyps twoS loopS loS hiS (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl two_typed loop_typed lo_typed hi_typed accP accQ accL accH
    (two_realizes _ .lo rfl) (two_realizes _ .hi rfl) (fun ch store _ hv => choiceObs_two ch store hv _)
    (fun ch store _ _ => choiceObs_loop ch store _)

/-! ## The reverse is refuted -/

open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (encEnv)

theorem le_refl' : ∀ f : QL, le f f = true := fun f => by cases f <;> rfl
theorem le_trans' : ∀ f g h : QL, le f g = true → le g h = true → le f h = true := fun f g h => by
  cases f <;> cases g <;> cases h <;> decide

theorem vis_call_inj {f f' : QL} {x x' : _root_.Silmaril.Isotope.Value (RAtom Unit QL)}
    {k k' : _root_.Silmaril.Isotope.Value (RAtom Unit QL) → RTree Unit QL}
    (h : vis (Event.call f x) k = vis (Event.call f' x') k') : f = f' := by
  have h1 := congrArg (fun t : RTree Unit QL => t.observe 1) h
  change Part.some _ = Part.some _ at h1
  have h2 := Part.some_injective h1
  cases h2
  rfl

/-- `hi ≤ lo` fails at the first request. -/
theorem not_hi_lo (D : Ty Unit) : ¬ ObsLe le (obs D (twoTree .hi 0)) (obs D (twoTree .lo 0)) := fun H => by
  obtain ⟨g, k', hl, h'⟩ := obsLe_request' (α := Unit) (f := QL.hi) (a := (PUnit.unit : CVal Unit QL (instrSrc (τ := Ty Unit) QL.hi))) rfl H
  have := vis_call_inj h'
  subst this
  exact absurd hl (by decide)

/-- The unit store. -/
abbrev unitStore : Reg → W := fun _ => .unit

theorem unit_matches : ∀ i : Fin ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst).length,
    (encEnv (BoundEnv.snoc (A := Ty.unit) (fun i => i.elim0) PUnit.unit :
      BoundEnv (CVal Unit QL) (regsβ (entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))))) i.val).map ULift.up =
      unitStore ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst)[i] := by
  intro i
  fin_cases i
  simp [encEnv]
  rfl

/-- **`loopR ⊑ twoR` is refuted** in ordered compiled validity. -/
theorem loop_two_not_ordered
    {gP : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile twoR).blocks.length exits.length
      ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile loopR).blocks.length exits.length
      ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst).length}
    (accP : compile twoR exits (fun i => ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst)[i]) = some gP)
    (accQ : compile loopR exits (fun i => ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst)[i]) = some gQ) :
    ¬ OrderedRegionValidity (false : Bool) (labelRel le) (loopS.compiled_hasType' (ptys := ptys) (P := Ty.unit) rfl loop_typed accQ)
      (twoS.compiled_hasType' (ptys := ptys) (P := Ty.unit) rfl two_typed accP) :=
  SilentExitSource.not_orderedRegionValidity_of_not_obsLe ql_visible le_refl' le_trans' le_sig loopS twoS Ty.unit rfl rfl
    loop_typed two_typed accQ accP _ _ noChoice _ unitStore unit_matches
    (by rw [choiceObs_loop, choiceObs_two _ _ rfl]; exact not_hi_lo _)

end Silmaril.Isotope.Bridge.NamedFlat.ReifyExample
