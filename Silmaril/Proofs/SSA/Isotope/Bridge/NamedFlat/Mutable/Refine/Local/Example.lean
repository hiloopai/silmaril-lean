module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Local.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Local.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Extract.Example.Thms
public import Silmaril.Semantics.ITree.Signature.Thms

/-! # Proofs: a repeated identical request with distinguishable replies -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.RefineExample.Repeat

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (encodeValue)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive obs)
open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis vis_bind iterate_fixpoint)
open LambdaSSA.Semantics.Interaction (Event liftPrim mapTree mapTransfer request)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)
local notation "PE" => packedExitType (List.ofFn exitD)

abbrev W := Value (ULift.{1} (RAtom Unit QR))

noncomputable abbrev Mo (ch : Choice Unit QR) :=
  treeModel (liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch))

theorem call_eq (ch : Choice Unit QR) (f : QR) (x : W) :
    liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch) f x =
      vis (Event.call f (x.map ULift.down)) (fun y => pure (y.map ULift.up)) := by
  simp only [liftPrim, choicePrimitive, qr_visible', ↓reduceIte, request, mapTree,
    Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  congr 1
  funext r
  exact Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

theorem mapTree_vis.{u, v} {A : Type u} {B : Type v} (a : A → B) {R : Type} (e : Event QR (RAtom Unit QR) R)
    (k : R → Tree (Event QR (RAtom Unit QR)) A) :
    mapTree a (vis e k) = vis e fun r => mapTree a (k r) := by
  simp only [mapTree, Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  rfl

theorem map_down_up (y : Value (RAtom Unit QR)) : (y.map ULift.up.{1}).map ULift.down = y := by
  induction y <;> simp_all [Value.map]

/-- The pick of the exited reply. -/
def pick (r : Reg) (y w : Value (RAtom Unit QR)) : Value (RAtom Unit QR) := if r = N 7 then y else w

/-- **The lowered tree of `repTable r`**: `q((p, p))` twice, then the packed
exit with the picked reply. -/
theorem choiceObs_rep (ch : Choice Unit QR) (r : Reg) (hr : r = N 7 ∨ r = N 3) (store : Reg → W) (D : Ty Unit) :
    choiceObs (false : Bool) ch (repTable r) exits store D =
      obs D (vis (Event.call QR.q ((Value.pair (store (N 10)) (store (N 10))).map ULift.down)) fun y =>
        vis (Event.call QR.q ((Value.pair (store (N 10)) (store (N 10))).map ULift.down)) fun w =>
          (pure (packedExitValue 0 (pick r y w)) : Tree (Event QR (RAtom Unit QR)) (Value (RAtom Unit QR)))) := by
  have h : (repTable r).blocks.lookup (N 0) = some (blockA .q (N 10) (N 10)) := rfl
  have h2 : (repTable r).blocks.lookup (N 2) = some (repBlockB r) := rfl
  have hX : (repTable r).blocks.lookup (N 9) = none := rfl
  unfold choiceObs choiceRun
  rw [show CFG.Cyclic.run (Mo ch) (repTable r) store =
      iter (CFG.Cyclic.step (Mo ch) (repTable r).blocks) (N 0, store (N 10), store) by
    simp [CFG.Cyclic.run, repTable, CFG.Body.exec, CFG.Term.exec, Val.eval, treeModel],
    congrFun (iterate_fixpoint _) _]
  simp only [CFG.Cyclic.step, h, blockA, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind,
    mapTree_vis]
  have hu : upd store (N 10) (store (N 10)) (N 10) = store (N 10) := by simp [upd]
  rw [hu]
  congr 2
  funext y
  simp only [pure_bind, CFG.Term.exec, Val.eval, Sum.elim_inr]
  rw [congrFun (iterate_fixpoint _) _]
  simp only [CFG.Cyclic.step, h2, repBlockB, CFG.Body.exec, Op.eval, Val.eval, call_eq, vis_bind,
    mapTree_vis]
  congr 1
  funext w
  simp only [pure_bind, CFG.Term.exec, Val.eval, Sum.elim_inr]
  rw [congrFun (iterate_fixpoint _) _]
  simp [CFG.Cyclic.step, hX, upd]
  simp only [mapTree]
  erw [Silmaril.Elgot.ITree.Signature.Hom.tree_ret]
  rcases hr with rfl | rfl
  all_goals simp only [pick, treeExitNumber, treeNumber, SSA.LambdaRTL.obs]
  all_goals simp
  all_goals rw [show (Elgot.ITree.ret _ : Tree (Event QR (RAtom Unit QR)) _) = pure _ from rfl, map_pure]
  all_goals simp [mapTransfer, map_down_up, packedExitValue]

/-- **Neither of `firstR`, `lastR` is observation-below the other**, from
`p = a = inl ()`. The replies `inl ()` to the first request and `inr ()` to
the second make the exits differ. -/
theorem not_obsLe_rep (ch : Choice Unit QR) {r r' : Reg} (hr : r = N 7 ∨ r = N 3) (hr' : r' = N 7 ∨ r' = N 3)
    (hne : r ≠ r') :
    ¬ ObsLe le (choiceObs (false : Bool) ch (repTable r) exits allInl PE)
      (choiceObs (false : Bool) ch (repTable r') exits allInl PE) := by
  intro H
  rw [choiceObs_rep ch r hr, choiceObs_rep ch r' hr'] at H
  have e : (Value.pair (allInl (N 10)) (allInl (N 10))).map ULift.down =
      encodeValue _ (instrSrc (τ := Ty Unit) QR.q)
        ((Sum.inl PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QR (.product UU UU)) := rfl
  rw [e] at H
  have H1 := obsLe_succ' le_sig' (le_refl'' QR.q) H (Sum.inl PUnit.unit : CVal Unit QR UU)
  have H2 := obsLe_succ' le_sig' (le_refl'' QR.q) H1 (Sum.inr PUnit.unit : CVal Unit QR UU)
  rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl
  · exact hne rfl
  · have := obsLe_exit' (α := Unit) (F := QR) (A := PE) (v := (Sum.inl (Sum.inl PUnit.unit) : CVal Unit QR PE)) rfl H2
    simp only [pick] at this
    cases Silmaril.Elgot.ITree.ret_inj.mp this
  · have := obsLe_exit' (α := Unit) (F := QR) (A := PE) (v := (Sum.inl (Sum.inr PUnit.unit) : CVal Unit QR PE)) rfl H2
    simp only [pick] at this
    cases Silmaril.Elgot.ITree.ret_inj.mp this
  · exact hne rfl

/-! ## Categorical refutation in both directions -/

open Morphism.SSAIter (OrderedRegionValidity)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (encEnv)

def firstS : SilentExitSource Reg Reg QR firstR regs (N 10) (fun _ => 0) (fun _ => false) where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  hE := by decide
  entryLabel := N 0
  entryBlock := blockA .q (N 10) (N 10)
  hentry := rfl
  hlookup := rfl
  hentryE := by decide

def lastS : SilentExitSource Reg Reg QR lastR regs (N 10) (fun _ => 0) (fun _ => false) where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  hE := by decide
  entryLabel := N 0
  entryBlock := blockA .q (N 10) (N 10)
  hentry := rfl
  hlookup := rfl
  hentryE := by decide

theorem first_typed : argsTypedD firstR exits regs ptys exitD (fun _ => none) = true := by decide
theorem last_typed : argsTypedD lastR exits regs ptys exitD (fun _ => none) = true := by decide

theorem firstR_accepted :
    (compile firstR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by decide
theorem lastR_accepted :
    (compile lastR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by decide

theorem allInl_matches : ∀ i : Fin ((entryIns (N 10) UU regs).map Prod.fst).length,
    (encEnv (BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := UU) (fun i => i.elim0) (Sum.inl PUnit.unit))
      (Sum.inl PUnit.unit) : BoundEnv (CVal Unit QR) (regsβ (entryIns (N 10) UU regs))) i.val).map ULift.up =
      allInl ((entryIns (N 10) UU regs).map Prod.fst)[i] := by
  intro i
  fin_cases i
  · simp [encEnv]; rfl
  · simp [encEnv]; rfl

/-- **`firstR` is not below `lastR`** in ordered compiled validity. -/
theorem first_last_not_ordered
    {gF : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile firstR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {gL : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile lastR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accF : compile firstR exits (fun i => (ins.map Prod.fst)[i]) = some gF)
    (accL : compile lastR exits (fun i => (ins.map Prod.fst)[i]) = some gL) :
    ¬ OrderedRegionValidity (false : Bool) (labelRel le)
      (firstS.compiled_hasType' (ptys := ptys) rfl first_typed accF)
      (lastS.compiled_hasType' (ptys := ptys) rfl last_typed accL) :=
  SilentExitSource.not_orderedRegionValidity_of_not_obsLe qr_visible' le_refl'' le_trans'' le_sig' firstS lastS UU
    rfl rfl first_typed last_typed accF accL _ _ (fun _ _ => none) _ allInl allInl_matches
    (not_obsLe_rep _ (.inl rfl) (.inr rfl) (by decide))

/-- **`lastR` is not below `firstR`** in ordered compiled validity. -/
theorem last_first_not_ordered
    {gF : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile firstR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {gL : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile lastR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accF : compile firstR exits (fun i => (ins.map Prod.fst)[i]) = some gF)
    (accL : compile lastR exits (fun i => (ins.map Prod.fst)[i]) = some gL) :
    ¬ OrderedRegionValidity (false : Bool) (labelRel le)
      (lastS.compiled_hasType' (ptys := ptys) rfl last_typed accL)
      (firstS.compiled_hasType' (ptys := ptys) rfl first_typed accF) :=
  SilentExitSource.not_orderedRegionValidity_of_not_obsLe qr_visible' le_refl'' le_trans'' le_sig' lastS firstS UU
    rfl rfl last_typed first_typed accL accF _ _ (fun _ _ => none) _ allInl allInl_matches
    (not_obsLe_rep _ (.inr rfl) (.inl rfl) (by decide))

end Silmaril.Isotope.Bridge.NamedFlat.RefineExample.Repeat
