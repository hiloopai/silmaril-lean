module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Paired.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Paired.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Extract.Example.Thms
public import Silmaril.Semantics.ITree.Signature.Thms

/-! # Proofs: a refinement that the literal lockstep check rejects -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.RefineExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive encEnv)
open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis vis_bind iterate_fixpoint)
open LambdaSSA.Semantics.Interaction (Event liftPrim mapTree mapTransfer request)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)
local notation "PE" => packedExitType (List.ofFn exitD)

/-- **The lockstep check rejects `fwdR ⊑ hiR`**, and even `fwdR ⊑ loR`. -/
theorem fwd_not_lockstep : RTLRefines le fwdR hiR = false ∧ RTLRefines le fwdR loR = false := by decide

/-- The paired table reads as `loR` and `hiR`. -/
theorem pairR_lo : pairR.mapOp LePair.lo = loR := rfl
theorem pairR_hi : pairR.mapOp LePair.hi = hiR := rfl

def fwdS : SilentExitSource Reg Reg QR fwdR regs (N 10) (fun _ => 0) (fun _ => false) where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  hE := by decide
  entryLabel := N 4
  entryBlock := fwdBlockA
  hentry := rfl
  hlookup := rfl
  hentryE := by decide

theorem fwd_typed : argsTypedD fwdR exits regs ptys exitD (fun _ => none) = true := by decide

theorem fwdR_accepted :
    (compile fwdR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by decide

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

/-- The actual mutable run from a pending transfer, with numbered exits. -/
noncomputable def resume (ch : Choice Unit QR) (graph : CFG Reg Reg QR) (t : CFG.Cyclic.Transfer Reg Reg V1) :=
  iter (CFG.Cyclic.step (M ch) graph.blocks) t >>= fun t => pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs t))

/-- **The common two-request tree**: `lo((p, a))`, then `q((p, reply))`,
then exit `X` with the second reply. -/
noncomputable def twoReq (v a : V1) :
    Tree (Event QR (RAtom Unit QR)) (LambdaSSA.Semantics.Interaction.Transfer (ULift.{1} (RAtom Unit QR))) :=
  vis (Event.call .lo ((Value.pair v a).map ULift.down)) fun y =>
    vis (Event.call .q ((Value.pair v (y.map ULift.up)).map ULift.down)) fun w =>
      pure (treeExitNumber exits (N 9, w.map ULift.up))

/-- Row `B` at any label: one request, then exit `X`. -/
theorem resume_B (ch : Choice Unit QR) (graph : CFG Reg Reg QR) (lb : Reg)
    (h : graph.blocks.lookup lb = some blockB) (hX : graph.blocks.lookup (N 9) = none) (σ : Reg → V1) (v : V1) :
    resume ch graph (lb, v, σ) = vis (Event.call .q ((Value.pair v (σ (N 7))).map ULift.down))
      (fun w => pure (treeExitNumber exits (N 9, w.map ULift.up))) := by
  unfold resume
  rw [congrFun (iterate_fixpoint _) _]
  simp only [CFG.Cyclic.step, h, blockB, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind]
  congr 1
  funext w
  simp only [pure_bind, CFG.Term.exec, Val.eval, Sum.elim_inr]
  rw [congrFun (iterate_fixpoint _) _]
  simp [CFG.Cyclic.step, hX, upd]
  rfl

/-- Row `A` of `loR`: the request, then the write and the jump to `B`. -/
theorem step_loA (ch : Choice Unit QR) (σ : Reg → V1) (v : V1) :
    CFG.Cyclic.step (M ch) loR.blocks (N 0, v, σ) =
      vis (Event.call .lo ((Value.pair v (σ (N 7))).map ULift.down)) fun y =>
        pure (.inr (N 2, v, upd (upd (upd σ (N 10) v) (N 1) (y.map ULift.up)) (N 7) (y.map ULift.up))) := by
  have h : loR.blocks.lookup (N 0) = some (blockA .lo (N 10) (N 7)) := rfl
  simp [CFG.Cyclic.step, h, blockA, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval, treeModel, call_eq, upd]
  rw [map_eq_bind_pure_comp, vis_bind]
  congr 1
  funext r
  rw [pure_bind]
  rfl

/-- Row `A` of `fwdR`: the request, the forwarding, the write, the jump. -/
theorem step_fwdA (ch : Choice Unit QR) (σ : Reg → V1) (v : V1) :
    CFG.Cyclic.step (M ch) fwdR.blocks (N 4, v, σ) =
      vis (Event.call .lo ((Value.pair v (σ (N 7))).map ULift.down)) fun y =>
        pure (.inr (N 5, v, upd (upd (upd (upd σ (N 10) v) (N 1) (y.map ULift.up)) (N 12) (y.map ULift.up)) (N 7)
          (y.map ULift.up))) := by
  have h : fwdR.blocks.lookup (N 4) = some fwdBlockA := rfl
  simp [CFG.Cyclic.step, h, fwdBlockA, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval, treeModel, call_eq, upd]
  rw [map_eq_bind_pure_comp, vis_bind]
  congr 1
  funext r
  rw [pure_bind]
  rfl

theorem resume_loR (ch : Choice Unit QR) (σ : Reg → V1) (v : V1) :
    resume ch loR (N 0, v, σ) = twoReq v (σ (N 7)) := by
  unfold resume
  rw [congrFun (iterate_fixpoint _) _, step_loA]
  simp only [vis_bind]
  unfold twoReq
  congr 1
  funext y
  rw [pure_bind, Sum.elim_inr]
  have := resume_B ch loR (N 2) rfl rfl
    (upd (upd (upd σ (N 10) v) (N 1) (y.map ULift.up)) (N 7) (y.map ULift.up)) v
  unfold resume at this
  rw [this]
  simp [upd]

theorem resume_fwdR (ch : Choice Unit QR) (σ : Reg → V1) (v : V1) :
    resume ch fwdR (N 4, v, σ) = twoReq v (σ (N 7)) := by
  unfold resume
  rw [congrFun (iterate_fixpoint _) _, step_fwdA]
  simp only [vis_bind]
  unfold twoReq
  congr 1
  funext y
  rw [pure_bind, Sum.elim_inr]
  have := resume_B ch fwdR (N 5) rfl rfl
    (upd (upd (upd (upd σ (N 10) v) (N 1) (y.map ULift.up)) (N 12) (y.map ULift.up)) (N 7) (y.map ULift.up)) v
  unfold resume at this
  rw [this]
  simp [upd]

theorem choiceRun_resume (ch : Choice Unit QR) (graph : CFG Reg Reg QR) (L : Reg)
    (hentry : graph.entry = .term (.br L (.var (N 10)))) (store : Reg → V1) :
    choiceRun (false : Bool) ch graph exits store = mapTree (mapTransfer ULift.down) (resume ch graph (L, store (N 10), store)) := by
  unfold choiceRun resume
  rw [show CFG.Cyclic.run (M ch) graph store =
      iter (CFG.Cyclic.step (M ch) graph.blocks) (L, store (N 10), store) by
    simp [CFG.Cyclic.run, hentry, CFG.Body.exec, CFG.Term.exec, Val.eval, treeModel]]

/-- **`fwdR` and `loR` have equal actual observations** from any two stores
that agree on the inputs `p` and `a`. -/
theorem choiceObs_fwd_lo (ch : Choice Unit QR) (store store' : Reg → V1) (hp : store (N 10) = store' (N 10))
    (ha : store (N 7) = store' (N 7)) (D : Ty Unit) :
    choiceObs (false : Bool) ch fwdR exits store D = choiceObs (false : Bool) ch loR exits store' D := by
  unfold choiceObs
  rw [choiceRun_resume ch fwdR (N 4) rfl, choiceRun_resume ch loR (N 0) rfl, resume_fwdR, resume_loR, hp, ha]

open Morphism.SSAIter (OrderedRegionValidity)
open LambdaSSA.Acyclic.FlatLetCase (RepairedRegionValidity)

/-- **`fwdR` is compiled-valid against `loR`**, by the existing equality
converse. -/
theorem fwd_lo_valid
    {gP : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile fwdR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {gL : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile loR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accP : compile fwdR exits (fun i => (ins.map Prod.fst)[i]) = some gP)
    (accL : compile loR exits (fun i => (ins.map Prod.fst)[i]) = some gL) :
    RepairedRegionValidity (false : Bool) (fwdS.compiled_hasType' (ptys := ptys) rfl fwd_typed accP)
      (loS'.compiled_hasType' (ptys := ptys) rfl lo_typed' accL) := by
  refine (SilentExitSource.compiledRegionValidity_iff_choiceObs qr_visible' fwdS loS' (by decide) (by decide)
    (by decide) UU rfl rfl _ _ fwd_typed lo_typed' accP accL _ _).mpr ?_
  intro ch _ ρ store store' hs hs'
  exact choiceObs_fwd_lo ch store store' ((hs ⟨0, by decide⟩).symm.trans (hs' ⟨0, by decide⟩))
    ((hs ⟨1, by decide⟩).symm.trans (hs' ⟨1, by decide⟩)) _

/-- **`fwdR ⊑ hiR` in ordered compiled validity**, through the paired table
`pairR`, although the lockstep check rejects it. -/
theorem fwd_hi_ordered
    {gP : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile fwdR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {gL : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile loR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile hiR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accP : compile fwdR exits (fun i => (ins.map Prod.fst)[i]) = some gP)
    (accL : compile loR exits (fun i => (ins.map Prod.fst)[i]) = some gL)
    (accQ : compile hiR exits (fun i => (ins.map Prod.fst)[i]) = some gQ) :
    OrderedRegionValidity (false : Bool) (labelRel le)
      (fwdS.compiled_hasType' (ptys := ptys) rfl fwd_typed accP)
      (hiS'.compiled_hasType' (ptys := ptys) rfl hi_typed' accQ) :=
  @orderedRegionValidity_of_pairedTable' Unit QR Bool _ _ false le Reg Reg _ _ le_sig' fwdR hiR pairR exits _ _
    gP gQ gL gQ accL accQ _ _ _ _ _ _ (fwd_lo_valid accP accL)
    (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ _ _ _ _; rfl)

theorem allInl_matches' : ∀ i : Fin ((entryIns (N 10) UU regs).map Prod.fst).length,
    (encEnv (BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := UU) (fun i => i.elim0) (Sum.inl PUnit.unit))
      (Sum.inl PUnit.unit) : BoundEnv (CVal Unit QR) (regsβ (entryIns (N 10) UU regs))) i.val).map ULift.up =
      allInl ((entryIns (N 10) UU regs).map Prod.fst)[i] := by
  intro i
  fin_cases i
  · simp [encEnv]; rfl
  · simp [encEnv]; rfl

/-- **The reverse is refuted categorically.** -/
theorem hi_fwd_not_ordered
    {gP : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile fwdR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile hiR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accP : compile fwdR exits (fun i => (ins.map Prod.fst)[i]) = some gP)
    (accQ : compile hiR exits (fun i => (ins.map Prod.fst)[i]) = some gQ) :
    ¬ OrderedRegionValidity (false : Bool) (labelRel le)
      (hiS'.compiled_hasType' (ptys := ptys) rfl hi_typed' accQ)
      (fwdS.compiled_hasType' (ptys := ptys) rfl fwd_typed accP) := by
  refine SilentExitSource.not_orderedRegionValidity_of_not_obsLe qr_visible' le_refl'' le_trans'' le_sig' hiS' fwdS
    UU rfl rfl hi_typed' fwd_typed accQ accP _ _ (fun _ _ => none) _ allInl allInl_matches' ?_
  rw [choiceObs_fwd_lo _ allInl allInl rfl rfl]
  exact not_hi_obs_le_lo' _ PE

end Silmaril.Isotope.Bridge.NamedFlat.RefineExample
