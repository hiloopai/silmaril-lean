module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LivePerm.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LivePerm.Thms
public import Silmaril.Semantics.ITree.Signature.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Next.Thms

/-! # Proofs: attachment reverses the register support -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.LivePermExample

open Silmaril.SSA.LambdaRTL
open CFG.Cyclic.LiveOut (attach)
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- **The source's support is `a, b`.** -/
theorem perm_supp : (CFG.Cyclic.Versioning.registers permR).filter (fun reg => decide (reg ≠ N 10)) =
    regsS.map Prod.fst := by decide
theorem wrong_supp : (CFG.Cyclic.Versioning.registers wrongR).filter (fun reg => decide (reg ≠ N 10)) =
    regsS.map Prod.fst := by decide

/-- **The live-out table's support is `b, a`**: reversed. -/
theorem perm_suppA : (CFG.Cyclic.Versioning.registers (attach (liveNames fields) permR)).filter
    (fun reg => decide (reg ≠ N 10)) = regs.map Prod.fst := by decide

/-- So #8365's same-layout premise fails. -/
theorem perm_not_same_layout : (CFG.Cyclic.Versioning.registers permR).filter (fun reg => decide (reg ≠ N 10)) ≠
    regs.map Prod.fst := by decide

theorem regs_perm : regsS.Perm regs := List.Perm.swap _ _ _

/-- **The explicit permutation swaps the two compiler positions**: slot `0`
of the live-out layout (`b`) is slot `1` of the source layout, and back. -/
theorem perm_positions :
    (permIdx regs regsS (fun _ hx => regs_perm.mem_iff.mpr hx) ⟨0, by decide⟩).val = 1 ∧
      (permIdx regs regsS (fun _ hx => regs_perm.mem_iff.mpr hx) ⟨1, by decide⟩).val = 0 ∧
      (permIdx regsS regs (fun _ hx => regs_perm.mem_iff.mp hx) ⟨0, by decide⟩).val = 1 ∧
      (permIdx regsS regs (fun _ hx => regs_perm.mem_iff.mp hx) ⟨1, by decide⟩).val = 0 := by
  decide

def permL : LiveSilentSource Reg Reg QP permR regs (N 10) rank entryRows (liveNames fields) where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  hE := by decide
  entryLabel := N 6
  entryBlock := blockS0
  hentry := rfl
  hlookup := rfl
  hentryE := by decide

def wrongL : LiveSilentSource Reg Reg QP wrongR regs (N 10) rank entryRows (liveNames fields) where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  hE := by decide
  entryLabel := N 6
  entryBlock := wrongBlockS0
  hentry := rfl
  hlookup := rfl
  hentryE := by decide

/-- Both sources are typed in **their own** layout `a, b`. -/
theorem perm_typed : argsTypedD permR exits regsS ptys exitD (fun _ => none) = true := by decide
theorem wrong_typed : argsTypedD wrongR exits regsS ptys exitD (fun _ => none) = true := by decide
theorem perm_inv : liveInvD permR regsS ptys fields (fun _ => none) = true := by decide
theorem wrong_inv : liveInvD wrongR regsS ptys fields (fun _ => none) = true := by decide

/-- The live-out tables, typed in layout `b, a` by the transport. -/
theorem perm_attach_typed :
    argsTypedD (attach (liveNames fields) permR) exits regs ptys (liveD exits exitD fields) (fun _ => none) = true :=
  attach_typed_perm' permL.hparam permL.hregs perm_supp regs_perm (by decide) perm_typed perm_inv

/-- **The exit signature is the declared one**: `X` exposes `UU × (b, ())`,
`Y` exposes `UU × (a, ())`. -/
theorem liveD_eq : List.ofFn (liveD exits exitD fields) =
    [.product UU (.product UU .unit), .product UU (.product UU .unit)] := rfl

theorem permR_accepted : (compile (attach (liveNames fields) permR) exits
    (fun i : Fin ((entryIns (N 10) UU regs).map Prod.fst).length => ((entryIns (N 10) UU regs).map Prod.fst)[i])).isSome =
      true := by decide
theorem wrongR_accepted : (compile (attach (liveNames fields) wrongR) exits
    (fun i : Fin ((entryIns (N 10) UU regs).map Prod.fst).length => ((entryIns (N 10) UU regs).map Prod.fst)[i])).isSome =
      true := by decide

open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv encodeValue)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)
open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis iterate_fixpoint)
open LambdaSSA.Semantics.Interaction (Event liftPrim mapTree mapTransfer)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (choicePrimitive obs_pure_iff)

local notation "PL" => packedExitType (List.ofFn (liveD exits exitD fields))

theorem qp_visible : ∀ f : QP, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

/-- **The composed iff, with entry packets in the source layout `p, a, b`.** -/
theorem perm_wrong_iff
    {g : LambdaSSA.FiniteCFG QP (CFG.Cyclic.Versioning.compile (attach (liveNames fields) permR)).blocks.length
      exits.length (insA.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QP (CFG.Cyclic.Versioning.compile (attach (liveNames fields) wrongR)).blocks.length
      exits.length (insA.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) permR) exits (fun i => (insA.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) wrongR) exits (fun i => (insA.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ insA).toList g.erase (List.ofFn (liveD exits exitD fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ insA).toList g'.erase (List.ofFn (liveD exits exitD fields))) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QP) (regsβ insS),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QP)),
        StoreMatches insS ρ store → StoreMatches insS ρ store' →
        choiceObsLive false ch permR exits (liveNames fields) store PL =
          choiceObsLive false ch wrongR exits (liveNames fields) store' PL :=
  LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_permS qp_visible fields permL wrongL regs_perm regs_perm
    (by decide) (by decide) (by decide) UU rfl rfl _ _ perm_supp wrong_supp perm_typed wrong_typed perm_inv wrong_inv
    accepted accepted' hg hg'

abbrev V1 := Value (ULift.{1} (RAtom Unit QP))

noncomputable abbrev M (ch : Choice Unit QP) :=
  treeModel (liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch))

/-- The actual mutable run from a pending transfer, with numbered exits. -/
noncomputable def resume (ch : Choice Unit QP) (graph : CFG Reg Reg QP) (t : CFG.Cyclic.Transfer Reg Reg V1) :=
  iter (CFG.Cyclic.step (M ch) graph.blocks) t >>= fun t => pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs t))

theorem resume_silent (ch : Choice Unit QP) (graph : CFG Reg Reg QP) (t t' : CFG.Cyclic.Transfer Reg Reg V1)
    (h : CFG.Cyclic.step (M ch) graph.blocks t = pure (.inr t')) : resume ch graph t = resume ch graph t' := by
  unfold resume
  rw [congrFun (iterate_fixpoint _) t, h, pure_bind]
  rfl

theorem resume_exit (ch : Choice Unit QP) (graph : CFG Reg Reg QP) (t : CFG.Cyclic.Transfer Reg Reg V1)
    (h : graph.blocks.lookup t.1 = none) :
    resume ch graph t = pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs t)) := by
  unfold resume
  rw [congrFun (iterate_fixpoint _) t]
  simp [CFG.Cyclic.step, h]

theorem mapTree_pure'.{u, v} {A : Type u} {B : Type v} (a : A → B) (x : A) :
    mapTree a (pure x : Tree (Event QP (RAtom Unit QP)) A) = pure (a x) :=
  Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

theorem choiceRun_resume (ch : Choice Unit QP) (graph : CFG Reg Reg QP)
    (hentry : graph.entry = .term (.br (N 6) (.var (N 10)))) (store : Reg → V1) :
    choiceRun (false : Bool) ch graph exits store =
      mapTree (mapTransfer ULift.down) (resume ch graph (N 6, store (N 10), store)) := by
  unfold choiceRun resume
  rw [show CFG.Cyclic.run (M ch) graph store =
      iter (CFG.Cyclic.step (M ch) graph.blocks) (N 6, store (N 10), store) by
    simp [CFG.Cyclic.run, hentry, CFG.Body.exec, CFG.Term.exec, Val.eval, treeModel]]

theorem choiceObs_of_resume (ch : Choice Unit QP) (graph : CFG Reg Reg QP)
    (hentry : graph.entry = .term (.br (N 6) (.var (N 10)))) (store : Reg → V1) (D : Ty Unit)
    (t : LambdaSSA.Semantics.Interaction.Transfer (ULift.{1} (RAtom Unit QP)))
    (h : resume ch graph (N 6, store (N 10), store) = pure t) :
    choiceObs (false : Bool) ch graph exits store D =
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs D
        (pure (packedExitValue t.1 (t.2.map ULift.down)) : Tree (Event QP (RAtom Unit QP)) (Value (RAtom Unit QP))) := by
  unfold choiceObs
  rw [choiceRun_resume ch graph hentry, h, mapTree_pure', pure_bind]
  rfl

/-- The attached `S0` on `p = inr ()`: exit `X` with `(p, (b, ()))`. -/
theorem stepP_S0 (ch : Choice Unit QP) (σ : Reg → V1) :
    ∃ σ', CFG.Cyclic.step (M ch) (attach (liveNames fields) permR).blocks (N 6, .inr .unit, σ) =
      pure (.inr (N 9, .pair (.inr .unit) (.pair (σ (N 8)) .unit), σ')) := by
  have h : (attach (liveNames fields) permR).blocks.lookup (N 6) = some ⟨N 10, .term (.case (.val (.var (N 10)))
      (N 20) (.br (N 0) (.var (N 10))) (N 21) (.br (N 9) (.pair (.var (N 10)) (.pair (.var (N 8)) .unit))))⟩ := rfl
  exact ⟨_, by simp [CFG.Cyclic.step, h, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval, treeModel, upd]; rfl⟩

/-- The attached wrong `S0` on `p = inr ()`: `b` now holds the old `a`. -/
theorem stepW_S0 (ch : Choice Unit QP) (σ : Reg → V1) :
    ∃ σ', CFG.Cyclic.step (M ch) (attach (liveNames fields) wrongR).blocks (N 6, .inr .unit, σ) =
      pure (.inr (N 9, .pair (.inr .unit) (.pair (σ (N 7)) .unit), σ')) := by
  have h : (attach (liveNames fields) wrongR).blocks.lookup (N 6) = some ⟨N 10,
      .let1 (N 12) (.val (.pair (.var (N 7)) (.var (N 8)))) (.let2 (N 8) (N 7) (.val (.var (N 12)))
        (.term (.case (.val (.var (N 10))) (N 20) (.br (N 0) (.var (N 10))) (N 21)
          (.br (N 9) (.pair (.var (N 10)) (.pair (.var (N 8)) .unit))))))⟩ := rfl
  exact ⟨_, by simp [CFG.Cyclic.step, h, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval, treeModel, upd]; rfl⟩

/-- **Distinct returned values are distinct weak observations.** -/
theorem obs_pure_ne {A : Ty Unit} (v v' : CVal Unit QP A) (hne : v ≠ v') :
    LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs A
        (pure (encodeValue _ A v) : Tree (Event QP (RAtom Unit QP)) (Value (RAtom Unit QP))) ≠
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs A
        (pure (encodeValue _ A v') : Tree (Event QP (RAtom Unit QP)) (Value (RAtom Unit QP))) := fun h => hne (by
  have hm : ((.ok v, 1) : Except _ (CVal Unit QP A) × FreeMonoid _) ∈
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs A
        (pure (encodeValue _ A v) : Tree (Event QP (RAtom Unit QP)) (Value (RAtom Unit QP))) :=
    (obs_pure_iff v _).mpr rfl
  rw [h] at hm
  have := (obs_pure_iff v' _).mp hm
  simpa using this)

theorem PL_eq : PL = .coprod (.product UU (.product UU .unit)) (.coprod (.product UU (.product UU .unit)) .empty) :=
  rfl

/-- The entry argument `p = inr ()`, `a = inl ()` and `b = inr ()`. -/
abbrev storeE : Reg → V1 := upd (upd (fun _ => .inl .unit) (N 10) (.inr .unit)) (N 8) (.inr .unit)

/-- **The wrongly permuted register is observed at `X`.** From `p = inr ()`,
`a = inl ()`, `b = inr ()`, both runs leave through `X` without a request.
`permR` exposes `b = inr ()`, and `wrongR` exposes the swapped `b = inl ()`. -/
theorem choiceObsLive_perm_ne_wrong (ch : Choice Unit QP) :
    choiceObsLive (false : Bool) ch permR exits (liveNames fields) storeE PL ≠
      choiceObsLive (false : Bool) ch wrongR exits (liveNames fields) storeE PL := by
  rw [← choiceObs_attach', ← choiceObs_attach']
  obtain ⟨σ, hσ⟩ := stepP_S0 ch storeE
  obtain ⟨σ', hσ'⟩ := stepW_S0 ch storeE
  have hp : storeE (N 10) = .inr .unit := by simp [storeE, upd]
  rw [choiceObs_of_resume ch _ rfl storeE PL _ (by rw [hp, resume_silent ch _ _ _ hσ, resume_exit ch _ _ rfl]),
    choiceObs_of_resume ch _ rfl storeE PL _ (by rw [hp, resume_silent ch _ _ _ hσ', resume_exit ch _ _ rfl])]
  have e₁ : storeE (N 8) = .inr .unit := by simp [storeE, upd]
  have e₂ : storeE (N 7) = .inl .unit := by simp [storeE, upd]
  rw [e₁, e₂]
  exact obs_pure_ne (A := PL) (PL_eq ▸ Sum.inl (Sum.inr PUnit.unit, (Sum.inr PUnit.unit, PUnit.unit)))
    (PL_eq ▸ Sum.inl (Sum.inr PUnit.unit, (Sum.inl PUnit.unit, PUnit.unit)))
    (by simp [PL_eq]; intro h; cases h)

/-- **The wrongly permuted register is detected**: the pair is not
compiled-valid. -/
theorem perm_wrong_invalid
    {g : LambdaSSA.FiniteCFG QP (CFG.Cyclic.Versioning.compile (attach (liveNames fields) permR)).blocks.length
      exits.length (insA.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QP (CFG.Cyclic.Versioning.compile (attach (liveNames fields) wrongR)).blocks.length
      exits.length (insA.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) permR) exits (fun i => (insA.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) wrongR) exits (fun i => (insA.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ insA).toList g.erase (List.ofFn (liveD exits exitD fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ insA).toList g'.erase (List.ofFn (liveD exits exitD fields))) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' := by
  intro hv
  let ρ : BoundEnv (CVal Unit QP) (regsβ insS) :=
    BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := UU) (fun i => i.elim0)
      (Sum.inr PUnit.unit)) (Sum.inl PUnit.unit)) (Sum.inr PUnit.unit)
  have hs : StoreMatches insS ρ storeE := by
    intro i
    fin_cases i
    · simp [encEnv, ρ, storeE, upd]; rfl
    · simp [encEnv, ρ, storeE, upd]; rfl
    · simp [encEnv, ρ, storeE, upd]; rfl
  exact choiceObsLive_perm_ne_wrong (fun _ _ => none)
    ((perm_wrong_iff accepted accepted' hg hg').mp hv _ (fun f hf => (qp_visible f hf).elim) ρ storeE storeE hs hs)

/-- The compiled live-out tables are typed, so the invalidity is not vacuous. -/
theorem perm_wrong_typed
    {g : LambdaSSA.FiniteCFG QP (CFG.Cyclic.Versioning.compile (attach (liveNames fields) permR)).blocks.length
      exits.length (insA.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QP (CFG.Cyclic.Versioning.compile (attach (liveNames fields) wrongR)).blocks.length
      exits.length (insA.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) permR) exits (fun i => (insA.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) wrongR) exits (fun i => (insA.map Prod.fst)[i]) = some g') :
    LambdaSSA.Region.HasType (regsβ insA).toList g.erase (List.ofFn (liveD exits exitD fields)) ∧
      LambdaSSA.Region.HasType (regsβ insA).toList g'.erase (List.ofFn (liveD exits exitD fields)) :=
  ⟨SilentExitSource.compiled_hasType' permL.toAttach' (ptys := ptys) rfl perm_attach_typed accepted,
    SilentExitSource.compiled_hasType' wrongL.toAttach' (ptys := ptys) rfl
      (attach_typed_perm' wrongL.hparam wrongL.hregs wrong_supp regs_perm (by decide) wrong_typed wrong_inv)
      accepted'⟩

end Silmaril.Isotope.Bridge.NamedFlat.LivePermExample
