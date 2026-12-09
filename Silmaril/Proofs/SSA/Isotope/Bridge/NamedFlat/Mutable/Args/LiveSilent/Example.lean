module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveSilent.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveSilent.Thms
public import Silmaril.Semantics.ITree.Signature.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Next.Thms

/-! # Proofs: a silent write before an immediate exit -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.LiveSilentExample

open Silmaril.SSA.LambdaRTL
open CFG.Cyclic.LiveOut (attach)
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

def writeL : LiveSilentSource Reg Reg QL writeR regs (N 10) rank entryRows (liveNames fields) where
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

def staleL : LiveSilentSource Reg Reg QL staleR regs (N 10) rank entryRows (liveNames fields) where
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

def writeS : SilentExitSource Reg Reg QL writeR regs (N 10) rank entryRows where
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

def staleS : SilentExitSource Reg Reg QL staleR regs (N 10) rank entryRows where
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

/-- **The same-layout premise** holds: the sources' own support is `a`. -/
theorem write_supp : (CFG.Cyclic.Versioning.registers writeR).filter (fun reg => decide (reg ≠ N 10)) =
    regs.map Prod.fst := by decide
theorem stale_supp : (CFG.Cyclic.Versioning.registers staleR).filter (fun reg => decide (reg ≠ N 10)) =
    regs.map Prod.fst := by decide

theorem write_typed : argsTypedD writeR exits regs ptys exitD (fun _ => none) = true := by decide
theorem stale_typed : argsTypedD staleR exits regs ptys exitD (fun _ => none) = true := by decide
theorem write_inv : liveInvD writeR regs ptys fields (fun _ => none) = true := by decide
theorem stale_inv : liveInvD staleR regs ptys fields (fun _ => none) = true := by decide

theorem writeR_accepted :
    (compile writeR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by
  decide
theorem staleR_accepted :
    (compile staleR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by
  decide
theorem writeL_accepted : (compile (attach (liveNames fields) writeR) exits
    (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by
  decide
theorem staleL_accepted : (compile (attach (liveNames fields) staleR) exits
    (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by
  decide

open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv encodeValue)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)
open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis vis_bind iterate_fixpoint)
open LambdaSSA.Semantics.Interaction (Event liftPrim mapTree mapTransfer request)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (choicePrimitive obs_pure_iff)

theorem ql_visible : ∀ f : QL, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

abbrev V1 := Value (ULift.{1} (RAtom Unit QL))

noncomputable abbrev M (ch : Choice Unit QL) :=
  treeModel (liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch))

theorem call_eq (ch : Choice Unit QL) (x : V1) :
    liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch) .q x =
      vis (Event.call .q (x.map ULift.down)) (fun y => pure (y.map ULift.up)) := by
  simp only [liftPrim, choicePrimitive, ql_visible, ↓reduceIte, request, mapTree,
    Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  congr 1
  funext r
  exact Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

/-- The actual mutable run from a pending transfer, with numbered exits. -/
noncomputable def resume (ch : Choice Unit QL) (graph : CFG Reg Reg QL) (t : CFG.Cyclic.Transfer Reg Reg V1) :=
  iter (CFG.Cyclic.step (M ch) graph.blocks) t >>= fun t => pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs t))

theorem resume_silent (ch : Choice Unit QL) (graph : CFG Reg Reg QL) (t t' : CFG.Cyclic.Transfer Reg Reg V1)
    (h : CFG.Cyclic.step (M ch) graph.blocks t = pure (.inr t')) : resume ch graph t = resume ch graph t' := by
  unfold resume
  rw [congrFun (iterate_fixpoint _) t, h, pure_bind]
  rfl

theorem resume_exit (ch : Choice Unit QL) (graph : CFG Reg Reg QL) (t : CFG.Cyclic.Transfer Reg Reg V1)
    (h : graph.blocks.lookup t.1 = none) :
    resume ch graph t = pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs t)) := by
  unfold resume
  rw [congrFun (iterate_fixpoint _) t]
  simp [CFG.Cyclic.step, h]

theorem choiceRun_resume (ch : Choice Unit QL) (graph : CFG Reg Reg QL)
    (hentry : graph.entry = .term (.br (N 6) (.var (N 10)))) (store : Reg → V1) :
    choiceRun (false : Bool) ch graph exits store =
      mapTree (mapTransfer ULift.down) (resume ch graph (N 6, store (N 10), store)) := by
  unfold choiceRun resume
  rw [show CFG.Cyclic.run (M ch) graph store =
      iter (CFG.Cyclic.step (M ch) graph.blocks) (N 6, store (N 10), store) by
    simp [CFG.Cyclic.run, hentry, CFG.Body.exec, CFG.Term.exec, Val.eval, treeModel]]

/-- `S0` on `p = inl ()` jumps to `A` and leaves `a` unchanged. -/
theorem step_S0_inl (ch : Choice Unit QL) (graph : CFG Reg Reg QL) (h : graph.blocks.lookup (N 6) = some blockS0)
    (σ : Reg → V1) :
    ∃ σ', CFG.Cyclic.step (M ch) graph.blocks (N 6, .inl .unit, σ) = pure (.inr (N 0, .inl .unit, σ')) ∧
      σ' (N 7) = σ (N 7) :=
  ⟨_, by simp [CFG.Cyclic.step, h, blockS0, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval, treeModel, upd]; rfl,
    by simp [upd]⟩

/-- `S0` on `p = inr ()` jumps to the silent `S1`. -/
theorem step_S0_inr (ch : Choice Unit QL) (graph : CFG Reg Reg QL) (h : graph.blocks.lookup (N 6) = some blockS0)
    (σ : Reg → V1) :
    ∃ σ', CFG.Cyclic.step (M ch) graph.blocks (N 6, .inr .unit, σ) = pure (.inr (N 5, .inr .unit, σ')) ∧
      σ' (N 7) = σ (N 7) :=
  ⟨_, by simp [CFG.Cyclic.step, h, blockS0, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval, treeModel, upd]; rfl,
    by simp [upd]⟩

/-- `S1` writes `a := p` and exits through `X` with `p`. -/
theorem step_S1 (ch : Choice Unit QL) (σ : Reg → V1) (v : V1) :
    CFG.Cyclic.step (M ch) writeR.blocks (N 5, v, σ) = pure (.inr (N 9, v, upd (upd σ (N 10) v) (N 7) v)) := by
  have h : writeR.blocks.lookup (N 5) = some blockS1 := rfl
  simp [CFG.Cyclic.step, h, blockS1, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval, upd]

/-- The stale `S1` exits through `X` with `p`, without the write. -/
theorem step_staleS1 (ch : Choice Unit QL) (σ : Reg → V1) (v : V1) :
    CFG.Cyclic.step (M ch) staleR.blocks (N 5, v, σ) = pure (.inr (N 9, v, upd σ (N 10) v)) := by
  have h : staleR.blocks.lookup (N 5) = some staleBlockS1 := rfl
  simp [CFG.Cyclic.step, h, staleBlockS1, CFG.Body.exec, CFG.Term.exec, Val.eval, upd]

/-- **The visible block `A`**: one request `q((p, a))`, then exit `Y` with
the reply. -/
theorem resume_A (ch : Choice Unit QL) (graph : CFG Reg Reg QL) (h : graph.blocks.lookup (N 0) = some blockA)
    (hY : graph.blocks.lookup (N 11) = none) (σ : Reg → V1) (v : V1) :
    resume ch graph (N 0, v, σ) = vis (Event.call .q ((Value.pair v (σ (N 7))).map ULift.down))
      (fun y => pure (treeExitNumber exits (N 11, y.map ULift.up))) := by
  unfold resume
  rw [congrFun (iterate_fixpoint _) _]
  simp only [CFG.Cyclic.step, h, blockA, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind]
  congr 1
  funext y
  simp only [pure_bind, CFG.Term.exec, Val.eval, Sum.elim_inr]
  rw [congrFun (iterate_fixpoint _) _]
  simp [CFG.Cyclic.step, hY]
  rfl

local notation "PE" => packedExitType (List.ofFn exitD)

/-- **With the store dropped, the silent write is unobservable**, for every
total choice and every pair of stores that agree on the inputs `p` and `a`.
On `p = inl ()` both runs make the same request from `A` (which reads the
unchanged `a`) and exit through `Y` with the reply. On `p = inr ()` both
leave through `X` with `p`, without a request. -/
theorem choiceObs_write_stale (ch : Choice Unit QL) (store store' : Reg → V1)
    (hpv : store (N 10) = .inl .unit ∨ store (N 10) = .inr .unit)
    (hp : store (N 10) = store' (N 10)) (ha : store (N 7) = store' (N 7)) :
    choiceObs (false : Bool) ch writeR exits store PE = choiceObs (false : Bool) ch staleR exits store' PE := by
  unfold choiceObs
  rw [choiceRun_resume ch writeR rfl, choiceRun_resume ch staleR rfl, ← hp]
  rcases hpv with h | h
  · rw [h]
    obtain ⟨σ, hσ, hσ7⟩ := step_S0_inl ch writeR rfl store
    obtain ⟨σ', hσ', hσ7'⟩ := step_S0_inl ch staleR rfl store'
    rw [resume_silent ch writeR _ _ hσ, resume_silent ch staleR _ _ hσ', resume_A ch writeR rfl rfl,
      resume_A ch staleR rfl rfl, hσ7, hσ7', ha]
  · rw [h]
    obtain ⟨σ, hσ, -⟩ := step_S0_inr ch writeR rfl store
    obtain ⟨σ', hσ', -⟩ := step_S0_inr ch staleR rfl store'
    rw [resume_silent ch writeR _ _ hσ, resume_silent ch staleR _ _ hσ', resume_silent ch writeR _ _ (step_S1 ch σ _),
      resume_silent ch staleR _ _ (step_staleS1 ch σ' _), resume_exit ch writeR _ rfl, resume_exit ch staleR _ rfl]
    rfl

/-- The entry argument of a matching store is a Boolean. -/
theorem store_p_bool (ρ : BoundEnv (CVal Unit QL) (regsβ ins)) (store : Reg → V1)
    (hs : ∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i]) :
    store (N 10) = .inl .unit ∨ store (N 10) = .inr .unit := by
  have h0 : store (N 10) = _ := (hs ⟨0, by decide⟩).symm
  rw [h0]
  simp only [encEnv, Fin.val_mk, show 0 < (ins.map Prod.fst).length by decide, ↓reduceDIte]
  generalize ρ ⟨0, _⟩ = c
  change Unit ⊕ Unit at c
  rcases c with ⟨⟩ | ⟨⟩
  · left; rfl
  · right; rfl

/-! ## Store dropped: the plain compiled iff, and validity -/

/-- **The plain compiled iff** (#8357), with no live-outs. -/
theorem write_stale_iff
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile writeR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile staleR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile writeR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile staleR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch → ∀ ρ : BoundEnv (CVal Unit QL) (regsβ ins),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QL)),
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i]) →
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) →
        choiceObs false ch writeR exits store PE = choiceObs false ch staleR exits store' PE :=
  SilentExitSource.compiledRegionValidity_iff_choiceObs ql_visible writeS staleS (by decide) (by decide)
    (by decide) UU rfl rfl _ _ write_typed stale_typed accepted accepted' hg hg'

/-- **With the store dropped, the silent write is compiled-valid to
remove**, globally: for every compiled graph and typing. -/
theorem write_stale_valid
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile writeR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile staleR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile writeR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile staleR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' :=
  (write_stale_iff accepted accepted' hg hg').mpr fun ch _ ρ store store' hs hs' =>
    choiceObs_write_stale ch store store' (store_p_bool ρ store hs)
      ((hs ⟨0, by decide⟩).symm.trans (hs' ⟨0, by decide⟩)) ((hs ⟨1, by decide⟩).symm.trans (hs' ⟨1, by decide⟩))

/-- The compiled graphs are typed, so `write_stale_valid` is not vacuous. -/
theorem write_stale_typed
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile writeR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile staleR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile writeR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile staleR exits (fun i => (ins.map Prod.fst)[i]) = some g') :
    LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD) ∧
      LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD) :=
  ⟨writeS.compiled_hasType' (ptys := ptys) rfl write_typed accepted,
    staleS.compiled_hasType' (ptys := ptys) rfl stale_typed accepted'⟩

/-! ## Live-outs: `X` observes the final `a` -/

local notation "PL" => packedExitType (List.ofFn (liveD exits exitD fields))

/-- **The live-out compiled iff**, from source certificates. -/
theorem write_stale_live_iff
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) writeR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) staleR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) writeR) exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) staleR) exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn (liveD exits exitD fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn (liveD exits exitD fields))) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch → ∀ ρ : BoundEnv (CVal Unit QL) (regsβ ins),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QL)),
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i]) →
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) →
        choiceObsLive false ch writeR exits (liveNames fields) store PL =
          choiceObsLive false ch staleR exits (liveNames fields) store' PL :=
  LiveSilentSource.compiledRegionValidity_iff_choiceObsLive ql_visible fields writeL staleL (by decide) (by decide)
    (by decide) UU rfl rfl _ _ write_supp stale_supp write_typed stale_typed write_inv stale_inv
    accepted accepted' hg hg'

/-- The attached `S1`: the write, then exit `X` with `(p, (a, ()))`. -/
theorem stepL_S1 (ch : Choice Unit QL) (σ : Reg → V1) (v : V1) :
    CFG.Cyclic.step (M ch) (attach (liveNames fields) writeR).blocks (N 5, v, σ) =
      pure (.inr (N 9, .pair v (.pair v .unit), upd (upd σ (N 10) v) (N 7) v)) := by
  have h : (attach (liveNames fields) writeR).blocks.lookup (N 5) = some ⟨N 10, .let1 (N 7) (.val (.var (N 10)))
      (.term (.br (N 9) (.pair (.var (N 10)) (.pair (.var (N 7)) .unit))))⟩ := rfl
  simp [CFG.Cyclic.step, h, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval, treeModel, upd]

/-- The attached stale `S1`: exit `X` with `(p, (a, ()))`, `a` unchanged. -/
theorem stepL_staleS1 (ch : Choice Unit QL) (σ : Reg → V1) (v : V1) :
    CFG.Cyclic.step (M ch) (attach (liveNames fields) staleR).blocks (N 5, v, σ) =
      pure (.inr (N 9, .pair v (.pair (σ (N 7)) .unit), upd σ (N 10) v)) := by
  have h : (attach (liveNames fields) staleR).blocks.lookup (N 5) = some ⟨N 10,
      .term (.br (N 9) (.pair (.var (N 10)) (.pair (.var (N 7)) .unit)))⟩ := rfl
  simp [CFG.Cyclic.step, h, CFG.Body.exec, CFG.Term.exec, Val.eval, treeModel, upd]

/-- The entry argument `p = inr ()` and the initial register `a = inl ()`. -/
abbrev storeE : Reg → V1 := upd (fun _ => .inl .unit) (N 10) (.inr .unit)

theorem mapTree_pure'.{u, v} {A : Type u} {B : Type v} (a : A → B) (x : A) :
    mapTree a (pure x : Tree (Event QL (RAtom Unit QL)) A) = pure (a x) :=
  Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

theorem choiceObs_of_resume (ch : Choice Unit QL) (graph : CFG Reg Reg QL)
    (hentry : graph.entry = .term (.br (N 6) (.var (N 10)))) (store : Reg → V1) (D : Ty Unit)
    (t : LambdaSSA.Semantics.Interaction.Transfer (ULift.{1} (RAtom Unit QL)))
    (h : resume ch graph (N 6, store (N 10), store) = pure t) :
    choiceObs (false : Bool) ch graph exits store D =
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs D
        (pure (packedExitValue t.1 (t.2.map ULift.down)) : Tree (Event QL (RAtom Unit QL)) (Value (RAtom Unit QL))) := by
  unfold choiceObs
  rw [choiceRun_resume ch graph hentry, h, mapTree_pure', pure_bind]
  rfl

/-- **Distinct returned values are distinct weak observations.** -/
theorem obs_pure_ne {A : Ty Unit} (v v' : CVal Unit QL A) (hne : v ≠ v') :
    LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs A
        (pure (encodeValue _ A v) : Tree (Event QL (RAtom Unit QL)) (Value (RAtom Unit QL))) ≠
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs A
        (pure (encodeValue _ A v') : Tree (Event QL (RAtom Unit QL)) (Value (RAtom Unit QL))) := fun h => hne (by
  have hm : ((.ok v, 1) : Except _ (CVal Unit QL A) × FreeMonoid _) ∈
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs A
        (pure (encodeValue _ A v) : Tree (Event QL (RAtom Unit QL)) (Value (RAtom Unit QL))) :=
    (obs_pure_iff v _).mpr rfl
  rw [h] at hm
  have := (obs_pure_iff v' _).mp hm
  simpa using this)

theorem PL_eq : PL = .coprod (.product UU (.product UU .unit)) (.coprod (.product UU .unit) .empty) := rfl

/-- **The silent write is observed at `X`.** From `p = inr ()` and
`a = inl ()`, both runs leave through `X` with payload `inr ()` and no
request. `writeR` exposes the written `a = inr ()`; `staleR` exposes the
initial `a = inl ()`. -/
theorem choiceObsLive_write_ne_stale (ch : Choice Unit QL) :
    choiceObsLive (false : Bool) ch writeR exits (liveNames fields) storeE PL ≠
      choiceObsLive (false : Bool) ch staleR exits (liveNames fields) storeE PL := by
  rw [← choiceObs_attach', ← choiceObs_attach']
  obtain ⟨σ, hσ, -⟩ := step_S0_inr ch (attach (liveNames fields) writeR) rfl storeE
  obtain ⟨σ', hσ', hσ7'⟩ := step_S0_inr ch (attach (liveNames fields) staleR) rfl storeE
  have hp : storeE (N 10) = .inr .unit := by simp [storeE, upd]
  rw [choiceObs_of_resume ch _ rfl storeE PL _ (by
      rw [hp, resume_silent ch _ _ _ hσ, resume_silent ch _ _ _ (stepL_S1 ch σ _), resume_exit ch _ _ rfl]),
    choiceObs_of_resume ch _ rfl storeE PL _ (by
      rw [hp, resume_silent ch _ _ _ hσ', resume_silent ch _ _ _ (stepL_staleS1 ch σ' _), resume_exit ch _ _ rfl])]
  have e : σ' (N 7) = .inl .unit := by simp [upd, hσ7', storeE]
  rw [e]
  exact obs_pure_ne (A := PL) (PL_eq ▸ Sum.inl (Sum.inr PUnit.unit, (Sum.inr PUnit.unit, PUnit.unit)))
    (PL_eq ▸ Sum.inl (Sum.inr PUnit.unit, (Sum.inl PUnit.unit, PUnit.unit)))
    (by simp [PL_eq]; intro h; cases h)

/-- **With `X` observing `a`, dropping the silent write is not
compiled-valid.** -/
theorem write_stale_live_invalid
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) writeR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) staleR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) writeR) exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) staleR) exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn (liveD exits exitD fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn (liveD exits exitD fields))) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' := by
  intro hv
  let ρ : BoundEnv (CVal Unit QL) (regsβ ins) :=
    BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := UU) (fun i => i.elim0) (Sum.inl PUnit.unit)) (Sum.inr PUnit.unit)
  have hs : ∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = storeE (ins.map Prod.fst)[i] := by
    intro i
    fin_cases i
    · simp [encEnv, ρ, storeE, upd]; rfl
    · simp [encEnv, ρ, storeE, upd]; rfl
  exact choiceObsLive_write_ne_stale (fun _ _ => none)
    ((write_stale_live_iff accepted accepted' hg hg').mp hv _ (fun f hf => (ql_visible f hf).elim) ρ storeE storeE
      hs hs)

/-- The compiled live-out tables are typed, so `write_stale_live_invalid` is
not vacuous. -/
theorem write_stale_live_typed
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) writeR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) staleR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) writeR) exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) staleR) exits (fun i => (ins.map Prod.fst)[i]) = some g') :
    LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn (liveD exits exitD fields)) ∧
      LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn (liveD exits exitD fields)) :=
  ⟨writeL.compiled_hasType' write_supp (ptys := ptys) rfl write_typed write_inv accepted,
    staleL.compiled_hasType' stale_supp (ptys := ptys) rfl stale_typed stale_inv accepted'⟩

end Silmaril.Isotope.Bridge.NamedFlat.LiveSilentExample
