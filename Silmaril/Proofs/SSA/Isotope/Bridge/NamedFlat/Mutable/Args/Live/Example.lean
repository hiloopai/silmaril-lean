module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live.Thms
public import Silmaril.Semantics.ITree.Signature.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Next.Thms

/-! # Proofs: a selected and an unselected register at the exit -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.LiveExample

open Silmaril.SSA.LambdaRTL
open CFG.Cyclic.LiveOut (attach project)
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- Every table is accepted by the elaborator. -/
theorem liveR_accepted :
    (compile (attach (liveNames fields) liveR) exits
      (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by decide
theorem keepR_accepted :
    (compile (attach (liveNames fields) keepR) exits
      (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by decide
theorem bR_accepted :
    (compile (attach (liveNames fields) bR) exits
      (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by decide
theorem liveR_drop_accepted :
    (compile liveR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by decide
theorem keepR_drop_accepted :
    (compile keepR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by decide

def liveS : LiveSource Reg Reg QL liveR regs (N 10) (liveNames fields) where
  hone := by decide
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  entryLabel := N 0
  entryBlock := liveBlock
  hentry := rfl
  hlookup := rfl

def keepS : LiveSource Reg Reg QL keepR regs (N 10) (liveNames fields) where
  hone := by decide
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  entryLabel := N 0
  entryBlock := keepBlock
  hentry := rfl
  hlookup := rfl

def bS : LiveSource Reg Reg QL bR regs (N 10) (liveNames fields) where
  hone := by decide
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  entryLabel := N 0
  entryBlock := bBlock
  hentry := rfl
  hlookup := rfl

def liveDropS : EntrySource Reg Reg QL liveR regs (N 10) where
  hone := by decide
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  entryLabel := N 0
  entryBlock := liveBlock
  hentry := rfl
  hlookup := rfl

def keepDropS : EntrySource Reg Reg QL keepR regs (N 10) where
  hone := by decide
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  entryLabel := N 0
  entryBlock := keepBlock
  hentry := rfl
  hlookup := rfl

/-- With the final store dropped, the tables type at the original signature. -/
theorem liveDrop_typed : argsTypedD liveR exits regs ptys exitD (fun _ => none) = true := by decide
theorem keepDrop_typed : argsTypedD keepR exits regs ptys exitD (fun _ => none) = true := by decide
theorem bDrop_typed : argsTypedD bR exits regs ptys exitD (fun _ => none) = true := by decide

/-- The exit invariant holds: at `X`, the selected `a` is a Boolean. -/
theorem live_inv : liveInvD liveR regs ptys fields (fun _ => none) = true := by decide
theorem keep_inv : liveInvD keepR regs ptys fields (fun _ => none) = true := by decide
theorem b_inv : liveInvD bR regs ptys fields (fun _ => none) = true := by decide

/-- **The live-out tables type at the exposed signature
`unit × ((unit + unit) × unit)`, derived from the sources**: the typed
source, the exit invariant and the source's own register support. -/
theorem live_typed :
    argsTypedD (attach (liveNames fields) liveR) exits regs ptys (liveD exits exitD fields) (fun _ => none) = true :=
  liveS.attach_typed' (by decide) liveDrop_typed live_inv
theorem keep_typed :
    argsTypedD (attach (liveNames fields) keepR) exits regs ptys (liveD exits exitD fields) (fun _ => none) = true :=
  keepS.attach_typed' (by decide) keepDrop_typed keep_inv
theorem b_typed :
    argsTypedD (attach (liveNames fields) bR) exits regs ptys (liveD exits exitD fields) (fun _ => none) = true :=
  bS.attach_typed' (by decide) bDrop_typed b_inv

open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv choicePrimitive obs obs_ne_of_next_ret)
open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis vis_bind iterate_fixpoint)
open LambdaSSA.Semantics.Interaction (Event liftPrim mapTree mapTransfer request)

local notation "PE" => packedExitType (List.ofFn exitD)
local notation "PL" => packedExitType (List.ofFn (liveD exits exitD fields))

theorem ql_visible : ∀ f : QL, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

abbrev V1 := Value (ULift.{1} (RAtom Unit QL))

theorem call_eq (ch : Choice Unit QL) (x : V1) :
    liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch) .q x =
      vis (Event.call .q (x.map ULift.down)) (fun y => pure (y.map ULift.up)) := by
  simp only [liftPrim, choicePrimitive, ql_visible, ↓reduceIte, request, mapTree,
    Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  congr 1
  funext r
  exact Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

noncomputable abbrev M (ch : Choice Unit QL) :=
  treeModel (liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch))

/-- The request of every table: `q((p, (b, a)))`. -/
abbrev reqE (σ : Reg → V1) (v : V1) : Event QL (RAtom Unit QL) (Value (RAtom Unit QL)) :=
  Event.call .q ((Value.pair v (Value.pair (σ (N 8)) (σ (N 7)))).map ULift.down)

theorem step_live (ch : Choice Unit QL) (σ : Reg → V1) (v : V1) :
    ∃ k, CFG.Cyclic.step (M ch) liveR.blocks (N 0, v, σ) = vis (reqE σ v) k ∧
      ∀ r, k r = pure (.inr (N 9, .unit, upd (upd (upd σ (N 10) v) (N 1) (r.map ULift.up)) (N 7) (r.map ULift.up))) := by
  refine ⟨fun r => CFG.Term.exec (M ch) (fun label value store => pure (.inr (label, value, store)))
    (.br (N 9) .unit) (upd (upd (upd σ (N 10) v) (N 1) (r.map ULift.up)) (N 7) (r.map ULift.up)), ?_, fun _ => rfl⟩
  simp [CFG.Cyclic.step, liveR, liveBlock, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, upd]

theorem step_keep (ch : Choice Unit QL) (σ : Reg → V1) (v : V1) :
    ∃ k, CFG.Cyclic.step (M ch) keepR.blocks (N 0, v, σ) = vis (reqE σ v) k ∧
      ∀ r, k r = pure (.inr (N 9, .unit, upd (upd σ (N 10) v) (N 1) (r.map ULift.up))) := by
  refine ⟨fun r => CFG.Term.exec (M ch) (fun label value store => pure (.inr (label, value, store)))
    (.br (N 9) .unit) (upd (upd σ (N 10) v) (N 1) (r.map ULift.up)), ?_, fun _ => rfl⟩
  simp [CFG.Cyclic.step, keepR, keepBlock, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, upd]

theorem step_b (ch : Choice Unit QL) (σ : Reg → V1) (v : V1) :
    ∃ k, CFG.Cyclic.step (M ch) bR.blocks (N 0, v, σ) = vis (reqE σ v) k ∧
      ∀ r, k r = pure (.inr (N 9, .unit,
        upd (upd (upd (upd σ (N 10) v) (N 1) (r.map ULift.up)) (N 7) (r.map ULift.up)) (N 8) (r.map ULift.up))) := by
  refine ⟨fun r => CFG.Term.exec (M ch) (fun label value store => pure (.inr (label, value, store)))
    (.br (N 9) .unit) (upd (upd (upd (upd σ (N 10) v) (N 1) (r.map ULift.up)) (N 7) (r.map ULift.up)) (N 8) (r.map ULift.up)), ?_, fun _ => rfl⟩
  simp [CFG.Cyclic.step, bR, bBlock, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, upd]

/-- **A one-request run to the exit**: after the request, the run stops at
`X` with the final store. -/
theorem run_one (ch : Choice Unit QL) (graph : CFG Reg Reg QL)
    (hentry : graph.entry = .term (.br (N 0) (.var (N 10)))) (hX : graph.blocks.lookup (N 9) = none)
    (store : Reg → V1) {e : Event QL (RAtom Unit QL) (Value (RAtom Unit QL))} {k}
    {τ : Value (RAtom Unit QL) → Reg → V1}
    (hs : CFG.Cyclic.step (M ch) graph.blocks (N 0, store (N 10), store) = vis e k)
    (hk : ∀ r, k r = pure (.inr (N 9, .unit, τ r))) :
    CFG.Cyclic.run (M ch) graph store = vis e (fun r => pure (N 9, .unit, τ r)) := by
  rw [show CFG.Cyclic.run (M ch) graph store =
      iter (CFG.Cyclic.step (M ch) graph.blocks) (N 0, store (N 10), store) by
    simp [CFG.Cyclic.run, hentry, CFG.Body.exec, CFG.Term.exec, Val.eval, treeModel]]
  rw [congrFun (iterate_fixpoint _) _, hs, vis_bind]
  congr 1
  funext r
  rw [hk, pure_bind]
  simp only [Sum.elim_inr]
  rw [congrFun (iterate_fixpoint _) _]
  simp [CFG.Cyclic.step, hX]

theorem mapTree_vis'.{u, v} {A : Type u} {B : Type v} (a : A → B) {R : Type} (e : Event QL (RAtom Unit QL) R)
    (k : R → Tree (Event QL (RAtom Unit QL)) A) :
    mapTree a (vis e k) = vis e fun r => mapTree a (k r) := by
  simp only [mapTree, Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  rfl

theorem mapTree_pure'.{u, v} {A : Type u} {B : Type v} (a : A → B) (x : A) :
    (mapTree a (pure x : Tree (Event QL (RAtom Unit QL)) A)) = pure (a x) :=
  Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

/-- Runs that make the same request and stop at `X` with stores `τ r`. -/
theorem choiceRunLive_one (ch : Choice Unit QL) (graph : CFG Reg Reg QL)
    (hentry : graph.entry = .term (.br (N 0) (.var (N 10)))) (hX : graph.blocks.lookup (N 9) = none)
    (store : Reg → V1) {e : Event QL (RAtom Unit QL) (Value (RAtom Unit QL))} {k}
    {τ : Value (RAtom Unit QL) → Reg → V1}
    (hs : CFG.Cyclic.step (M ch) graph.blocks (N 0, store (N 10), store) = vis e k)
    (hk : ∀ r, k r = pure (.inr (N 9, .unit, τ r))) (names : Reg → List Reg) :
    choiceRunLive (false : Bool) ch graph exits names store = vis e (fun r => pure (mapTransfer ULift.down
      (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs (project (M ch) names (N 9, .unit, τ r)))))) := by
  unfold choiceRunLive
  rw [run_one ch graph hentry hX store hs hk, vis_bind, mapTree_vis']
  congr 1
  funext r
  rw [pure_bind, mapTree_pure']

theorem choiceRun_one (ch : Choice Unit QL) (graph : CFG Reg Reg QL)
    (hentry : graph.entry = .term (.br (N 0) (.var (N 10)))) (hX : graph.blocks.lookup (N 9) = none)
    (store : Reg → V1) {e : Event QL (RAtom Unit QL) (Value (RAtom Unit QL))} {k}
    {τ : Value (RAtom Unit QL) → Reg → V1}
    (hs : CFG.Cyclic.step (M ch) graph.blocks (N 0, store (N 10), store) = vis e k)
    (hk : ∀ r, k r = pure (.inr (N 9, .unit, τ r))) :
    choiceRun (false : Bool) ch graph exits store =
      vis e (fun _ => pure (mapTransfer ULift.down (treeExitNumber exits (N 9, (.unit : V1))))) := by
  unfold choiceRun
  rw [run_one ch graph hentry hX store hs hk, vis_bind, mapTree_vis']
  congr 1
  funext _
  rw [pure_bind, mapTree_pure']
  rfl

/-- Stores matching the same inputs agree on `p`, `b` and `a`. -/
theorem inputs_agree {ρ : BoundEnv (CVal Unit QL) (regsβ ins)} {store store' : Reg → V1}
    (hs : ∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i])
    (hs' : ∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) :
    store (N 10) = store' (N 10) ∧ store (N 8) = store' (N 8) ∧ store (N 7) = store' (N 7) :=
  ⟨(hs ⟨0, by decide⟩).symm.trans (hs' ⟨0, by decide⟩), (hs ⟨1, by decide⟩).symm.trans (hs' ⟨1, by decide⟩),
    (hs ⟨2, by decide⟩).symm.trans (hs' ⟨2, by decide⟩)⟩

/-- **The unselected register is not observed**: `liveR` and `bR`, which
differ only in the final `b`, have equal live-out observations. -/
theorem choiceObsLive_live_b (ch : Choice Unit QL) {ρ : BoundEnv (CVal Unit QL) (regsβ ins)} {store store' : Reg → V1}
    (hs : ∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i])
    (hs' : ∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) :
    choiceObsLive (false : Bool) ch liveR exits (liveNames fields) store PL =
      choiceObsLive (false : Bool) ch bR exits (liveNames fields) store' PL := by
  obtain ⟨h10, h8, h7⟩ := inputs_agree hs hs'
  obtain ⟨k, hk, hk'⟩ := step_live ch store (store (N 10))
  obtain ⟨j, hj, hj'⟩ := step_b ch store' (store' (N 10))
  unfold choiceObsLive
  rw [choiceRunLive_one ch liveR rfl rfl store hk hk', choiceRunLive_one ch bR rfl rfl store' hj hj', reqE, reqE,
    h10, h8, h7]
  -- The projections read only `a`, which both runs set to the reply; the
  -- unselected `b` differs and is dropped with the final store.
  congr 2

/-- **With the final store dropped, `liveR` and `keepR` are observationally
equal.** -/
theorem choiceObs_live_keep (ch : Choice Unit QL) {ρ : BoundEnv (CVal Unit QL) (regsβ ins)} {store store' : Reg → V1}
    (hs : ∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i])
    (hs' : ∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) :
    choiceObs (false : Bool) ch liveR exits store PE = choiceObs (false : Bool) ch keepR exits store' PE := by
  obtain ⟨h10, h8, h7⟩ := inputs_agree hs hs'
  obtain ⟨k, hk, hk'⟩ := step_live ch store (store (N 10))
  obtain ⟨j, hj, hj'⟩ := step_keep ch store' (store' (N 10))
  unfold choiceObs
  rw [choiceRun_one ch liveR rfl rfl store hk hk', choiceRun_one ch keepR rfl rfl store' hj hj', reqE, reqE,
    h10, h8, h7]

/-- All inputs `inl ()`. -/
abbrev storeS : Reg → V1 := fun _ => .inl .unit

/-- **The selected register is observed.** From `p = b = a = inl ()`, both
runs ask `q((inl (), (inl (), inl ())))` and exit through `X` with `()`.
After the reply `inr ()`, `liveR`'s final `a` is `inr ()` and `keepR`'s is
`inl ()`, so the live-out payloads `((), (inr (), ()))` and
`((), (inl (), ()))` differ. -/
theorem choiceObsLive_live_ne_keep (ch : Choice Unit QL) :
    choiceObsLive (false : Bool) ch liveR exits (liveNames fields) storeS PL ≠
      choiceObsLive (false : Bool) ch keepR exits (liveNames fields) storeS PL := by
  obtain ⟨k, hk, hk'⟩ := step_live ch storeS (storeS (N 10))
  obtain ⟨j, hj, hj'⟩ := step_keep ch storeS (storeS (N 10))
  unfold choiceObsLive
  rw [choiceRunLive_one ch liveR rfl rfl storeS hk hk', choiceRunLive_one ch keepR rfl rfl storeS hj hj',
    vis_bind, vis_bind]
  refine obs_ne_of_next_ret (α := Unit) (Φ := QL) (A := PL) (f := QL.q)
    ((Sum.inl PUnit.unit, (Sum.inl PUnit.unit, Sum.inl PUnit.unit)) : CVal Unit QL (.product UU (.product UU UU)))
    _ _ (Sum.inr PUnit.unit : CVal Unit QL UU)
    (Sum.inl (PUnit.unit, (Sum.inr PUnit.unit, PUnit.unit)) : CVal Unit QL PL)
    (Sum.inl (PUnit.unit, (Sum.inl PUnit.unit, PUnit.unit)) : CVal Unit QL PL) ?_ ?_ ?_
  · simp only [pure_bind]
    rfl
  · simp only [pure_bind]
    rfl
  · intro e
    cases e

/-- **With the live-out `a`, `liveR` and `keepR` are not compiled-valid.** -/
theorem live_keep_invalid
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) liveR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) keepR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) liveR) exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) keepR) exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn (liveD exits exitD fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn (liveD exits exitD fields))) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' := by
  intro hv
  let ch₀ : Choice Unit QL := fun _ _ => none
  let ρ : BoundEnv (CVal Unit QL) (regsβ ins) :=
    BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := UU) (fun i => i.elim0)
      (Sum.inl PUnit.unit)) (Sum.inl PUnit.unit)) (Sum.inl PUnit.unit)
  have hs : ∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = storeS (ins.map Prod.fst)[i] := by
    intro i
    fin_cases i <;> rfl
  exact choiceObsLive_live_ne_keep ch₀
    ((LiveSource.compiledRegionValidity_iff_choiceObsLive ql_visible fields liveS keepS (by decide) (by decide)
      (by decide) UU rfl rfl _ _ live_typed keep_typed accepted accepted' hg hg').mp hv ch₀
      (fun f hf => (ql_visible f hf).elim) ρ storeS storeS hs hs)

/-- **With the live-out `a`, `liveR` and `bR` are compiled-valid**: the
unselected `b` is not observed. -/
theorem live_b_valid
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) liveR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) bR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) liveR) exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) bR) exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn (liveD exits exitD fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn (liveD exits exitD fields))) :
    RepairedRegionValidity (false : Bool) hg hg' :=
  (LiveSource.compiledRegionValidity_iff_choiceObsLive ql_visible fields liveS bS (by decide) (by decide)
    (by decide) UU rfl rfl _ _ live_typed b_typed accepted accepted' hg hg').mpr
    fun ch _ _ _ _ hs hs' => choiceObsLive_live_b ch hs hs'

/-- **With the final store dropped, `liveR` and `keepR` are compiled-valid.** -/
theorem live_keep_drop_valid
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile liveR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile keepR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile liveR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile keepR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' :=
  (EntrySource.compiledRegionValidity_iff_choiceObs ql_visible liveDropS keepDropS (by decide) (by decide)
    (by decide) UU rfl rfl _ _ liveDrop_typed keepDrop_typed accepted accepted' hg hg').mpr
    fun ch _ _ _ _ hs hs' => choiceObs_live_keep ch hs hs'

end Silmaril.Isotope.Bridge.NamedFlat.LiveExample
