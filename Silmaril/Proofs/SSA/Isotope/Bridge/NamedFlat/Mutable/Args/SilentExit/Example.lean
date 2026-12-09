module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentExit.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentExit.Thms
public import Silmaril.Semantics.ITree.Signature.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Next.Thms

/-! # Proofs: a silent entry that may exit immediately -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.SilentExitExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

def exitS : SilentExitSource Reg Reg QX exitR regs (N 10) rank entryRows where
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

def labelS : SilentExitSource Reg Reg QX labelR regs (N 10) rank entryRows where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  hE := by decide
  entryLabel := N 6
  entryBlock := labelBlockS0
  hentry := rfl
  hlookup := rfl
  hentryE := by decide

def payloadS : SilentExitSource Reg Reg QX payloadR regs (N 10) rank entryRows where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  hE := by decide
  entryLabel := N 6
  entryBlock := payloadBlockS0
  hentry := rfl
  hlookup := rfl
  hentryE := by decide

/-- The tables are typed: `S0` unpacks a Boolean pair, writes `a`, and
branches on a Boolean to `A` or to a Boolean exit. -/
theorem exit_typed : argsTypedD exitR exits regs ptys exitD (fun _ => none) = true := by decide
theorem label_typed : argsTypedD labelR exits regs ptys exitD (fun _ => none) = true := by decide
theorem payload_typed : argsTypedD payloadR exits regs ptys exitD annC = true := by decide

theorem exitR_accepted :
    (compile exitR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by
  decide
theorem labelR_accepted :
    (compile labelR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by
  decide
theorem payloadR_accepted :
    (compile payloadR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by
  decide

open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv encodeValue)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)

theorem qx_visible : ∀ f : QX, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

/-- **The compiled iff, changing the exit label.** -/
theorem exit_label_iff
    {g : LambdaSSA.FiniteCFG QX (CFG.Cyclic.Versioning.compile exitR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QX (CFG.Cyclic.Versioning.compile labelR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile exitR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile labelR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch → ∀ ρ : BoundEnv (CVal Unit QX) (regsβ ins),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QX)),
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i]) →
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) →
        choiceObs false ch exitR exits store PE = choiceObs false ch labelR exits store' PE :=
  SilentExitSource.compiledRegionValidity_iff_choiceObs qx_visible exitS labelS (by decide) (by decide)
    (by decide) UU rfl rfl _ _ exit_typed label_typed accepted accepted' hg hg'

/-- **The compiled iff, changing the exit payload.** -/
theorem exit_payload_iff
    {g : LambdaSSA.FiniteCFG QX (CFG.Cyclic.Versioning.compile exitR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QX (CFG.Cyclic.Versioning.compile payloadR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile exitR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile payloadR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch → ∀ ρ : BoundEnv (CVal Unit QX) (regsβ ins),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QX)),
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i]) →
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) →
        choiceObs false ch exitR exits store PE = choiceObs false ch payloadR exits store' PE :=
  SilentExitSource.compiledRegionValidity_iff_choiceObs qx_visible exitS payloadS (by decide) (by decide)
    (by decide) UU rfl rfl _ _ exit_typed payload_typed accepted accepted' hg hg'

open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis vis_bind iterate_fixpoint)
open LambdaSSA.Semantics.Interaction (Event liftPrim mapTree mapTransfer request region)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (choicePrimitive obs_pure_iff)

abbrev V1 := Value (ULift.{1} (RAtom Unit QX))

noncomputable abbrev M (ch : Choice Unit QX) :=
  treeModel (liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch))

/-- The actual mutable run from a pending transfer, with numbered exits. -/
noncomputable def resume (ch : Choice Unit QX) (graph : CFG Reg Reg QX) (t : CFG.Cyclic.Transfer Reg Reg V1) :=
  iter (CFG.Cyclic.step (M ch) graph.blocks) t >>= fun t => pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs t))

/-- **A silent step is invisible.** -/
theorem resume_silent (ch : Choice Unit QX) (graph : CFG Reg Reg QX) (t t' : CFG.Cyclic.Transfer Reg Reg V1)
    (h : CFG.Cyclic.step (M ch) graph.blocks t = pure (.inr t')) : resume ch graph t = resume ch graph t' := by
  unfold resume
  rw [congrFun (iterate_fixpoint _) t, h, pure_bind]
  rfl

/-- **A jump to an ordered exit ends the run**, numbered. -/
theorem resume_exit (ch : Choice Unit QX) (graph : CFG Reg Reg QX) (t : CFG.Cyclic.Transfer Reg Reg V1)
    (h : graph.blocks.lookup t.1 = none) :
    resume ch graph t = pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs t)) := by
  unfold resume
  rw [congrFun (iterate_fixpoint _) t]
  simp [CFG.Cyclic.step, h]

theorem choiceRun_resume (ch : Choice Unit QX) (graph : CFG Reg Reg QX)
    (hentry : graph.entry = .term (.br (N 6) (.var (N 10)))) (store : Reg → V1) :
    choiceRun (false : Bool) ch graph exits store =
      mapTree (mapTransfer ULift.down) (resume ch graph (N 6, store (N 10), store)) := by
  unfold choiceRun resume
  rw [show CFG.Cyclic.run (M ch) graph store =
      iter (CFG.Cyclic.step (M ch) graph.blocks) (N 6, store (N 10), store) by
    simp [CFG.Cyclic.run, hentry, CFG.Body.exec, CFG.Term.exec, Val.eval, treeModel]]

/-- The entry argument `p = inr ()` and the initial register `a = inl ()`. -/
abbrev storeE : Reg → V1 := upd (fun _ => .inl .unit) (N 10) (.inr .unit)

theorem storeE_p : storeE (N 10) = .inr .unit := by simp [storeE, upd]

/-- **`S0` on `p = inr ()` exits through `X` with `w = inr ()`**, with no
event. -/
theorem step_S0 (ch : Choice Unit QX) (σ : Reg → V1) :
    ∃ σ', CFG.Cyclic.step (M ch) exitR.blocks (N 6, .inr .unit, σ) = pure (.inr (N 9, .inr .unit, σ')) := by
  have h : exitR.blocks.lookup (N 6) = some blockS0 := rfl
  exact ⟨_, by simp [CFG.Cyclic.step, h, blockS0, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval, treeModel, upd]; rfl⟩

/-- The label variant exits through `Y` with the same payload. -/
theorem step_labelS0 (ch : Choice Unit QX) (σ : Reg → V1) :
    ∃ σ', CFG.Cyclic.step (M ch) labelR.blocks (N 6, .inr .unit, σ) = pure (.inr (N 11, .inr .unit, σ')) := by
  have h : labelR.blocks.lookup (N 6) = some labelBlockS0 := rfl
  exact ⟨_, by simp [CFG.Cyclic.step, h, labelBlockS0, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval, treeModel, upd]; rfl⟩

/-- The payload variant exits through `X` with `inl ()`. -/
theorem step_payloadS0 (ch : Choice Unit QX) (σ : Reg → V1) :
    ∃ σ', CFG.Cyclic.step (M ch) payloadR.blocks (N 6, .inr .unit, σ) = pure (.inr (N 9, .inl .unit, σ')) := by
  have h : payloadR.blocks.lookup (N 6) = some payloadBlockS0 := rfl
  exact ⟨_, by simp [CFG.Cyclic.step, h, payloadBlockS0, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval, treeModel, upd]; rfl⟩

theorem mapTree_pure'.{u, v} {A : Type u} {B : Type v} (a : A → B) (x : A) :
    mapTree a (pure x : Tree (Event QX (RAtom Unit QX)) A) = pure (a x) :=
  Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

/-- **Immediate exits observe exactly their packed exit**: label `i`,
payload `v`. -/
theorem choiceObs_exit (ch : Choice Unit QX) (graph : CFG Reg Reg QX)
    (hentry : graph.entry = .term (.br (N 6) (.var (N 10)))) (ℓ : Reg) (v : V1) (σ' : Reg → V1)
    (hstep : CFG.Cyclic.step (M ch) graph.blocks (N 6, .inr .unit, storeE) = pure (.inr (ℓ, v, σ')))
    (hmiss : graph.blocks.lookup ℓ = none) :
    choiceObs (false : Bool) ch graph exits storeE PE =
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs PE
        (pure (packedExitValue (treeExitNumber exits (ℓ, v)).1 ((treeExitNumber exits (ℓ, v)).2.map ULift.down)) :
          Tree (Event QX (RAtom Unit QX)) (Value (RAtom Unit QX))) := by
  unfold choiceObs
  rw [choiceRun_resume ch graph hentry, storeE_p, resume_silent ch graph _ _ hstep, resume_exit ch graph _ hmiss,
    mapTree_pure', pure_bind]
  rfl

/-- **Distinct returned values are distinct weak observations.** -/
theorem obs_pure_ne {A : Ty Unit} (v v' : CVal Unit QX A) (hne : v ≠ v') :
    LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs A
        (pure (encodeValue _ A v) : Tree (Event QX (RAtom Unit QX)) (Value (RAtom Unit QX))) ≠
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs A
        (pure (encodeValue _ A v') : Tree (Event QX (RAtom Unit QX)) (Value (RAtom Unit QX))) := fun h => hne (by
  have hm : ((.ok v, 1) : Except _ (CVal Unit QX A) × FreeMonoid _) ∈
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs A
        (pure (encodeValue _ A v) : Tree (Event QX (RAtom Unit QX)) (Value (RAtom Unit QX))) :=
    (obs_pure_iff v _).mpr rfl
  rw [h] at hm
  have := (obs_pure_iff v' _).mp hm
  simpa using this)

/-- The packed exit type: `X`'s Boolean, then `Y`'s Boolean. -/
theorem PE_eq : PE = .coprod UU (.coprod UU .empty) := rfl

/-- **Changing the exit label changes the observation.** From `p = inr ()`,
`exitR` returns `X`'s payload `inr ()`; `labelR` returns the same payload at
`Y`. -/
theorem choiceObs_exit_ne_label (ch : Choice Unit QX) :
    choiceObs (false : Bool) ch exitR exits storeE PE ≠ choiceObs (false : Bool) ch labelR exits storeE PE := by
  obtain ⟨σ, hσ⟩ := step_S0 ch storeE
  obtain ⟨σ', hσ'⟩ := step_labelS0 ch storeE
  rw [choiceObs_exit ch exitR rfl _ _ _ hσ rfl, choiceObs_exit ch labelR rfl _ _ _ hσ' rfl]
  exact obs_pure_ne (A := PE) (PE_eq ▸ Sum.inl (Sum.inr PUnit.unit)) (PE_eq ▸ Sum.inr (Sum.inl (Sum.inr PUnit.unit)))
    (by simp [PE_eq])

/-- **Changing the exit payload changes the observation.** From
`p = inr ()`, `exitR` returns `X`'s payload `inr ()`; `payloadR` returns
`inl ()` at `X`. -/
theorem choiceObs_exit_ne_payload (ch : Choice Unit QX) :
    choiceObs (false : Bool) ch exitR exits storeE PE ≠ choiceObs (false : Bool) ch payloadR exits storeE PE := by
  obtain ⟨σ, hσ⟩ := step_S0 ch storeE
  obtain ⟨σ', hσ'⟩ := step_payloadS0 ch storeE
  rw [choiceObs_exit ch exitR rfl _ _ _ hσ rfl, choiceObs_exit ch payloadR rfl _ _ _ hσ' rfl]
  exact obs_pure_ne (A := PE) (PE_eq ▸ Sum.inl (Sum.inr PUnit.unit)) (PE_eq ▸ Sum.inl (Sum.inl PUnit.unit))
    (by simp [PE_eq]; exact fun h => nomatch Sum.inl.inj h)

/-- The valuation `p = inr ()`, `a = inl ()`, matching `storeE`. -/
theorem storeE_matches : ∃ ρ : BoundEnv (CVal Unit QX) (regsβ ins),
    ∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = storeE (ins.map Prod.fst)[i] := by
  refine ⟨BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := UU) (fun i => i.elim0) (Sum.inl PUnit.unit))
    (Sum.inr PUnit.unit), ?_⟩
  intro i
  fin_cases i
  · simp [encEnv, storeE, upd]; rfl
  · simp [encEnv, storeE, upd]; rfl

/-- **Changing the immediate exit's label is not compiled-valid.** -/
theorem exit_label_invalid
    {g : LambdaSSA.FiniteCFG QX (CFG.Cyclic.Versioning.compile exitR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QX (CFG.Cyclic.Versioning.compile labelR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile exitR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile labelR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' := by
  intro hv
  obtain ⟨ρ, hs⟩ := storeE_matches
  exact choiceObs_exit_ne_label (fun _ _ => none)
    ((exit_label_iff accepted accepted' hg hg').mp hv _ (fun f hf => (qx_visible f hf).elim) ρ storeE storeE hs hs)

/-- **Changing the immediate exit's payload is not compiled-valid.** -/
theorem exit_payload_invalid
    {g : LambdaSSA.FiniteCFG QX (CFG.Cyclic.Versioning.compile exitR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QX (CFG.Cyclic.Versioning.compile payloadR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile exitR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile payloadR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' := by
  intro hv
  obtain ⟨ρ, hs⟩ := storeE_matches
  exact choiceObs_exit_ne_payload (fun _ _ => none)
    ((exit_payload_iff accepted accepted' hg hg').mp hv _ (fun f hf => (qx_visible f hf).elim) ρ storeE storeE hs hs)

/-! ## The Boolean chooses: visible block or immediate exit -/

open LetCase.Structural.Finite.Stop.PureAtom (CCall CEvent)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (obs_vis_pending_iff)

theorem call_eq (ch : Choice Unit QX) (x : V1) :
    liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch) .q x =
      vis (Event.call .q (x.map ULift.down)) (fun y => pure (y.map ULift.up)) := by
  simp only [liftPrim, choicePrimitive, qx_visible, ↓reduceIte, request, mapTree,
    Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  congr 1
  funext r
  exact Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

/-- `S0` on `p = inl ()` jumps to the visible `A`, writing `a := inl ()`. -/
theorem step_S0_visible (ch : Choice Unit QX) (σ : Reg → V1) :
    ∃ σ', CFG.Cyclic.step (M ch) exitR.blocks (N 6, .inl .unit, σ) = pure (.inr (N 0, .inl .unit, σ')) ∧
      σ' (N 7) = .inl .unit := by
  have h : exitR.blocks.lookup (N 6) = some blockS0 := rfl
  exact ⟨_, by simp [CFG.Cyclic.step, h, blockS0, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval, treeModel, upd]; rfl,
    by simp [upd]⟩

/-- `A` requests `q((p, a))`. -/
theorem step_A (ch : Choice Unit QX) (σ : Reg → V1) (v : V1) :
    ∃ k, CFG.Cyclic.step (M ch) exitR.blocks (N 0, v, σ) =
      vis (Event.call .q ((Value.pair v (σ (N 7))).map ULift.down)) k := by
  have h : exitR.blocks.lookup (N 0) = some blockA := rfl
  refine ⟨fun r => CFG.Term.exec (M ch) (fun label value store => pure (.inr (label, value, store)))
    (.br (N 11) (.var (N 1))) (upd (upd σ (N 10) v) (N 1) (r.map ULift.up)), ?_⟩
  simp [CFG.Cyclic.step, h, blockA, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, upd]

theorem resume_step (ch : Choice Unit QX) (graph : CFG Reg Reg QX) (t : CFG.Cyclic.Transfer Reg Reg V1)
    {e : Event QX (RAtom Unit QX) (Value (RAtom Unit QX))} {k} (hk : CFG.Cyclic.step (M ch) graph.blocks t = vis e k) :
    ∃ K, resume ch graph t = vis e K := by
  refine ⟨fun y => k y >>= fun s => Sum.elim pure (iter (CFG.Cyclic.step (M ch) graph.blocks)) s >>=
    fun t => pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs t)), ?_⟩
  unfold resume
  rw [congrFun (iterate_fixpoint _) t, hk]
  simp only [vis_bind, bind_assoc]

theorem mapTree_vis'.{u, v} {A : Type u} {B : Type v} (a : A → B) {R : Type} (e : Event QX (RAtom Unit QX) R)
    (k : R → Tree (Event QX (RAtom Unit QX)) A) :
    mapTree a (vis e k) = vis e fun r => mapTree a (k r) := by
  simp only [mapTree, Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  rfl

/-- **On `p = inl ()` the run reaches the visible block**: it can stop
pending on the request `q((inl (), inl ()))`. -/
theorem choiceObs_visible (ch : Choice Unit QX) :
    ((.error ⟨QX.q, ((Sum.inl PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QX (.product UU UU))⟩, 1) :
      Except (CCall Unit QX) (CVal Unit QX PE) × FreeMonoid (CEvent Unit QX)) ∈
      choiceObs (false : Bool) ch exitR exits (fun _ => .inl .unit) PE := by
  unfold choiceObs
  rw [choiceRun_resume ch exitR rfl]
  obtain ⟨σ, hσ, hσ7⟩ := step_S0_visible ch (fun _ => .inl .unit)
  rw [resume_silent ch exitR _ _ hσ]
  obtain ⟨k, hk⟩ := step_A ch σ (.inl .unit)
  have e : (Value.pair (.inl .unit : V1) (σ (N 7))).map ULift.down =
      (.pair (.inl .unit) (.inl .unit) : Value (RAtom Unit QX)) := by
    rw [hσ7]; rfl
  rw [e] at hk
  obtain ⟨K, hK⟩ := resume_step ch exitR _ hk
  rw [hK, mapTree_vis', vis_bind]
  exact (obs_vis_pending_iff (A := PE) (f := QX.q)
    ((Sum.inl PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QX (.product UU UU)) _ _).mpr rfl

/-- **On `p = inr ()` the run exits immediately**: its only observation is
`X` with payload `inr ()`, with no request. -/
theorem choiceObs_immediate (ch : Choice Unit QX) (o : Except (CCall Unit QX) (CVal Unit QX PE) × FreeMonoid (CEvent Unit QX)) :
    o ∈ choiceObs (false : Bool) ch exitR exits storeE PE ↔ o = (.ok (PE_eq ▸ Sum.inl (Sum.inr PUnit.unit)), 1) := by
  obtain ⟨σ, hσ⟩ := step_S0 ch storeE
  rw [choiceObs_exit ch exitR rfl _ _ _ hσ rfl]
  exact obs_pure_iff (Φ := QX) (A := PE) (PE_eq ▸ Sum.inl (Sum.inr PUnit.unit)) o

/-- The immediate exit, as a tree: `X` (packed index `0`) with `inr ()`. -/
theorem choiceObs_immediate_eq (ch : Choice Unit QX) :
    choiceObs (false : Bool) ch exitR exits (upd (fun _ => .inl .unit) (N 10) (.inr .unit)) PE =
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs PE
        (pure (packedExitValue 0 (.inr .unit)) : Tree (Event QX (RAtom Unit QX)) (Value (RAtom Unit QX))) := by
  obtain ⟨σ, hσ⟩ := step_S0 ch storeE
  rw [choiceObs_exit ch exitR rfl _ _ _ hσ rfl]
  rfl

end Silmaril.Isotope.Bridge.NamedFlat.SilentExitExample
