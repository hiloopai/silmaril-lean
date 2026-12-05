module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.LiveOut.Thms
import Silmaril.Semantics.ITree.Thms

/-! # Proofs: selected live-outs at the exits -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open CFG.Cyclic.LiveOut (attach attachBody attachTerm project)

universe w

section Transport

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {F : Type}

omit [DecidableEq V] [DecidableEq K] in
theorem callFree_attachTerm (isExit : K → Bool) (names : K → List V) :
    ∀ t : CFG.Term V K F, (attachTerm isExit names t).callFree = t.callFree
  | .br _ _ => rfl
  | .case o x l y r => by
    simp only [attachTerm, CFG.Term.callFree, callFree_attachTerm isExit names l, callFree_attachTerm isExit names r]

omit [DecidableEq V] [DecidableEq K] in
theorem callFree_attachBody (isExit : K → Bool) (names : K → List V) :
    ∀ b : CFG.Body V K F, (attachBody isExit names b).callFree = b.callFree
  | .term t => callFree_attachTerm isExit names t
  | .let1 x o b => by simp only [attachBody, CFG.Body.callFree, callFree_attachBody isExit names b]
  | .let2 x y o b => by simp only [attachBody, CFG.Body.callFree, callFree_attachBody isExit names b]

omit [DecidableEq V] [DecidableEq K] in
theorem oneRequest_attachBody (isExit : K → Bool) (names : K → List V) :
    ∀ b : CFG.Body V K F, (attachBody isExit names b).oneRequest = b.oneRequest
  | .term _ => rfl
  | .let2 _ _ _ _ => rfl
  | .let1 x o b => by cases o <;> simp [attachBody, CFG.Body.oneRequest, callFree_attachBody]

omit [DecidableEq V] in
/-- **One-request rows survive the live-out reads.** -/
theorem oneRequestBlocks_attach (names : K → List V) (g : CFG V K F) :
    (attach names g).oneRequestBlocks = g.oneRequestBlocks := by
  simp [attach, CFG.oneRequestBlocks, Function.comp_def, oneRequest_attachBody]

omit [DecidableEq V] in
theorem lookup_map_snd {B C : Type w} (f : B → C) :
    ∀ (l : List (K × B)) (k : K), (l.map fun item => (item.1, f item.2)).lookup k = (l.lookup k).map f
  | [], _ => rfl
  | (k', b) :: l, k => by
    by_cases h : k = k'
    · subst h
      simp [List.lookup]
    · have hb : (k == k') = false := beq_false_of_ne h
      simp [List.lookup, hb, lookup_map_snd f l k]

omit [DecidableEq V] in
/-- Every row of the live-out table is a source row with the same label and
formal. -/
theorem mem_attach (names : K → List V) (g : CFG V K F) {item : K × CFG.Block V K F}
    (h : item ∈ (attach names g).blocks) : ∃ item' ∈ g.blocks, item'.1 = item.1 ∧ item'.2.param = item.2.param := by
  simp only [attach, List.mem_map] at h
  obtain ⟨item', hm, rfl⟩ := h
  exact ⟨item', hm, rfl, rfl⟩

variable {α : Type} {source : CFG V K F} {regs : List (V × Ty α)} {p : V} {names : K → List V}

/-- **The live-out table satisfies the external-entry layout.** -/
def LiveSource.toEntry (S : LiveSource V K F source regs p names) :
    EntrySource V K F (attach names source) regs p where
  hone := (oneRequestBlocks_attach names source).trans S.hone
  hparam item h := by
    obtain ⟨item', hm, -, hp⟩ := mem_attach names source h
    rw [← hp]
    exact S.hparam item' hm
  hregs := S.hregs
  hnodup := S.hnodup
  entryLabel := S.entryLabel
  entryBlock := ⟨S.entryBlock.param, attachBody (fun label => (source.blocks.lookup label).isNone) names
    S.entryBlock.body⟩
  hentry := by
    simp [attach, S.hentry, attachBody, attachTerm, S.hlookup]
  hlookup := by
    simp only [attach]
    rw [lookup_map_snd (fun b : CFG.Block V K F =>
      (⟨b.param, attachBody (fun label => (source.blocks.lookup label).isNone) names b.body⟩ : CFG.Block V K F)),
      S.hlookup]
    rfl

end Transport

section Observe

open LambdaSSA.Semantics.Interaction (mapTree mapTransfer liftPrim Event)
open LambdaSSA.Region (packedExitValue)
open LetCase.Structural.Finite.Stop.PureAtom (Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive)

theorem packVal_congr {V : Type w} {F : Type} {M : Type w → Type w} {α : Type w} (m : Model F M α) {σ σ' : V → α} :
    ∀ (xs : List V), (∀ x ∈ xs, σ x = σ' x) → Version.packVal m σ xs = Version.packVal m σ' xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [Version.packVal, h x List.mem_cons_self,
      packVal_congr m xs fun y hy => h y (List.mem_cons_of_mem x hy)]

/-- **Unselected registers are not observed**: the observed projection of an
exit depends only on its label, its original payload and the selected final
values. -/
theorem obs_project_congr {V K : Type w} {F : Type} {M : Type w → Type w} {α : Type w} (m : Model F M α)
    (names : K → List V) {t t' : CFG.Cyclic.Transfer V K α} (h₁ : t.1 = t'.1) (h₂ : t.2.1 = t'.2.1)
    (h₃ : ∀ x ∈ names t.1, t.2.2 x = t'.2.2 x) :
    Silmaril.SSA.LambdaRTL.obs (project m names t) = Silmaril.SSA.LambdaRTL.obs (project m names t') := by
  obtain ⟨k, v, σ⟩ := t
  obtain ⟨k', v', σ'⟩ := t'
  simp only at h₁ h₂ h₃
  subst h₁ h₂
  simp only [project, Silmaril.SSA.LambdaRTL.obs, packVal_congr m (names k) h₃]

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- **The live-out table's run is the original run with projected exits.** -/
theorem choiceRun_attach (pe : ε) (ch : Choice α Φ) (graph : CFG V K Φ) (exits : List K) (names : K → List V)
    (store : V → Value (ULift.{1} (RAtom α Φ))) :
    choiceRun pe ch (attach names graph) exits store = choiceRunLive pe ch graph exits names store := by
  unfold choiceRun choiceRunLive
  rw [CFG.Cyclic.LiveOut.run_project]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]

theorem choiceObs_attach (pe : ε) (ch : Choice α Φ) (graph : CFG V K Φ) (exits : List K) (names : K → List V)
    (store : V → Value (ULift.{1} (RAtom α Φ))) (D : Ty α) :
    choiceObs pe ch (attach names graph) exits store D = choiceObsLive pe ch graph exits names store D := by
  unfold choiceObs choiceObsLive
  rw [choiceRun_attach]

end Observe

section Iff

open LambdaSSA.Region (packedExitType)
open LambdaSSA.Acyclic.FlatLetCase (RepairedRegionValidity isUC)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs : List (V × Ty α)}

/-- **Compiled validity with selected live-outs.** -/
theorem LiveSource.compiledRegionValidity_iff_choiceObsLive_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {exits : List K} {D : Fin exits.length → Ty α}
    (fields : K → List (V × Ty α))
    (S : LiveSource V K Φ source regs p (liveNames fields)) (S' : LiveSource V K Φ source' regs p (liveNames fields))
    (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
    {ptys : K → Ty α} (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (hP' : ∀ item ∈ source'.blocks, isUC (ptys item.1) = true)
    (P : Ty α) (he : ptys S.entryLabel = P) (he' : ptys S'.entryLabel = P)
    (ann ann' : V → Option (Ty α))
    (hty : argsTypedD (attach (liveNames fields) source) exits regs ptys (liveD exits D fields) ann = true)
    (hty' : argsTypedD (attach (liveNames fields) source') exits regs ptys (liveD exits D fields) ann' = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile (attach (liveNames fields) source)).blocks.length
      exits.length ((entryIns p P regs).map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile (attach (liveNames fields) source')).blocks.length
      exits.length ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) source) exits
      (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) source') exits
      (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g.erase (List.ofFn (liveD exits D fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g'.erase (List.ofFn (liveD exits D fields))) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      ∀ ρ : BoundEnv (CVal α Φ) (regsβ (entryIns p P regs)),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (∀ i : Fin ((entryIns p P regs).map Prod.fst).length,
          (encEnv ρ i.val).map ULift.up = store ((entryIns p P regs).map Prod.fst)[i]) →
        (∀ i : Fin ((entryIns p P regs).map Prod.fst).length,
          (encEnv ρ i.val).map ULift.up = store' ((entryIns p P regs).map Prod.fst)[i]) →
        choiceObsLive pe ch source exits (liveNames fields) store (packedExitType (List.ofFn (liveD exits D fields))) =
          choiceObsLive pe ch source' exits (liveNames fields) store'
            (packedExitType (List.ofFn (liveD exits D fields))) := by
  have hPa : ∀ item ∈ (attach (liveNames fields) source).blocks, isUC (ptys item.1) = true := fun item h => by
    obtain ⟨item', hm, hl, -⟩ := mem_attach _ source h
    rw [← hl]
    exact hP item' hm
  have hPa' : ∀ item ∈ (attach (liveNames fields) source').blocks, isUC (ptys item.1) = true := fun item h => by
    obtain ⟨item', hm, hl, -⟩ := mem_attach _ source' h
    rw [← hl]
    exact hP' item' hm
  rw [EntrySource.compiledRegionValidity_iff_choiceObs hvis S.toEntry S'.toEntry hT hPa hPa' P he he' ann ann'
    hty hty' accepted accepted' hg hg']
  simp only [choiceObs_attach]

end Iff

end Silmaril.Isotope.Bridge.NamedFlat
