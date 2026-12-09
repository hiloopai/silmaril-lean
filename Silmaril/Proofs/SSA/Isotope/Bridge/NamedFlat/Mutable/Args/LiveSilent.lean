module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveSilent.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentExit.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live

/-! # Proofs: selected live-outs with ranked silent rows -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open CFG.Cyclic.LiveOut (attach attachBody attachTerm)

universe w

section Transport

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {F : Type}

omit [DecidableEq V] [DecidableEq K] in
theorem targets_attachTerm (isExit : K → Bool) (names : K → List V) :
    ∀ t : CFG.Term V K F, (attachTerm isExit names t).targets = t.targets
  | .br _ _ => rfl
  | .case o x l y r => by
    simp only [attachTerm, CFG.Term.targets, targets_attachTerm isExit names l, targets_attachTerm isExit names r]

omit [DecidableEq V] [DecidableEq K] in
/-- **The live-out reads keep every jump target.** -/
theorem targets_attachBody (isExit : K → Bool) (names : K → List V) :
    ∀ b : CFG.Body V K F, (attachBody isExit names b).targets = b.targets
  | .term t => targets_attachTerm isExit names t
  | .let1 x o b => by simp only [attachBody, CFG.Body.targets, targets_attachBody isExit names b]
  | .let2 x y o b => by simp only [attachBody, CFG.Body.targets, targets_attachBody isExit names b]

omit [DecidableEq V] in
/-- Every row of the live-out table is the attached form of a source row. -/
theorem mem_attach_iff {names : K → List V} {g : CFG V K F} {item : K × CFG.Block V K F}
    (h : item ∈ (attach names g).blocks) : ∃ item' ∈ g.blocks, item'.1 = item.1 ∧
      item.2.body = attachBody (fun label => (g.blocks.lookup label).isNone) names item'.2.body := by
  simp only [attach, List.mem_map] at h
  obtain ⟨item', hm, rfl⟩ := h
  exact ⟨item', hm, rfl, rfl⟩

variable {α : Type} {source : CFG V K F} {regs : List (V × Ty α)} {p : V} {rank : K → Nat} {E : K → Bool}
  {names : K → List V}

/-- **The live-out attachment preserves the silent fragment**: the ranking,
the entry rows (pure-entry admissibility) and the entry. -/
def LiveSilentSource.toAttach (S : LiveSilentSource V K F source regs p rank E names) :
    SilentExitSource V K F (attach names source) regs p rank E where
  hparam item h := by
    obtain ⟨item', hm, -, hp⟩ := mem_attach names source h
    rw [← hp]
    exact S.hparam item' hm
  hregs := S.hregs
  hnodup := S.hnodup
  hrow item h := by
    obtain ⟨item', hm, -, hb⟩ := mem_attach_iff h
    rw [hb, oneRequest_attachBody, callFree_attachBody]
    exact S.hrow item' hm
  hrank item h hc ℓ hℓ item₂ h₂ hl hc₂ := by
    obtain ⟨item', hm, hl', hb⟩ := mem_attach_iff h
    obtain ⟨item₂', hm₂, hl₂, hb₂⟩ := mem_attach_iff h₂
    rw [hb, callFree_attachBody] at hc
    rw [hb, targets_attachBody] at hℓ
    rw [hb₂, callFree_attachBody] at hc₂
    rw [← hl']
    exact S.hrank item' hm hc ℓ hℓ item₂' hm₂ (hl₂.trans hl) hc₂
  hE item h he := by
    obtain ⟨item', hm, hl', hb⟩ := mem_attach_iff h
    rw [← hl'] at he
    obtain ⟨hc, hcl⟩ := S.hE item' hm he
    refine ⟨by rw [hb, callFree_attachBody]; exact hc, fun ℓ hℓ item₂ h₂ hl hc₂ => ?_⟩
    obtain ⟨item₂', hm₂, hl₂, hb₂⟩ := mem_attach_iff h₂
    rw [hb, targets_attachBody] at hℓ
    rw [hb₂, callFree_attachBody] at hc₂
    exact hcl ℓ hℓ item₂' hm₂ (hl₂.trans hl) hc₂
  entryLabel := S.entryLabel
  entryBlock := ⟨S.entryBlock.param, attachBody (fun label => (source.blocks.lookup label).isNone) names
    S.entryBlock.body⟩
  hentry := by
    simp [attach, S.hentry, attachBody, attachTerm, S.hlookup]
  hlookup := by
    rw [lookup_attach, S.hlookup]
    rfl
  hentryE item h hl hc := by
    obtain ⟨item', hm, hl', hb⟩ := mem_attach_iff h
    rw [hb, callFree_attachBody] at hc
    exact S.hentryE item' hm (hl'.trans hl) hc

/-- **The same-layout case.** A `SilentExitSource` whose live-out table has
the same register support is a `LiveSilentSource`. -/
def SilentExitSource.toLive (S : SilentExitSource V K F source regs p rank E)
    (hA : (CFG.Cyclic.Versioning.registers (attach names source)).filter (fun reg => decide (reg ≠ p)) =
      regs.map Prod.fst) :
    LiveSilentSource V K F source regs p rank E names where
  hparam := S.hparam
  hregs := hA
  hnodup := S.hnodup
  hrow := S.hrow
  hrank := S.hrank
  hE := S.hE
  entryLabel := S.entryLabel
  entryBlock := S.entryBlock
  hentry := S.hentry
  hlookup := S.hlookup
  hentryE := S.hentryE

end Transport

section Iff

open LambdaSSA.Region (packedExitType)
open LambdaSSA.Acyclic.FlatLetCase (RepairedRegionValidity isUC)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs : List (V × Ty α)}

/-- **Compiled validity with selected live-outs and ranked silent rows**,
from source certificates. -/
theorem LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {rank rank' : K → Nat} {E E' : K → Bool}
    {exits : List K} {D : Fin exits.length → Ty α} (fields : K → List (V × Ty α))
    (S : LiveSilentSource V K Φ source regs p rank E (liveNames fields))
    (S' : LiveSilentSource V K Φ source' regs p rank' E' (liveNames fields))
    (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
    {ptys : K → Ty α} (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (hP' : ∀ item ∈ source'.blocks, isUC (ptys item.1) = true)
    (P : Ty α) (he : ptys S.entryLabel = P) (he' : ptys S'.entryLabel = P)
    (ann ann' : V → Option (Ty α))
    (hsupp : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regs.map Prod.fst)
    (hsupp' : (CFG.Cyclic.Versioning.registers source').filter (fun reg => decide (reg ≠ p)) = regs.map Prod.fst)
    (hty : argsTypedD source exits regs ptys D ann = true) (hty' : argsTypedD source' exits regs ptys D ann' = true)
    (hinv : liveInvD source regs ptys fields ann = true) (hinv' : liveInvD source' regs ptys fields ann' = true)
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
  rw [SilentExitSource.compiledRegionValidity_iff_choiceObs hvis S.toAttach S'.toAttach hT hPa hPa' P he he' ann ann'
    (attach_typed_of S.hparam S.hregs hsupp hty hinv) (attach_typed_of S'.hparam S'.hregs hsupp' hty' hinv')
    accepted accepted' hg hg']
  simp only [choiceObs_attach]

end Iff

end Silmaril.Isotope.Bridge.NamedFlat
