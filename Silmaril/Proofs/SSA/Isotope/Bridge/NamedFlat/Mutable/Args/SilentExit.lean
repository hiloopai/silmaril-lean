module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentExit.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentEntry
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.SilentExit.Thms

/-! # Proofs: a ranked silent entry that may exit immediately -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (opFree prefixOneRequest targets isVal)

universe w

section Rows

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {Φ : Type} {source : CFG V K Φ} {exits : List K} {n : Nat}
  {names : Fin n → V}
  {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}

/-- **The entry rows on the compiled graph**, value code. -/
theorem compile_entryRowsX {E : K → Bool}
    (hrow : ∀ item ∈ source.blocks, item.2.body.oneRequest = true ∨ item.2.body.callFree = true)
    (hE : ∀ item ∈ source.blocks, E item.1 = true → item.2.body.callFree = true ∧
      ∀ ℓ ∈ item.2.body.targets, ∀ item' ∈ source.blocks, item'.1 = ℓ → item'.2.body.callFree = true →
        E ℓ = true)
    (accepted : compile source exits names = some g) :
    ∀ s, E ((CFG.Cyclic.Versioning.compile source).blocks[s]).1 = true →
      LambdaSSA.Acyclic.FlatLetCase.Flat.opFree (g.block s) = true ∧
      LambdaSSA.Acyclic.FlatLetCase.Flat.valCode (g.block s) = true ∧
      ∀ t ∈ targets (g.block s), LambdaSSA.Acyclic.FlatLetCase.Flat.opFree (g.block t) = true →
        E ((CFG.Cyclic.Versioning.compile source).blocks[t]).1 = true := by
  intro s hs
  obtain ⟨hsl, hget⟩ := compile_get (source := source) s
  rw [compile_label s] at hs
  obtain ⟨hc, hcl⟩ := hE _ (List.getElem_mem hsl) hs
  have hb := compile_block_body accepted s
  rw [hget] at hb
  refine ⟨?_, body_valCode _ _ _ (compileBlock_callFree source _ hc) hb, fun t ht htf => ?_⟩
  · rcases compile_rows hrow accepted s with h | h
    · exact h.1
    · exact (not_oneRequest_callFree _ h.2 hc).elim
  · have hℓ := compile_target_label accepted s ht
    obtain ⟨htl, hgett⟩ := compile_get (source := source) t
    rw [compile_label t] at hℓ ⊢
    exact hcl _ hℓ _ (List.getElem_mem htl) rfl (compile_silent hrow accepted t htf)

end Rows

section IffMain

open LambdaSSA.Region (packedExitType packedExitValue)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Acyclic.FlatLetCase (Body Witness RepairedRegionValidity IsEnum isUC)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv choicePrimitive)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs : List (V × Ty α)}
  {source : CFG V K Φ} {p : V} {rank : K → Nat} {E : K → Bool} {exits : List K} {ptys : K → Ty α}
  {P : Ty α} {D : Fin exits.length → Ty α} {ann : V → Option (Ty α)}

omit [HasTy Φ (Ty α)] [DecidableEq α] in
theorem SilentExitSource.inputs_enum (S : SilentExitSource V K Φ source regs p rank E)
    (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true) (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (he : ptys S.entryLabel = P) : ∀ i, IsEnum ((regsβ (entryIns p P regs)).get i) := fun i => by
  have hPu : isUC P = true := he ▸ hP _ (lookup_mem'' S.hlookup)
  have hTins : ∀ T ∈ (entryIns p P regs).map Prod.snd, isUC T = true := by
    intro T hm
    simp only [entryIns, List.map_cons, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact hPu
    · exact hT T hm
  simp only [regsβ, BoundCtx.get_ofFin]
  exact isUC_isEnum _ (hTins _ (List.getElem_mem _))

/-- The typing witness of the compiled graph. -/
noncomputable def SilentExitSource.witness (S : SilentExitSource V K Φ source regs p rank E)
    (he : ptys S.entryLabel = P) (hty : argsTypedD source exits regs ptys D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g) :
    Witness g (regsβ (entryIns p P regs)) (argsR source regs ptys) D :=
  have hspec := Classical.choose_spec (compile_entry_extG S.toArgsShape S.hentry S.hlookup P exits accepted)
  have hR : argsR source regs ptys (Classical.choose (compile_entry_extG S.toArgsShape S.hentry S.hlookup P exits
      accepted)) = LambdaSSA.Acyclic.FlatLetCase.argRowTy P (regs.map Prod.snd) := by
    rw [argsR_label hspec.1, he]
  have e : (regsβ (entryIns p P regs)).get ⟨0, by simp⟩ = P := by simp [regsβ]
  let d0 : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) (regsβ (entryIns p P regs))
      (.bv ⟨0, by simp⟩) P := e ▸ .bv
  let dc := Classical.choice (capPack_typed (Φ := Φ) (entryIns p P regs) (regs.map Prod.fst).length 1
    (by simp; omega))
  argsWitness S.toArgsShape exits ptys D ann hty (fun i => ((entryIns p P regs).map Prod.fst)[i])
    (regsβ (entryIns p P regs)) accepted hspec.2 (hR.symm ▸ .pair d0 dc)

omit [HasTy Φ (Ty α)] [DecidableEq α] in
/-- **The entry certificate on the compiled graph**, value code. -/
theorem SilentExitSource.entry_cert (S : SilentExitSource V K Φ source regs p rank E)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g) :
    LambdaSSA.Acyclic.FlatLetCase.Flat.valCode g.entry = true ∧
      ∀ t ∈ targets g.entry, LambdaSSA.Acyclic.FlatLetCase.Flat.opFree (g.block t) = true →
        E ((CFG.Cyclic.Versioning.compile source).blocks[t]).1 = true := by
  obtain ⟨hl, hE⟩ := Classical.choose_spec (compile_entry_extG S.toArgsShape S.hentry S.hlookup P exits accepted)
  rw [hE]
  refine ⟨?_, fun t ht htf => ?_⟩
  · simp [LambdaSSA.Acyclic.FlatLetCase.Flat.valCode, isVal, isVal_capPack]
  · simp only [targets, Fin.addCases_left, List.mem_singleton] at ht
    subst ht
    rw [hl]
    obtain ⟨hj, -⟩ := compile_get (source := source)
      (Classical.choose (compile_entry_extG S.toArgsShape S.hentry S.hlookup P exits accepted))
    have hlab := compile_label (source := source)
      (Classical.choose (compile_entry_extG S.toArgsShape S.hentry S.hlookup P exits accepted))
    rw [hl] at hlab
    exact S.hentryE _ (List.getElem_mem hj) hlab.symm (compile_silent S.hrow accepted _ htf)

/-- **The compiled iff with a ranked silent entry and immediate exits.** -/
theorem SilentExitSource.compiledRegionValidity_iff_choiceObs_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {rank rank' : K → Nat} {E E' : K → Bool}
    (S : SilentExitSource V K Φ source regs p rank E) (S' : SilentExitSource V K Φ source' regs p rank' E')
    {exits : List K} (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
    {ptys : K → Ty α} (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (hP' : ∀ item ∈ source'.blocks, isUC (ptys item.1) = true)
    (P : Ty α) (he : ptys S.entryLabel = P) (he' : ptys S'.entryLabel = P) {D : Fin exits.length → Ty α}
    (ann ann' : V → Option (Ty α))
    (hty : argsTypedD source exits regs ptys D ann = true) (hty' : argsTypedD source' exits regs ptys D ann' = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source').blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g)
    (accepted' : compile source' exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      ∀ ρ : BoundEnv (CVal α Φ) (regsβ (entryIns p P regs)),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (∀ i : Fin ((entryIns p P regs).map Prod.fst).length,
          (encEnv ρ i.val).map ULift.up = store ((entryIns p P regs).map Prod.fst)[i]) →
        (∀ i : Fin ((entryIns p P regs).map Prod.fst).length,
          (encEnv ρ i.val).map ULift.up = store' ((entryIns p P regs).map Prod.fst)[i]) →
        choiceObs pe ch source exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch source' exits store' (packedExitType (List.ofFn D)) := by
  let ins := entryIns p P regs
  have hnd : (ins.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨S.p_not_reg, S.hnodup⟩
  have hβ := S.inputs_enum hT hP he
  obtain ⟨hEv, hEt⟩ := S.entry_cert accepted
  obtain ⟨hEv', hEt'⟩ := S'.entry_cert accepted'
  let r := argsRet (pe := pe) (regs := regs) source ptys hP hT
  let r' := argsRet (pe := pe) (regs := regs) source' ptys hP' hT
  have key := LambdaSSA.Acyclic.FlatLetCase.Witness.regionValidity_iff_obs_reparam_silentExit hvis
    (S.witness he hty accepted) (S'.witness he' hty' accepted') hg hg' hβ
    (isEnum_argsR₂ source ptys hP hT) (isEnum_argsR₂ source' ptys hP' hT)
    (fun j => (r j).enc) (fun j => (r j).dec) (fun j => (r j).encD) (fun j => (r j).decD) (fun j => (r j).ret)
    (fun j => (r j).encF) (fun j => (r j).decF)
    (fun j => (r' j).enc) (fun j => (r' j).dec) (fun j => (r' j).encD) (fun j => (r' j).decD)
    (fun j => (r' j).ret) (fun j => (r' j).encF) (fun j => (r' j).decF)
    (fun j => rank ((CFG.Cyclic.Versioning.compile source).blocks[j]).1)
    (fun k => (compile_rows S.hrow accepted k).imp And.left And.left)
    (compile_rank rank S.hrow S.hrank accepted)
    (fun j => rank' ((CFG.Cyclic.Versioning.compile source').blocks[j]).1)
    (fun k => (compile_rows S'.hrow accepted' k).imp And.left And.left)
    (compile_rank rank' S'.hrow S'.hrank accepted')
    (fun j => E ((CFG.Cyclic.Versioning.compile source).blocks[j]).1 = true)
    (compile_entryRowsX S.hrow S.hE accepted) hEv hEt
    (fun j => E' ((CFG.Cyclic.Versioning.compile source').blocks[j]).1 = true)
    (compile_entryRowsX S'.hrow S'.hE accepted') hEv' hEt'
  have hinj : Function.Injective (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i]) :=
    fun i j e => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp e)
  have e : ∀ ch (ρ : BoundEnv (CVal α Φ) (regsβ ins)) (store store' : V → Value (ULift.{1} (RAtom α Φ))),
      (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i]) →
      (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) →
      (choiceObs pe ch source exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch source' exits store' (packedExitType (List.ofFn D)) ↔
        LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs (packedExitType (List.ofFn D))
            ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out =>
              pure (packedExitValue out.1 out.2) :
              Silmaril.Elgot.ITree.Tree (Event Φ (RAtom α Φ)) (Value (RAtom α Φ)))) =
          LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs (packedExitType (List.ofFn D))
            ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out =>
              pure (packedExitValue out.1 out.2) :
              Silmaril.Elgot.ITree.Tree (Event Φ (RAtom α Φ)) (Value (RAtom α Φ))))) := by
    intro ch ρ store store' hs hs'
    unfold choiceObs
    rw [choiceRun_eq_versioned' ch source exits _ accepted store (encEnv ρ) hs,
      choiceRun_eq_versioned' ch source' exits _ accepted' store' (encEnv ρ) hs']
  rw [key]
  constructor
  · intro h ch htot ρ store store' hs hs'
    exact (e ch ρ store store' hs hs').mpr (h ch htot ρ)
  · intro h ch htot ρ
    exact (e ch ρ _ _ (storeOf_inputs hinj ρ) (storeOf_inputs hinj ρ)).mp
      (h ch htot ρ _ _ (storeOf_inputs hinj ρ) (storeOf_inputs hinj ρ))

end IffMain

end Silmaril.Isotope.Bridge.NamedFlat
