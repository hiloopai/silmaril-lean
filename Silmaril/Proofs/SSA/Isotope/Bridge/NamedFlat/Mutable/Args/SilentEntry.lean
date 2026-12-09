module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentEntry.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Silent
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.SilentEntry.Thms

/-! # Proofs: a ranked silent entry row -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (opFree prefixOneRequest targets isVal)

universe w

section Elab

variable {V K : Type w} [DecidableEq V] {F : Type}

omit [DecidableEq V] in
theorem value_isVal {n : Nat} (names : Names V n) :
    ∀ (v : Val V) {a : LetCase.LocallyNameless.Tm Empty F n}, value names v = some a → isVal a = true
  | .var x, a, h => by
    simp only [value, Option.map_eq_some_iff] at h
    obtain ⟨i, -, rfl⟩ := h
    rfl
  | .unit, a, h => by
    simp only [value, Option.some.injEq] at h
    subst h
    rfl
  | .pair l r, a, h => by
    simp only [value, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp [isVal, value_isVal names l hx, value_isVal names r hy]

omit [DecidableEq V] in
theorem operand_isVal {n : Nat} (names : Names V n) :
    ∀ (o : Op V F), o.callFree = true → ∀ {a : LetCase.LocallyNameless.Tm Empty F n}, operand names o = some a →
      isVal a = true
  | .val v, _, a, h => value_isVal names v h
  | .inl v, _, a, h => by
    simp only [operand, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    show isVal b = true
    exact value_isVal names v hb
  | .inr v, _, a, h => by
    simp only [operand, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    show isVal b = true
    exact value_isVal names v hb
  | .app _ _, hc, _, _ => by simp [Op.callFree] at hc
  | .abort _, _, _, h => by simp [operand] at h

theorem term_valCode {labels : Nat} (index : K → Option (Fin labels)) :
    ∀ {n : Nat} (names : Names V n) (τ : CFG.Term V K F), τ.callFree = true →
      ∀ {f : LambdaSSA.Flat F labels n}, term index names τ = some f →
        LambdaSSA.Acyclic.FlatLetCase.Flat.valCode f = true
  | _, names, .br _ arg, _, f, h => by
    simp only [term, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨i, -, a, ha, rfl⟩ := h
    exact value_isVal names arg ha
  | _, names, .case o x t y u, hc, f, h => by
    simp only [CFG.Term.callFree, Bool.and_eq_true] at hc
    simp only [term, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨d, hd, l, hl, r, hr, rfl⟩ := h
    simp [LambdaSSA.Acyclic.FlatLetCase.Flat.valCode, operand_isVal names o hc.1.1 hd,
      term_valCode index _ t hc.1.2 hl, term_valCode index _ u hc.2 hr]

/-- **Elaborated call-free code is value code.** -/
theorem body_valCode {labels : Nat} (index : K → Option (Fin labels)) :
    ∀ {n : Nat} (names : Names V n) (β : CFG.Body V K F), β.callFree = true →
      ∀ {f : LambdaSSA.Flat F labels n}, body index names β = some f →
        LambdaSSA.Acyclic.FlatLetCase.Flat.valCode f = true
  | _, names, .term τ, hc, f, h => term_valCode index names τ hc h
  | _, names, .let1 x o β, hc, f, h => by
    simp only [CFG.Body.callFree, Bool.and_eq_true] at hc
    simp only [body, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, k, hk, rfl⟩ := h
    simp [LambdaSSA.Acyclic.FlatLetCase.Flat.valCode, operand_isVal names o hc.1 ha, body_valCode index _ β hc.2 hk]
  | _, names, .let2 x y o β, hc, f, h => by
    simp only [CFG.Body.callFree, Bool.and_eq_true] at hc
    simp only [body, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, k, hk, rfl⟩ := h
    simp [LambdaSSA.Acyclic.FlatLetCase.Flat.valCode, operand_isVal names o hc.1 ha, body_valCode index _ β hc.2 hk]

theorem term_rowsOnly {nb ne : Nat} (index : K → Option (Fin (nb + ne))) :
    ∀ {n : Nat} (names : Names V n) (τ : CFG.Term V K F), (∀ ℓ ∈ τ.targets, ∀ i, index ℓ = some i → i.val < nb) →
      ∀ {f : LambdaSSA.Flat F (nb + ne) n}, term index names τ = some f →
        LambdaSSA.Acyclic.FlatLetCase.Flat.rowsOnly f = true
  | _, names, .br ℓ arg, hi, f, h => by
    simp only [term, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨i, hii, a, -, rfl⟩ := h
    simpa [LambdaSSA.Acyclic.FlatLetCase.Flat.rowsOnly] using hi ℓ (by simp [CFG.Term.targets]) i hii
  | _, names, .case o x t y u, hi, f, h => by
    simp only [term, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨d, -, l, hl, r, hr, rfl⟩ := h
    simp only [LambdaSSA.Acyclic.FlatLetCase.Flat.rowsOnly, Bool.and_eq_true]
    exact ⟨term_rowsOnly index _ t (fun ℓ hℓ => hi ℓ (by simp [CFG.Term.targets, hℓ])) hl,
      term_rowsOnly index _ u (fun ℓ hℓ => hi ℓ (by simp [CFG.Term.targets, hℓ])) hr⟩

/-- **Elaborated code jumping only to block labels jumps only to rows.** -/
theorem body_rowsOnly {nb ne : Nat} (index : K → Option (Fin (nb + ne))) :
    ∀ {n : Nat} (names : Names V n) (β : CFG.Body V K F), (∀ ℓ ∈ β.targets, ∀ i, index ℓ = some i → i.val < nb) →
      ∀ {f : LambdaSSA.Flat F (nb + ne) n}, body index names β = some f →
        LambdaSSA.Acyclic.FlatLetCase.Flat.rowsOnly f = true
  | _, names, .term τ, hi, f, h => term_rowsOnly index names τ hi h
  | _, names, .let1 x o β, hi, f, h => by
    simp only [body, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, k, hk, rfl⟩ := h
    show LambdaSSA.Acyclic.FlatLetCase.Flat.rowsOnly k = true
    exact body_rowsOnly index _ β hi hk
  | _, names, .let2 x y o β, hi, f, h => by
    simp only [body, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, k, hk, rfl⟩ := h
    show LambdaSSA.Acyclic.FlatLetCase.Flat.rowsOnly k = true
    exact body_rowsOnly index _ β hi hk

end Elab

section Rows

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {Φ : Type} {source : CFG V K Φ} {exits : List K} {n : Nat}
  {names : Fin n → V}
  {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}

/-- A block label numbers a row. -/
theorem labelIndex_row {ℓ : K} (hℓ : ∃ item ∈ source.blocks, item.1 = ℓ)
    (i : Fin ((CFG.Cyclic.Versioning.compile source).blocks.length + exits.length))
    (h : labelIndex (CFG.Cyclic.Versioning.compile source).blocks exits ℓ = some i) :
    i.val < (CFG.Cyclic.Versioning.compile source).blocks.length := by
  unfold labelIndex at h
  split at h
  · rename_i j _
    rw [← Option.some.inj h]
    simp
  · rename_i hnone
    exfalso
    obtain ⟨item, hm, rfl⟩ := hℓ
    have hmem : (item.1, CFG.Cyclic.Versioning.compileBlock source item.2) ∈
        (CFG.Cyclic.Versioning.compile source).blocks := by
      simp only [CFG.Cyclic.Versioning.compile, List.mem_map]
      exact ⟨item, hm, rfl⟩
    exact List.findFinIdx?_eq_none_iff.mp hnone _ hmem (by simp)

/-- The label of a compiled row's target is a source jump label of the row. -/
theorem compile_target_label (accepted : compile source exits names = some g)
    (s : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) {t : Fin (CFG.Cyclic.Versioning.compile source).blocks.length}
    (ht : t ∈ targets (g.block s)) :
    ((CFG.Cyclic.Versioning.compile source).blocks[t]).1 ∈ (source.blocks[s.val]'(compile_get s).1).2.body.targets := by
  obtain ⟨hsl, hget⟩ := compile_get (source := source) s
  have hb := compile_block_body accepted s
  obtain ⟨ℓ, hℓ, i, hi, hiv⟩ := body_targets _ _ _ hb t ht
  rw [hget, compileBlock_targets] at hℓ
  unfold labelIndex at hi
  split at hi
  · rename_i idx hidx
    have hlab : ℓ = ((CFG.Cyclic.Versioning.compile source).blocks[idx]).1 :=
      beq_iff_eq.mp (List.findFinIdx?_eq_some_iff.mp hidx).1
    have hidxt : idx = t := Fin.ext (by rw [← hiv, ← Option.some.inj hi]; rfl)
    subst hidxt
    rw [← hlab]
    exact hℓ
  · obtain ⟨e, -, he⟩ := Option.map_eq_some_iff.mp hi
    have := t.isLt
    have : i.val ≥ (CFG.Cyclic.Versioning.compile source).blocks.length := by rw [← he]; simp
    omega

theorem compile_label (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) :
    ((CFG.Cyclic.Versioning.compile source).blocks[j]).1 = (source.blocks[j.val]'(compile_get j).1).1 := by
  obtain ⟨hj, hget⟩ := compile_get (source := source) j
  exact congrArg Prod.fst hget

omit [DecidableEq V] [DecidableEq K] in
theorem not_oneRequest_callFree (b : CFG.Body V K Φ) (h1 : b.oneRequest = true) (h2 : b.callFree = true) : False := by
  match b, h1, h2 with
  | .let1 _ (.app _ _) _, _, h2 => simp [CFG.Body.callFree, Op.callFree] at h2

/-- **The entry rows on the compiled graph.** -/
theorem compile_entryRows {E : K → Bool}
    (hrow : ∀ item ∈ source.blocks, item.2.body.oneRequest = true ∨ item.2.body.callFree = true)
    (hE : ∀ item ∈ source.blocks, E item.1 = true → item.2.body.callFree = true ∧
      (∀ ℓ ∈ item.2.body.targets, ∃ item' ∈ source.blocks, item'.1 = ℓ) ∧
      ∀ ℓ ∈ item.2.body.targets, ∀ item' ∈ source.blocks, item'.1 = ℓ → item'.2.body.callFree = true →
        E ℓ = true)
    (accepted : compile source exits names = some g) :
    ∀ s, E ((CFG.Cyclic.Versioning.compile source).blocks[s]).1 = true →
      LambdaSSA.Acyclic.FlatLetCase.Flat.opFree (g.block s) = true ∧
      LambdaSSA.Acyclic.FlatLetCase.Flat.valCode (g.block s) = true ∧
      LambdaSSA.Acyclic.FlatLetCase.Flat.rowsOnly (g.block s) = true ∧
      ∀ t ∈ targets (g.block s), LambdaSSA.Acyclic.FlatLetCase.Flat.opFree (g.block t) = true →
        E ((CFG.Cyclic.Versioning.compile source).blocks[t]).1 = true := by
  intro s hs
  obtain ⟨hsl, hget⟩ := compile_get (source := source) s
  rw [compile_label s] at hs
  obtain ⟨hc, hlab, hcl⟩ := hE _ (List.getElem_mem hsl) hs
  have hb := compile_block_body accepted s
  rw [hget] at hb
  refine ⟨?_, body_valCode _ _ _ (compileBlock_callFree source _ hc) hb, ?_, fun t ht htf => ?_⟩
  · rcases compile_rows hrow accepted s with h | h
    · exact h.1
    · exact (not_oneRequest_callFree _ h.2 hc).elim
  · refine body_rowsOnly _ _ _ (fun ℓ hℓ i hi => ?_) hb
    rw [compileBlock_targets] at hℓ
    exact labelIndex_row (hlab ℓ hℓ) i hi
  · have hℓ := compile_target_label accepted s ht
    obtain ⟨htl, hgett⟩ := compile_get (source := source) t
    rw [compile_label t] at hℓ ⊢
    exact hcl _ hℓ _ (List.getElem_mem htl) rfl (compile_silent hrow accepted t htf)

end Rows

section IffMain

open LambdaSSA.Region (packedExitType packedExitValue)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Acyclic.FlatLetCase (Body Witness RepairedRegionValidity IsEnum isUC silentOrder valσ valDS
  opFree_valσ obs_specialize' silent_spec' entry_spec' silent_entry_contract' isVal_valTm' graphTm)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv choicePrimitive)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs : List (V × Ty α)}

omit [DecidableEq V] [DecidableEq K] [HasTy Φ (Ty α)] [HasEff Φ ε] [DecidableEq α] in
theorem isVal_capPack {m : Nat} : ∀ (len off : Nat) (h : off + len ≤ m), isVal (capPack (Φ := Φ) off len h) = true
  | 0, _, _ => rfl
  | len + 1, off, h => by simp [capPack, isVal, isVal_capPack len (off + 1)]

variable {source : CFG V K Φ} {p : V} {rank : K → Nat} {E : K → Bool} {exits : List K} {ptys : K → Ty α}
  {P : Ty α} {D : Fin exits.length → Ty α} {ann : V → Option (Ty α)}

omit [HasTy Φ (Ty α)] [DecidableEq α] in
theorem SilentEntrySource.inputs_enum (S : SilentEntrySource V K Φ source regs p rank E)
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
noncomputable def SilentEntrySource.witness (S : SilentEntrySource V K Φ source regs p rank E)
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
/-- **The entry certificate on the compiled graph.** -/
theorem SilentEntrySource.entry_cert (S : SilentEntrySource V K Φ source regs p rank E)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g) :
    LambdaSSA.Acyclic.FlatLetCase.Flat.valCode g.entry = true ∧
      LambdaSSA.Acyclic.FlatLetCase.Flat.rowsOnly g.entry = true ∧
      ∀ t ∈ targets g.entry, LambdaSSA.Acyclic.FlatLetCase.Flat.opFree (g.block t) = true →
        E ((CFG.Cyclic.Versioning.compile source).blocks[t]).1 = true := by
  obtain ⟨hl, hE⟩ := Classical.choose_spec (compile_entry_extG S.toArgsShape S.hentry S.hlookup P exits accepted)
  rw [hE]
  refine ⟨?_, by simp [LambdaSSA.Acyclic.FlatLetCase.Flat.rowsOnly], fun t ht htf => ?_⟩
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

/-- **The compiled iff with a ranked silent entry.** -/
theorem SilentEntrySource.compiledRegionValidity_iff_choiceObs_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {rank rank' : K → Nat} {E E' : K → Bool}
    (S : SilentEntrySource V K Φ source regs p rank E) (S' : SilentEntrySource V K Φ source' regs p rank' E')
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
  obtain ⟨hEv, hEr, hEt⟩ := S.entry_cert accepted
  obtain ⟨hEv', hEr', hEt'⟩ := S'.entry_cert accepted'
  let r := argsRet (pe := pe) (regs := regs) source ptys hP hT
  let r' := argsRet (pe := pe) (regs := regs) source' ptys hP' hT
  have key := LambdaSSA.Acyclic.FlatLetCase.Witness.regionValidity_iff_obs_reparam_silentEntry hvis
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
    (compile_entryRows S.hrow S.hE accepted) hEv hEr hEt
    (fun j => E' ((CFG.Cyclic.Versioning.compile source').blocks[j]).1 = true)
    (compile_entryRows S'.hrow S'.hE accepted') hEv' hEr' hEt'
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

/-- **The derivable contraction with a silent entry**, per valuation: the
compiled graph is derivably the contracted graph entered by one jump to a
visible row. -/
theorem SilentEntrySource.contract_entry_proof (S : SilentEntrySource V K Φ source regs p rank E)
    (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true) (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (he : ptys S.entryLabel = P) (hty : argsTypedD source exits regs ptys D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g)
    (ρ : BoundEnv (CVal α Φ) (regsβ (entryIns p P regs))) :
    ∃ (i : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) (v : LetCase.LocallyNameless.Tm Empty Φ 0),
      (source.blocks[i.val]'(compile_get i).1).2.body.oneRequest = true ∧ isVal v = true ∧
      LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
        (graphTm (g.bsubst (valσ (regsβ (entryIns p P regs)) ρ)) (argsR source regs ptys))
        (graphTm ⟨.br (Fin.castAdd exits.length i) v, ((g.bsubst (valσ (regsβ (entryIns p P regs)) ρ)).inlineRowsAll
          (silentOrder (g.bsubst (valσ (regsβ (entryIns p P regs)) ρ))
            fun j => rank ((CFG.Cyclic.Versioning.compile source).blocks[j]).1)).block⟩ (argsR source regs ptys))
        (packedExitType (List.ofFn D)) := by
  have hβ := S.inputs_enum hT hP he
  have hrow := fun k => (compile_rows S.hrow accepted k).imp And.left And.left
  obtain ⟨hGr, hGrow⟩ := silent_spec' (opFree_valσ _ ρ) _ hrow (compile_rank rank S.hrow S.hrank accepted)
  obtain ⟨hEv, hEr, hEt⟩ := S.entry_cert accepted
  obtain ⟨hEsρ, hEvρ, hErρ, hEtρ⟩ := entry_spec' (opFree_valσ _ ρ) (fun j => isVal_valTm' _ _) hrow
    (fun j => E ((CFG.Cyclic.Versioning.compile source).blocks[j]).1 = true)
    (compile_entryRows S.hrow S.hE accepted) hEv hEr hEt
  obtain ⟨i, v, hvi, hvv, Eq⟩ := silent_entry_contract' (pe := pe) ((S.witness he hty accepted).bsubst (valDS _ hβ ρ)) _
    hGr hGrow _ hEsρ hEvρ hErρ hEtρ
  refine ⟨i, v, ?_, hvv, Eq⟩
  rw [LambdaSSA.Acyclic.FlatLetCase.opFree_spec' (opFree_valσ _ ρ) hrow] at hvi
  rcases compile_rows S.hrow accepted i with h | h
  · rw [h.1] at hvi; cases hvi
  · exact h.2

end IffMain

end Silmaril.Isotope.Bridge.NamedFlat
