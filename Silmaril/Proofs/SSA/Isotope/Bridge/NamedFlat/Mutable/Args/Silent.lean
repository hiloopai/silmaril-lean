module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Silent.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Silent.Thms

/-! # Proofs: silent forwarding rows -/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL

universe v w

variable {V K : Type w} {F : Type v} [DecidableEq V] [DecidableEq K]

theorem term_version_targets : ∀ (τ : CFG.Term V K F) (lenv : K → Option (List V)) (live : List V)
    (cur : V → Nat) (d : Nat) {t' : CFG.Term (V × Nat) K F},
      CFG.Term.ofRegion? (Version.version lenv live cur d τ.toRegion) = some t' → t'.targets = τ.targets
  | .br ℓ a, lenv, _, cur, _, t', h => by
    simp only [CFG.Term.toRegion, Version.version] at h
    split at h <;> (simp only [CFG.Term.ofRegion?, Option.some.injEq] at h; subst h; rfl)
  | .case o x t y u, lenv, live, cur, d, t', h => by
    simp only [CFG.Term.toRegion, Version.version, CFG.Term.ofRegion?, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨l, hl, r, hr, rfl⟩ := h
    simp [CFG.Term.targets, term_version_targets t _ _ _ _ hl, term_version_targets u _ _ _ _ hr]

theorem body_version_targets : ∀ (b : CFG.Body V K F) (lenv : K → Option (List V)) (live : List V)
    (cur : V → Nat) (d : Nat) {b' : CFG.Body (V × Nat) K F},
      CFG.Body.ofRegion? (Version.version lenv live cur d b.toRegion) = some b' → b'.targets = b.targets
  | .let1 x o β, lenv, live, cur, d, b', h => by
    simp only [CFG.Body.toRegion, Version.version, CFG.Body.ofRegion?, Option.map_eq_some_iff] at h
    obtain ⟨β', hβ, rfl⟩ := h
    simp [CFG.Body.targets, body_version_targets β _ _ _ _ hβ]
  | .let2 x y o β, lenv, live, cur, d, b', h => by
    simp only [CFG.Body.toRegion, Version.version, CFG.Body.ofRegion?, Option.map_eq_some_iff] at h
    obtain ⟨β', hβ, rfl⟩ := h
    simp [CFG.Body.targets, body_version_targets β _ _ _ _ hβ]
  | .term (.br ℓ a), lenv, live, cur, d, b', h => by
    simp only [CFG.Body.toRegion, CFG.Term.toRegion, Version.version] at h
    split at h <;> (simp only [CFG.Body.ofRegion?, CFG.Term.ofRegion?, Option.map_some,
      Option.some.injEq] at h; subst h; rfl)
  | .term (.case o x t y u), lenv, live, cur, d, b', h => by
    simp only [CFG.Body.toRegion, CFG.Term.toRegion, Version.version, CFG.Body.ofRegion?,
      Option.map_eq_some_iff] at h
    obtain ⟨τ', hτ, rfl⟩ := h
    exact term_version_targets (.case o x t y u) lenv live cur d hτ

end Silmaril.SSA.LambdaRTL

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (opFree prefixOneRequest targets)

universe w

section Versioned

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {Φ : Type}

omit [DecidableEq V] [DecidableEq K] in
theorem unpackB_targets : ∀ (ys : List V) (src : V × Nat) (d : Nat) (B : CFG.Body (V × Nat) K Φ),
    (unpackB ys src d B).targets = B.targets
  | [], _, _, _ => rfl
  | y :: ys, src, d, B => by simp only [unpackB, CFG.Body.targets, unpackB_targets ys _ _ B]

omit [DecidableEq V] [DecidableEq K] in
theorem unpackB_callFree : ∀ (ys : List V) (src : V × Nat) (d : Nat) (B : CFG.Body (V × Nat) K Φ),
    (unpackB ys src d B).callFree = B.callFree
  | [], _, _, _ => rfl
  | y :: ys, src, d, B => by simp [unpackB, CFG.Body.callFree, Op.callFree, unpackB_callFree ys _ _ B]

/-- **A versioned row keeps its block's jump labels.** -/
theorem compileBlock_targets (graph : CFG V K Φ) (b : CFG.Block V K Φ) :
    (CFG.Cyclic.Versioning.compileBlock graph b).body.targets = b.body.targets := by
  simp only [CFG.Cyclic.Versioning.compileBlock, CFG.Cyclic.Versioning.compileBlockWith, unpackBody_eq,
    CFG.Body.targets, unpackB_targets]
  exact body_version_targets _ _ _ _ _ (Option.some_get _).symm

/-- **A versioned silent row is call-free.** -/
theorem compileBlock_callFree (graph : CFG V K Φ) (b : CFG.Block V K Φ) (h : b.body.callFree = true) :
    (CFG.Cyclic.Versioning.compileBlock graph b).body.callFree = true := by
  simp only [CFG.Cyclic.Versioning.compileBlock, CFG.Cyclic.Versioning.compileBlockWith, unpackBody_eq,
    CFG.Body.callFree, Op.callFree, unpackB_callFree, Bool.true_and]
  exact body_version_callFree _ _ _ _ _ h (Option.some_get _).symm

end Versioned

section Elab

variable {V K : Type w} [DecidableEq V] {F : Type}

/-- **Elaborated jump targets come from source jump labels.** -/
theorem term_targets {nb ne : Nat} (index : K → Option (Fin (nb + ne))) :
    ∀ {n : Nat} (names : Names V n) (τ : CFG.Term V K F) {f : LambdaSSA.Flat F (nb + ne) n},
      term index names τ = some f → ∀ t ∈ targets f, ∃ ℓ ∈ τ.targets, ∃ i, index ℓ = some i ∧ i.val = t.val
  | _, names, .br ℓ arg, f, h, t, ht => by
    simp only [term, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨i, hi, a, -, rfl⟩ := h
    refine ⟨ℓ, by simp [CFG.Term.targets], i, hi, ?_⟩
    simp only [targets] at ht
    induction i using Fin.addCases with
    | left j => simp only [Fin.addCases_left, List.mem_singleton] at ht; subst ht; rfl
    | right j => simp at ht
  | _, names, .case o x l y r, f, h, t, ht => by
    simp only [term, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨d, -, fl, hl, fr, hr, rfl⟩ := h
    simp only [targets, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨ℓ, hm, i, hi, he⟩ := term_targets index _ l hl t ht
      exact ⟨ℓ, by simp [CFG.Term.targets, hm], i, hi, he⟩
    · obtain ⟨ℓ, hm, i, hi, he⟩ := term_targets index _ r hr t ht
      exact ⟨ℓ, by simp [CFG.Term.targets, hm], i, hi, he⟩

theorem body_targets {nb ne : Nat} (index : K → Option (Fin (nb + ne))) :
    ∀ {n : Nat} (names : Names V n) (β : CFG.Body V K F) {f : LambdaSSA.Flat F (nb + ne) n},
      body index names β = some f → ∀ t ∈ targets f, ∃ ℓ ∈ β.targets, ∃ i, index ℓ = some i ∧ i.val = t.val
  | _, names, .term τ, f, h, t, ht => term_targets index names τ h t ht
  | _, names, .let1 x o β, f, h, t, ht => by
    simp only [body, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, k, hk, rfl⟩ := h
    exact body_targets index _ β hk t ht
  | _, names, .let2 x y o β, f, h, t, ht => by
    simp only [body, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, k, hk, rfl⟩ := h
    exact body_targets index _ β hk t ht

end Elab

section Rows

open LambdaSSA.Acyclic.FlatLetCase (opFree_of_prefix')

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {Φ : Type} {source : CFG V K Φ} {exits : List K} {n : Nat}
  {names : Fin n → V}
  {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}

theorem compile_get (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) :
    ∃ hj : j.val < source.blocks.length, (CFG.Cyclic.Versioning.compile source).blocks[j] =
      ((source.blocks[j.val]'hj).1, CFG.Cyclic.Versioning.compileBlock source (source.blocks[j.val]'hj).2) := by
  have hj : j.val < source.blocks.length := by
    have := j.isLt
    simpa [CFG.Cyclic.Versioning.compile] using this
  refine ⟨hj, ?_⟩
  simp only [CFG.Cyclic.Versioning.compile]
  exact List.getElem_map _

/-- The elaborated rows are the versioned source blocks. -/
theorem compile_block_body (accepted : compile source exits names = some g)
    (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) :
    body (labelIndex (CFG.Cyclic.Versioning.compile source).blocks exits)
      (blockNames ((CFG.Cyclic.Versioning.compile source).blocks[j]).2.param)
      ((CFG.Cyclic.Versioning.compile source).blocks[j]).2.body = some (g.block j) := by
  simp only [compile, elaborate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
  obtain ⟨entry, -, blocks, hblocks, rfl⟩ := accepted
  exact tabulate_some _ _ hblocks j

/-- **Every compiled row is silent or prefixed one-request.** -/
theorem compile_rows (hrow : ∀ item ∈ source.blocks, item.2.body.oneRequest = true ∨ item.2.body.callFree = true)
    (accepted : compile source exits names = some g) (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) :
    (LambdaSSA.Acyclic.FlatLetCase.Flat.opFree (g.block j) = true ∧ (source.blocks[j.val]'(compile_get j).1).2.body.callFree = true) ∨
      (prefixOneRequest (g.block j) = true ∧ (source.blocks[j.val]'(compile_get j).1).2.body.oneRequest = true) := by
  obtain ⟨hj, hget⟩ := compile_get (source := source) j
  have hb := compile_block_body accepted j
  rw [hget] at hb
  rcases hrow _ (List.getElem_mem hj) with h | h
  · exact Or.inr ⟨body_prefixOneRequest _ _ _ (compileBlock_prefix source _ h) hb, h⟩
  · exact Or.inl ⟨body_opFree _ _ _ (compileBlock_callFree source _ h) hb, h⟩

/-- A silent compiled row comes from a call-free source block. -/
theorem compile_silent (hrow : ∀ item ∈ source.blocks, item.2.body.oneRequest = true ∨ item.2.body.callFree = true)
    (accepted : compile source exits names = some g) (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length)
    (h : LambdaSSA.Acyclic.FlatLetCase.Flat.opFree (g.block j) = true) :
    (source.blocks[j.val]'(compile_get j).1).2.body.callFree = true := by
  rcases compile_rows hrow accepted j with h' | h'
  · exact h'.2
  · rw [opFree_of_prefix' _ h'.1] at h
    cases h

/-- **The source ranking transports to the compiled rows.** -/
theorem compile_rank (rank : K → Nat)
    (hrow : ∀ item ∈ source.blocks, item.2.body.oneRequest = true ∨ item.2.body.callFree = true)
    (hrank : ∀ item ∈ source.blocks, item.2.body.callFree = true → ∀ ℓ ∈ item.2.body.targets,
      ∀ item' ∈ source.blocks, item'.1 = ℓ → item'.2.body.callFree = true → rank ℓ < rank item.1)
    (accepted : compile source exits names = some g) :
    ∀ j, LambdaSSA.Acyclic.FlatLetCase.Flat.opFree (g.block j) = true → ∀ t ∈ targets (g.block j),
      LambdaSSA.Acyclic.FlatLetCase.Flat.opFree (g.block t) = true →
      rank ((CFG.Cyclic.Versioning.compile source).blocks[t]).1 < rank ((CFG.Cyclic.Versioning.compile source).blocks[j]).1 := by
  intro j hj t ht htf
  obtain ⟨hjl, hget⟩ := compile_get (source := source) j
  obtain ⟨htl, hgett⟩ := compile_get (source := source) t
  have hb := compile_block_body accepted j
  obtain ⟨ℓ, hℓ, i, hi, hiv⟩ := body_targets _ _ _ hb t ht
  rw [hget, compileBlock_targets] at hℓ
  unfold labelIndex at hi
  split at hi
  · rename_i idx hidx
    have hidx' := Option.some.inj hi
    have hlab : ℓ = ((CFG.Cyclic.Versioning.compile source).blocks[idx]).1 :=
      beq_iff_eq.mp (List.findFinIdx?_eq_some_iff.mp hidx).1
    have hidxt : idx = t := Fin.ext (by rw [← hiv, ← hidx']; rfl)
    subst hidxt
    rw [hgett] at hlab ⊢
    rw [hget]
    simp only at hlab ⊢
    rw [← hlab]
    exact hrank _ (List.getElem_mem hjl) (compile_silent hrow accepted j hj) ℓ hℓ _ (List.getElem_mem htl) hlab.symm
      (compile_silent hrow accepted idx htf)
  · obtain ⟨e, -, he⟩ := Option.map_eq_some_iff.mp hi
    have := t.isLt
    have : i.val ≥ (CFG.Cyclic.Versioning.compile source).blocks.length := by rw [← he]; simp
    omega

end Rows

section IffMain

open LambdaSSA.Region (packedExitType packedExitValue)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Acyclic.FlatLetCase (Body Witness castLD RepairedRegionValidity IsEnum isUC enumL enumMul
  argNorm_nonempty' isEnum_enumL' isEnum_enumMul' Retract opFree_of_prefix')
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv choicePrimitive)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs : List (V × Ty α)}

/-- **The compiled iff with ranked silent forwarding rows.** -/
theorem SilentSource.compiledRegionValidity_iff_choiceObs_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {rank rank' : K → Nat} (S : SilentSource V K Φ source regs p rank)
    (S' : SilentSource V K Φ source' regs p rank') {exits : List K} (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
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
  have hPu : isUC P = true := he ▸ hP _ (lookup_mem'' S.hlookup)
  have hTins : ∀ T ∈ ins.map Prod.snd, isUC T = true := by
    intro T hm
    simp only [ins, entryIns, List.map_cons, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact hPu
    · exact hT T hm
  have hβ : ∀ i, IsEnum ((regsβ ins).get i) := fun i => by
    simp only [regsβ, BoundCtx.get_ofFin]
    exact isUC_isEnum _ (hTins _ (List.getElem_mem _))
  obtain ⟨dc⟩ := capPack_typed (Φ := Φ) ins (regs.map Prod.fst).length 1 (by simp [ins]; omega)
  have d0 : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) (regsβ ins) (.bv ⟨0, by simp [ins]⟩) P := by
    have e : (regsβ ins).get ⟨0, by simp [ins]⟩ = P := by simp [regsβ, ins]
    exact e ▸ .bv
  have da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) (regsβ ins)
      (.pair (.bv ⟨0, by simp [ins]⟩) (capPack 1 (regs.map Prod.fst).length (by simp [ins]; omega)))
      (LambdaSSA.Acyclic.FlatLetCase.argRowTy P (regs.map Prod.snd)) := .pair d0 dc
  have hfa : LambdaSSA.Acyclic.FlatLetCase.opFree (.pair (.bv ⟨0, by simp [ins]⟩)
      (capPack (Φ := Φ) 1 (regs.map Prod.fst).length (by simp [ins]; omega)) :
      LetCase.LocallyNameless.Tm Empty Φ (ins.map Prod.fst).length) = true := by
    simp [LambdaSSA.Acyclic.FlatLetCase.opFree, opFree_capPack]
  obtain ⟨hl, hE⟩ := Classical.choose_spec (compile_entry_extG S.toArgsShape S.hentry S.hlookup P exits accepted)
  obtain ⟨hl', hE'⟩ := Classical.choose_spec (compile_entry_extG S'.toArgsShape S'.hentry S'.hlookup P exits accepted')
  let i₀ := Classical.choose (compile_entry_extG S.toArgsShape S.hentry S.hlookup P exits accepted)
  let i₀' := Classical.choose (compile_entry_extG S'.toArgsShape S'.hentry S'.hlookup P exits accepted')
  have hR : argsR source regs ptys i₀ = LambdaSSA.Acyclic.FlatLetCase.argRowTy P (regs.map Prod.snd) := by
    rw [argsR_label hl, he]
  have hR' : argsR source' regs ptys i₀' = LambdaSSA.Acyclic.FlatLetCase.argRowTy P (regs.map Prod.snd) := by
    rw [argsR_label hl', he']
  -- the entry rows are visible
  have hvis₀ : ∀ {src : CFG V K Φ} {rk : K → Nat} (T : SilentSource V K Φ src regs p rk)
      {G : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile src).blocks.length exits.length
        (ins.map Prod.fst).length}
      (acc : compile src exits (fun i => (ins.map Prod.fst)[i]) = some G)
      (j : Fin (CFG.Cyclic.Versioning.compile src).blocks.length),
      ((CFG.Cyclic.Versioning.compile src).blocks[j]).1 = T.entryLabel →
      LambdaSSA.Acyclic.FlatLetCase.Flat.opFree (G.block j) = false := by
    intro src rk T G acc j hlab
    rcases compile_rows T.hrow acc j with h | h
    · exfalso
      obtain ⟨hj, hget⟩ := compile_get (source := src) j
      have hone := T.hvisEntry _ (List.getElem_mem hj) (by rw [← hlab, hget])
      have hc := h.2
      revert hone hc
      generalize (src.blocks[j.val]'hj).2.body = bb
      intro hone hc
      match bb, hone, hc with
      | .let1 _ (.app _ _) _, _, hc => simp [CFG.Body.callFree, Op.callFree] at hc
    · exact opFree_of_prefix' _ h.1
  let r := argsRet (pe := pe) (regs := regs) source ptys hP hT
  let r' := argsRet (pe := pe) (regs := regs) source' ptys hP' hT
  have key := LambdaSSA.Acyclic.FlatLetCase.Witness.regionValidity_iff_obs_reparam_silent hvis
    (argsWitness S.toArgsShape exits ptys D ann hty _ (regsβ ins) accepted hE (hR.symm ▸ da))
    (argsWitness S'.toArgsShape exits ptys D ann' hty' _ (regsβ ins) accepted' hE' (hR'.symm ▸ da)) hg hg' hβ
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
    hE i₀.isLt (hvis₀ S accepted i₀ hl) hfa (hR.symm ▸ da)
    hE' i₀'.isLt (hvis₀ S' accepted' i₀' hl') hfa (hR'.symm ▸ da)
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

section Contract

open LambdaSSA.Region (packedExitType packedExitValue)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Acyclic.FlatLetCase (Body Witness RepairedRegionValidity IsEnum isUC opFree_of_prefix' silentOrder
  silent_spec' silent_contract_equiv' valσ valDS opFree_valσ obs_specialize')
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv choicePrimitive obs)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs : List (V × Ty α)}
  {source : CFG V K Φ} {p : V} {rank : K → Nat} {exits : List K} {ptys : K → Ty α} {P : Ty α}
  {D : Fin exits.length → Ty α} {ann : V → Option (Ty α)}

omit [HasTy Φ (Ty α)] [DecidableEq α] in
/-- The capture context of the inputs is an enumeration context. -/
theorem SilentSource.inputs_enum (S : SilentSource V K Φ source regs p rank)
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
noncomputable def SilentSource.witness (S : SilentSource V K Φ source regs p rank) (he : ptys S.entryLabel = P)
    (hty : argsTypedD source exits regs ptys D ann = true)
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

/-- **The derivable contraction of the compiled graph**, per valuation: the
specialized graph's silent rows inline away, highest rank first. -/
theorem SilentSource.contract_equiv_proof (S : SilentSource V K Φ source regs p rank)
    (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true) (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (he : ptys S.entryLabel = P) (hty : argsTypedD source exits regs ptys D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g)
    (ρ : BoundEnv (CVal α Φ) (regsβ (entryIns p P regs))) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (LambdaSSA.Acyclic.FlatLetCase.graphTm (g.bsubst (valσ (regsβ (entryIns p P regs)) ρ)) (argsR source regs ptys))
      (LambdaSSA.Acyclic.FlatLetCase.graphTm ((g.bsubst (valσ (regsβ (entryIns p P regs)) ρ)).inlineRowsAll
        (silentOrder (g.bsubst (valσ (regsβ (entryIns p P regs)) ρ))
          fun j => rank ((CFG.Cyclic.Versioning.compile source).blocks[j]).1)) (argsR source regs ptys))
      (packedExitType (List.ofFn D)) := by
  have hβ := S.inputs_enum hT hP he
  obtain ⟨hGr, hGrow⟩ := silent_spec' (opFree_valσ _ ρ) _ (fun k => (compile_rows S.hrow accepted k).imp And.left And.left)
    (compile_rank rank S.hrow S.hrank accepted)
  exact silent_contract_equiv' ((S.witness he hty accepted).bsubst (valDS _ hβ ρ)) _ hGr hGrow

/-- **Contraction preserves the actual mutable observations**: for every
valuation, matching store and total choice, the typed weak observations of
the actual mutable RTL run are those of the contracted graph. -/
theorem SilentSource.choiceObs_contract_proof (S : SilentSource V K Φ source regs p rank)
    (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true) (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (he : ptys S.entryLabel = P) (hty : argsTypedD source exits regs ptys D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g)
    (ρ : BoundEnv (CVal α Φ) (regsβ (entryIns p P regs))) {ch : Choice α Φ} (htot : ChoiceTotal pe ch)
    (store : V → Value (ULift.{1} (RAtom α Φ)))
    (hs : ∀ i : Fin ((entryIns p P regs).map Prod.fst).length,
      (encEnv ρ i.val).map ULift.up = store ((entryIns p P regs).map Prod.fst)[i]) :
    choiceObs pe ch source exits store (packedExitType (List.ofFn D)) =
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs (packedExitType (List.ofFn D))
        ((region (choicePrimitive pe ch) (encEnv (LambdaSSA.Acyclic.FlatLetCase.env₀ : BoundEnv (CVal α Φ) BoundCtx.nil))
          ((g.bsubst (valσ (regsβ (entryIns p P regs)) ρ)).inlineRowsAll
            (silentOrder (g.bsubst (valσ (regsβ (entryIns p P regs)) ρ))
              fun j => rank ((CFG.Cyclic.Versioning.compile source).blocks[j]).1)).erase >>=
          fun out => pure (packedExitValue out.1 out.2) :
          Silmaril.Elgot.ITree.Tree (Event Φ (RAtom α Φ)) (Value (RAtom α Φ)))) := by
  have hβ := S.inputs_enum hT hP he
  let w := S.witness he hty accepted
  let ws := w.bsubst (valDS _ hβ ρ)
  have E := S.contract_equiv_proof (pe := pe) hT hP he hty accepted ρ
  unfold choiceObs
  rw [choiceRun_eq_versioned' ch source exits _ accepted store (encEnv ρ) hs]
  exact (obs_specialize' htot w hβ ρ).symm.trans
    (ws.region_obs_eq_of_abortEquiv htot (ws.inlineRowsAll _) (.equiv E) LambdaSSA.Acyclic.FlatLetCase.env₀)

end Contract

end Silmaril.Isotope.Bridge.NamedFlat
