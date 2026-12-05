module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Regs

/-! # Proofs: finite block arguments with several internal registers -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (regRowTy argRowTy packL)
open SSA.FiniteSum (append)

universe w

section Entry

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {F : Type} {α : Type} {source : CFG V K F}
  {regs : List (V × Ty α)} {p : V}

/-- The shared formal is not a register. -/
theorem ArgsSource.p_not_reg (S : ArgsSource V K F source regs p) : p ∉ regs.map Prod.fst := by
  rw [← S.hregs]
  simp

/-- Every block's packet layout is the register layout. -/
theorem ArgsSource.slots_eq (S : ArgsSource V K F source regs p) {item : K × CFG.Block V K F}
    (h : item ∈ source.blocks) : CFG.Cyclic.Versioning.slots source item.2 = regs.map Prod.fst := by
  simp only [CFG.Cyclic.Versioning.slots, S.hparam item h, S.hregs]

/-- **The versioned entry packs `()` and every initial register value.** -/
theorem versioned_entry_args (S : ArgsSource V K F source regs p) :
    (CFG.Cyclic.Versioning.compile source).entry =
      .term (.br S.entryLabel (.pair .unit (Version.pack (fun _ => 0) (regs.map Prod.fst)))) := by
  have hdest : CFG.Cyclic.Versioning.destinations source S.entryLabel = some (regs.map Prod.fst) := by
    simp only [CFG.Cyclic.Versioning.destinations, CFG.Cyclic.Versioning.destinationsWith, S.hlookup,
      Option.map_some]
    exact congrArg some (S.slots_eq (item := (S.entryLabel, S.entryBlock)) (lookup_mem'' S.hlookup))
  show CFG.Cyclic.Versioning.versionBody source.entry _ _ _ _ = _
  simp only [CFG.Cyclic.Versioning.versionBody, S.hentry, CFG.Body.toRegion, CFG.Term.toRegion, Version.version,
    hdest, Version.rn, CFG.Body.ofRegion?, CFG.Term.ofRegion?, Option.map_some, Option.get_some]

/-- **Entry transport**: the elaborated entry jumps to the entry label's row
with `()` and the packet of the captured initial values. -/
theorem compile_entry_args (S : ArgsSource V K F source regs p) (exits : List K)
    {g : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      (regs.map Prod.fst).length}
    (accepted : compile source exits (fun i => (regs.map Prod.fst)[i]) = some g) :
    ∃ i : Fin (CFG.Cyclic.Versioning.compile source).blocks.length,
      ((CFG.Cyclic.Versioning.compile source).blocks[i]).1 = S.entryLabel ∧
      g.entry = .br (Fin.castAdd exits.length i) (.pair .unit (capPack 0 (regs.map Prod.fst).length (by omega))) := by
  obtain ⟨i, a, he, hi, ha⟩ := elaborate_entry (CFG.Cyclic.Versioning.compile source) exits _ accepted
    (versioned_entry_args S)
  have hav : a = .pair .unit (capPack 0 (regs.map Prod.fst).length (by omega)) := by
    have hv := value_pack (F := F) (regs.map Prod.fst) S.hnodup _ 0 (Nat.zero_add _)
    simp only [List.drop_zero] at hv
    simp only [value, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
    obtain ⟨t₁, h₁, t₂, h₂, rfl⟩ := ha
    simp only [Option.some.injEq] at h₁
    subst h₁
    rw [hv, Option.some.injEq] at h₂
    rw [h₂]
  subst hav
  unfold labelIndex at hi
  split at hi
  · rename_i j hj
    refine ⟨j, ?_, by rw [he, ← Option.some.inj hi]⟩
    exact (beq_iff_eq.mp (List.findFinIdx?_eq_some_iff.mp hj).1).symm
  · rename_i hnone
    exfalso
    have hmem : (S.entryLabel, CFG.Cyclic.Versioning.compileBlock source S.entryBlock) ∈
        (CFG.Cyclic.Versioning.compile source).blocks := by
      simp only [CFG.Cyclic.Versioning.compile, List.mem_map]
      exact ⟨_, lookup_mem'' S.hlookup, rfl⟩
    exact List.findFinIdx?_eq_none_iff.mp hnone _ hmem (by simp)

end Entry

section Rows

open LambdaSSA.Acyclic.FlatLetCase (Body Witness castLD)

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]
  {source : CFG V K Φ} {regs : List (V × Ty α)} {p : V}

/-- **The compiled block at label `ℓ` is typed** at `ptys ℓ × packet`. -/
theorem compileBlock_typedArgs (S : ArgsSource V K Φ source regs p) (exits : List K) (ptys : K → Ty α)
    (D : Fin exits.length → Ty α) (ann : V → Option (Ty α)) (ℓ : K) (b : CFG.Block V K Φ)
    (hmem : (ℓ, b) ∈ source.blocks) (hb : argsBlockTypedD source exits regs ptys D ann ℓ b = true) :
    bodyTypedD (fun q => regsDecl regs ann q.1) (labelJump (argsLabelTy source exits regs ptys D))
      (TyCtx.set (fun _ => none) (b.param, 0) (argRowTy (ptys ℓ) (regs.map Prod.snd)))
      (CFG.Cyclic.Versioning.compileBlock source b).body = true := by
  have hslots := S.slots_eq hmem
  have hp : b.param ∉ regs.map Prod.fst := (S.hparam _ hmem).symm ▸ S.p_not_reg
  simp only at hslots
  simp only [CFG.Cyclic.Versioning.compileBlock, CFG.Cyclic.Versioning.compileBlockWith, hslots, unpackBody_eq]
  have hop : opTy (Φ := Φ) (TyCtx.set (fun _ => none) (b.param, 0) (argRowTy (ptys ℓ) (regs.map Prod.snd)))
      (.val (.var (b.param, 0))) = some (.product (ptys ℓ) (packL (regs.map Prod.snd))) := by
    simp [opTy, valTy, TyCtx.set]
  rw [bodyTypedD, hop]
  dsimp only
  refine unpack_typed _ _ (argsCtx b.param (ptys ℓ) regs) _ regs (b.param, 2) 2
    (Version.setv (fun _ => 0) b.param 1) _ S.hnodup (by simp [TyCtx.set]) (fun x A hx hxr => ?_)
    (fun x A T hx hm => ?_) (fun Γ'' hag => ?_)
  · simp only [argsCtx, TyCtx.set] at hx
    split at hx
    · rename_i hxp
      subst hxp
      simp only [Option.some.injEq] at hx
      subst hx
      simp [TyCtx.set, Version.setv]
    · rw [lookup_none hxr] at hx
      cases hx
  · have hxr : x ∈ regs.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hm
    have hxp : x ≠ b.param := fun e => hp (e ▸ hxr)
    simp only [argsCtx, TyCtx.set, hxp, ↓reduceIte, lookup_of_mem S.hnodup hm, Option.some.injEq] at hx
    exact hx.symm
  · exact body_version_typedD (argsLabelTy source exits regs ptys D) (CFG.Cyclic.Versioning.destinations source)
      (regsDecl regs ann) b.body (CFG.Cyclic.Versioning.registers source) _ (2 + 2 * (regs.map Prod.fst).length)
      (argsCtx b.param (ptys ℓ) regs) Γ''
      (b' := CFG.Cyclic.Versioning.versionBody b.body (CFG.Cyclic.Versioning.destinations source)
        (CFG.Cyclic.Versioning.registers source)
        (Version.unpackCur (regs.map Prod.fst) (Version.setv (fun _ => 0) b.param 1) 2)
        (2 + 2 * (regs.map Prod.fst).length)) hag hb
      (by unfold CFG.Cyclic.Versioning.versionBody; exact (Option.some_get _).symm)

/-- **Every row of a typed source is typed** at its label's row type. -/
theorem compile_block_typedArgs (S : ArgsSource V K Φ source regs p) (exits : List K) (ptys : K → Ty α)
    (D : Fin exits.length → Ty α) (ann : V → Option (Ty α)) (hty : argsTypedD source exits regs ptys D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      (regs.map Prod.fst).length}
    (accepted : compile source exits (fun i => (regs.map Prod.fst)[i]) = some g)
    (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) :
    Nonempty (Body Φ (append (argsR source regs ptys) D) ((regsβ regs).snoc (argsR source regs ptys j))
      (g.block j)) := by
  simp only [compile, elaborate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
  obtain ⟨entry, -, blocks, hblocks, rfl⟩ := accepted
  have hj := tabulate_some _ _ hblocks j
  have hlen : j.val < source.blocks.length := by
    have := j.isLt
    simpa [CFG.Cyclic.Versioning.compile] using this
  have hget : (CFG.Cyclic.Versioning.compile source).blocks[j] =
      (source.blocks[j.val].1, CFG.Cyclic.Versioning.compileBlock source source.blocks[j.val].2) := by
    simp only [CFG.Cyclic.Versioning.compile]
    exact List.getElem_map _
  have hR : argsR source regs ptys j = argRowTy (ptys source.blocks[j.val].1) (regs.map Prod.snd) := by
    simp only [argsR, hget]
  rw [hget] at hj
  rw [hR]
  have hmem : source.blocks[j.val] ∈ source.blocks := List.getElem_mem _
  have hb : argsBlockTypedD source exits regs ptys D ann source.blocks[j.val].1 source.blocks[j.val].2 = true := by
    simp only [argsTypedD, List.all_eq_true] at hty
    exact hty _ hmem
  refine body_typedD (labelIndex (CFG.Cyclic.Versioning.compile source).blocks exits)
    (append (argsR source regs ptys) D) (argsLabelTy source exits regs ptys D) ?_
    (fun q => regsDecl regs ann q.1) _ _ _ _ ?_ (compileBlock_typedArgs S exits ptys D ann _ _ hmem hb) hj
  · intro ℓ A i hA hi
    simp only [argsLabelTy, hi, Option.map_some, Option.some.injEq] at hA
    exact hA
  · intro x A hx
    simp only [CFG.Cyclic.Versioning.compileBlock, CFG.Cyclic.Versioning.compileBlockWith, TyCtx.set] at hx ⊢
    split at hx
    · rename_i hxe
      subst hxe
      simp only [Option.some.injEq] at hx
      subst hx
      exact ⟨0, by simp [blockNames, bindName], rfl⟩
    · cases hx

end Rows

section Witness

open LambdaSSA.Acyclic.FlatLetCase (Body Witness castLD)

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]
  {source : CFG V K Φ} {regs : List (V × Ty α)} {p : V}

omit [HasTy Φ (Ty α)] [DecidableEq α] in
/-- The entry row's type is `unit × packet`. -/
theorem argsR_entry (S : ArgsSource V K Φ source regs p) {ptys : K → Ty α} (he : ptys S.entryLabel = .unit)
    {i : Fin (CFG.Cyclic.Versioning.compile source).blocks.length}
    (hi : ((CFG.Cyclic.Versioning.compile source).blocks[i]).1 = S.entryLabel) :
    argsR source regs ptys i = regRowTy (regs.map Prod.snd) := by
  simp only [argsR, hi, he]

/-- Every row label is a source label. -/
theorem compile_label_mem (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) :
    ∃ item ∈ source.blocks, item.1 = ((CFG.Cyclic.Versioning.compile source).blocks[j]).1 := by
  have hm := List.getElem_mem (l := (CFG.Cyclic.Versioning.compile source).blocks) j.isLt
  simp only [CFG.Cyclic.Versioning.compile, List.mem_map] at hm
  obtain ⟨item, hi, he⟩ := hm
  exact ⟨item, hi, congrArg Prod.fst he⟩

/-- **The direct typing witness** of a typed source with finite block
arguments. -/
noncomputable def ArgsSource.typedWitness (S : ArgsSource V K Φ source regs p) (exits : List K) (ptys : K → Ty α)
    (he : ptys S.entryLabel = .unit) (D : Fin exits.length → Ty α) (ann : V → Option (Ty α))
    (hty : argsTypedD source exits regs ptys D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      (regs.map Prod.fst).length}
    (accepted : compile source exits (fun i => (regs.map Prod.fst)[i]) = some g) :
    Witness g (regsβ regs) (argsR source regs ptys) D where
  entry := (congrArg (Body Φ (append (argsR source regs ptys) D) (regsβ regs))
      (Classical.choose_spec (compile_entry_args S exits accepted)).2).mpr
    (Body.br _ ⟨_, castLD (SSA.FiniteSum.append_left (argsR source regs ptys) D _).symm
      ((argsR_entry S he (Classical.choose_spec (compile_entry_args S exits accepted)).1).symm ▸
        (.pair .unit (Classical.choice (capPack_typed regs _ 0 (Nat.zero_add _)))))⟩)
  block j := Classical.choice (compile_block_typedArgs S exits ptys D ann hty accepted j)

end Witness

section IffMain

open LambdaSSA.Region (packedExitType packedExitValue)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Acyclic.FlatLetCase (Body Witness castLD RepairedRegionValidity IsEnum isUC enumL enumMul opFree
  argNorm_nonempty' isEnum_enumL' isEnum_enumMul' prefixOneRequest Retract)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv choicePrimitive)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs : List (V × Ty α)}

/-- Per-row retractions of the true packets onto enumerations. -/
noncomputable def argsRet (source : CFG V K Φ) (ptys : K → Ty α)
    (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true) (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
    (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) :
    Retract Φ pe (argsR source regs ptys j)
      (enumMul (ptys ((CFG.Cyclic.Versioning.compile source).blocks[j]).1) (enumL (regs.map Prod.snd))) :=
  Classical.choice (argNorm_nonempty' _ (by
    obtain ⟨item, hi, he⟩ := compile_label_mem j
    rw [← he]
    exact hP item hi) _ hT)

omit [HasTy Φ (Ty α)] [DecidableEq α] in
theorem isEnum_argsR₂ (source : CFG V K Φ) (ptys : K → Ty α)
    (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true) (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
    (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) :
    IsEnum (enumMul (ptys ((CFG.Cyclic.Versioning.compile source).blocks[j]).1) (enumL (regs.map Prod.snd))) := by
  obtain ⟨item, hi, he⟩ := compile_label_mem j
  exact isEnum_enumMul' _ (he ▸ hP item hi) (isEnum_enumL' _ hT)

/-- **Compiled validity with finite block arguments and several registers.** -/
theorem ArgsSource.compiledRegionValidity_iff_choiceObs_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p p' : V} (S : ArgsSource V K Φ source regs p)
    (S' : ArgsSource V K Φ source' regs p') {exits : List K} (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
    {ptys : K → Ty α} (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (hP' : ∀ item ∈ source'.blocks, isUC (ptys item.1) = true)
    (he : ptys S.entryLabel = .unit) (he' : ptys S'.entryLabel = .unit) {D : Fin exits.length → Ty α}
    (ann ann' : V → Option (Ty α))
    (hty : argsTypedD source exits regs ptys D ann = true) (hty' : argsTypedD source' exits regs ptys D ann' = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      (regs.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source').blocks.length exits.length
      (regs.map Prod.fst).length}
    (accepted : compile source exits (fun i => (regs.map Prod.fst)[i]) = some g)
    (accepted' : compile source' exits (fun i => (regs.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ regs).toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType (regsβ regs).toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) (regsβ regs),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (∀ i : Fin (regs.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (regs.map Prod.fst)[i]) →
        (∀ i : Fin (regs.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (regs.map Prod.fst)[i]) →
        choiceObs pe ch source exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch source' exits store' (packedExitType (List.ofFn D)) := by
  have hβ : ∀ i, IsEnum ((regsβ regs).get i) := fun i => by
    simp only [regsβ, BoundCtx.get_ofFin]
    exact isUC_isEnum _ (hT _ (List.getElem_mem _))
  obtain ⟨da⟩ := capPack_typed (Φ := Φ) regs _ 0 (Nat.zero_add _)
  have hfa : opFree (.pair .unit (capPack (Φ := Φ) 0 (regs.map Prod.fst).length (by omega)) :
      LetCase.LocallyNameless.Tm Empty Φ (regs.map Prod.fst).length) = true := by
    simp [opFree, opFree_capPack]
  obtain ⟨hl, hE⟩ := Classical.choose_spec (compile_entry_args S exits accepted)
  obtain ⟨hl', hE'⟩ := Classical.choose_spec (compile_entry_args S' exits accepted')
  let r := argsRet (pe := pe) (regs := regs) source ptys hP hT
  let r' := argsRet (pe := pe) (regs := regs) source' ptys hP' hT
  have key := Witness.regionValidity_iff_obs_reparam hvis (S.typedWitness exits ptys he D ann hty accepted)
    (S'.typedWitness exits ptys he' D ann' hty' accepted') hg hg' hβ
    (isEnum_argsR₂ source ptys hP hT) (isEnum_argsR₂ source' ptys hP' hT)
    (fun j => (r j).enc) (fun j => (r j).dec) (fun j => (r j).encD) (fun j => (r j).decD) (fun j => (r j).ret)
    (fun j => (r j).encF) (fun j => (r j).decF)
    (fun j => (r' j).enc) (fun j => (r' j).dec) (fun j => (r' j).encD) (fun j => (r' j).decD)
    (fun j => (r' j).ret) (fun j => (r' j).encF) (fun j => (r' j).decF)
    (compile_prefixOneRequest source exits _ accepted S.hone)
    (compile_prefixOneRequest source' exits _ accepted' S'.hone)
    hE (Classical.choose (compile_entry_args S exits accepted)).isLt hfa
    ((argsR_entry S he hl).symm ▸ .pair .unit da)
    hE' (Classical.choose (compile_entry_args S' exits accepted')).isLt hfa
    ((argsR_entry S' he' hl').symm ▸ .pair .unit da)
  have hinj : Function.Injective (fun i : Fin (regs.map Prod.fst).length => (regs.map Prod.fst)[i]) :=
    fun i j e => Fin.ext ((List.Nodup.getElem_inj_iff S.hnodup).mp e)
  have e : ∀ ch (ρ : BoundEnv (CVal α Φ) (regsβ regs)) (store store' : V → Value (ULift.{1} (RAtom α Φ))),
      (∀ i : Fin (regs.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (regs.map Prod.fst)[i]) →
      (∀ i : Fin (regs.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (regs.map Prod.fst)[i]) →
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
