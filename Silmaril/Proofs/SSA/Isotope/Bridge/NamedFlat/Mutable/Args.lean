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

omit [DecidableEq K] in
/-- The shared formal is not a register. -/
theorem ArgsShape.p_not_reg (S : ArgsShape V K F source regs p) : p ∉ regs.map Prod.fst := by
  rw [← S.hregs]
  simp

omit [DecidableEq K] in
/-- Every block's packet layout is the register layout. -/
theorem ArgsShape.slots_eq (S : ArgsShape V K F source regs p) {item : K × CFG.Block V K F}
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

/-- **The versioned external entry packs the argument `(p, 0)` and every
initial register value.** -/
theorem versioned_entry_extG (S : ArgsShape V K F source regs p) {L : K} {b : CFG.Block V K F}
    (hentry : source.entry = .term (.br L (.var p))) (hlookup : source.blocks.lookup L = some b) :
    (CFG.Cyclic.Versioning.compile source).entry =
      .term (.br L (.pair (.var (p, 0)) (Version.pack (fun _ => 0) (regs.map Prod.fst)))) := by
  have hdest : CFG.Cyclic.Versioning.destinations source L = some (regs.map Prod.fst) := by
    simp only [CFG.Cyclic.Versioning.destinations, CFG.Cyclic.Versioning.destinationsWith, hlookup,
      Option.map_some]
    exact congrArg some (S.slots_eq (item := (L, b)) (lookup_mem'' hlookup))
  show CFG.Cyclic.Versioning.versionBody source.entry _ _ _ _ = _
  simp only [CFG.Cyclic.Versioning.versionBody, hentry, CFG.Body.toRegion, CFG.Term.toRegion, Version.version,
    hdest, Version.rn, CFG.Body.ofRegion?, CFG.Term.ofRegion?, Option.map_some, Option.get_some]

/-- **External entry transport**: with inputs `p` first, then the registers,
the elaborated entry jumps to the entry label's row with `(bv 0, (bv 1, …))`:
the entry argument and the packet of the initial register values. -/
theorem compile_entry_extG (S : ArgsShape V K F source regs p) {L : K} {b : CFG.Block V K F}
    (hentry : source.entry = .term (.br L (.var p))) (hlookup : source.blocks.lookup L = some b) (P : Ty α) (exits : List K)
    {g : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g) :
    ∃ i : Fin (CFG.Cyclic.Versioning.compile source).blocks.length,
      ((CFG.Cyclic.Versioning.compile source).blocks[i]).1 = L ∧
      g.entry = .br (Fin.castAdd exits.length i)
        (.pair (.bv ⟨0, by simp⟩) (capPack 1 (regs.map Prod.fst).length (by simp; omega))) := by
  have hnd : ((entryIns p P regs).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨S.p_not_reg, S.hnodup⟩
  obtain ⟨i, a, he, hi, ha⟩ := elaborate_entry (CFG.Cyclic.Versioning.compile source) exits _ accepted
    (versioned_entry_extG S hentry hlookup)
  have hav : a = .pair (.bv ⟨0, by simp⟩) (capPack 1 (regs.map Prod.fst).length (by simp; omega)) := by
    have hv := value_pack (F := F) ((entryIns p P regs).map Prod.fst) hnd (regs.map Prod.fst).length 1
      (by simp; omega)
    rw [show ((entryIns p P regs).map Prod.fst).drop 1 = regs.map Prod.fst from rfl] at hv
    have hinj : Function.Injective
        (fun i : Fin ((entryIns p P regs).map Prod.fst).length => (((entryIns p P regs).map Prod.fst)[i], 0)) := by
      intro i j e
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (congrArg Prod.fst e))
    have h0 := first_inj hinj ⟨0, by simp⟩
    simp only [value, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
    obtain ⟨t₁, ⟨j, hj, rfl⟩, t₂, h₂, rfl⟩ := ha
    rw [show ((((entryIns p P regs).map Prod.fst)[(⟨0, by simp⟩ : Fin _)], 0) : V × Nat) = (p, 0) from rfl, hj,
      Option.some.injEq] at h0
    subst h0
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
    have hmem : (L, CFG.Cyclic.Versioning.compileBlock source b) ∈
        (CFG.Cyclic.Versioning.compile source).blocks := by
      simp only [CFG.Cyclic.Versioning.compile, List.mem_map]
      exact ⟨_, lookup_mem'' hlookup, rfl⟩
    exact List.findFinIdx?_eq_none_iff.mp hnone _ hmem (by simp)

/-- **The versioned external entry packs the argument `(p, 0)` and every
initial register value.** -/
theorem versioned_entry_ext (S : EntrySource V K F source regs p) :
    (CFG.Cyclic.Versioning.compile source).entry =
      .term (.br S.entryLabel (.pair (.var (p, 0)) (Version.pack (fun _ => 0) (regs.map Prod.fst)))) :=
  versioned_entry_extG S.toArgsShape S.hentry S.hlookup

/-- **External entry transport.** -/
theorem compile_entry_ext (S : EntrySource V K F source regs p) (P : Ty α) (exits : List K)
    {g : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g) :
    ∃ i : Fin (CFG.Cyclic.Versioning.compile source).blocks.length,
      ((CFG.Cyclic.Versioning.compile source).blocks[i]).1 = S.entryLabel ∧
      g.entry = .br (Fin.castAdd exits.length i)
        (.pair (.bv ⟨0, by simp⟩) (capPack 1 (regs.map Prod.fst).length (by simp; omega))) :=
  compile_entry_extG S.toArgsShape S.hentry S.hlookup P exits accepted

end Entry

section Rows

open LambdaSSA.Acyclic.FlatLetCase (Body Witness castLD)

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]
  {source : CFG V K Φ} {regs : List (V × Ty α)} {p : V}

/-- **The compiled block at label `ℓ` is typed** at `ptys ℓ × packet`. -/
theorem compileBlock_typedArgs (S : ArgsShape V K Φ source regs p) (exits : List K) (ptys : K → Ty α)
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

/-- **Every row of a typed source is typed** at its label's row type, for
any inputs: rows read only their own parameter. -/
theorem compile_block_typedArgsN (S : ArgsShape V K Φ source regs p) (exits : List K) (ptys : K → Ty α)
    (D : Fin exits.length → Ty α) (ann : V → Option (Ty α)) (hty : argsTypedD source exits regs ptys D ann = true)
    {n : Nat} (names : Fin n → V) (γ : BoundCtx (Ty α) n)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}
    (accepted : compile source exits names = some g)
    (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) :
    Nonempty (Body Φ (append (argsR source regs ptys) D) (γ.snoc (argsR source regs ptys j)) (g.block j)) := by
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

/-- **Every row of a typed source is typed**, with the registers as inputs. -/
theorem compile_block_typedArgs (S : ArgsSource V K Φ source regs p) (exits : List K) (ptys : K → Ty α)
    (D : Fin exits.length → Ty α) (ann : V → Option (Ty α)) (hty : argsTypedD source exits regs ptys D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      (regs.map Prod.fst).length}
    (accepted : compile source exits (fun i => (regs.map Prod.fst)[i]) = some g)
    (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) :
    Nonempty (Body Φ (append (argsR source regs ptys) D) ((regsβ regs).snoc (argsR source regs ptys j))
      (g.block j)) :=
  compile_block_typedArgsN S.toArgsShape exits ptys D ann hty _ _ accepted j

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

omit [HasTy Φ (Ty α)] [DecidableEq α] in
/-- A row's type at its label. -/
theorem argsR_label {ptys : K → Ty α} {ℓ : K} {i : Fin (CFG.Cyclic.Versioning.compile source).blocks.length}
    (hi : ((CFG.Cyclic.Versioning.compile source).blocks[i]).1 = ℓ) :
    argsR source regs ptys i = argRowTy (ptys ℓ) (regs.map Prod.snd) := by
  simp only [argsR, hi]

/-- **The direct typing witness** of a typed table, for any inputs and any
typed entry jump. -/
noncomputable def argsWitness (S : ArgsShape V K Φ source regs p) (exits : List K) (ptys : K → Ty α)
    (D : Fin exits.length → Ty α) (ann : V → Option (Ty α)) (hty : argsTypedD source exits regs ptys D ann = true)
    {n : Nat} (names : Fin n → V) (γ : BoundCtx (Ty α) n)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}
    (accepted : compile source exits names = some g) {i : Fin (CFG.Cyclic.Versioning.compile source).blocks.length}
    {a : LetCase.LocallyNameless.Tm Empty Φ n} (hE : g.entry = .br (Fin.castAdd exits.length i) a)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) γ a (argsR source regs ptys i)) :
    Witness g γ (argsR source regs ptys) D where
  entry := (congrArg (Body Φ (append (argsR source regs ptys) D) γ) hE).mpr
    (Body.br _ ⟨_, castLD (SSA.FiniteSum.append_left (argsR source regs ptys) D _).symm da⟩)
  block j := Classical.choice (compile_block_typedArgsN S exits ptys D ann hty names γ accepted j)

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

/-- **The core iff**, for inputs `ins` (finite, distinct names) and any
typed operation-free entry jumps. -/
theorem argsIff_core (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p p' : V} (S : ArgsLayout V K Φ source regs p)
    (S' : ArgsLayout V K Φ source' regs p') {exits : List K} (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
    {ptys : K → Ty α} (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (hP' : ∀ item ∈ source'.blocks, isUC (ptys item.1) = true) {D : Fin exits.length → Ty α}
    (ann ann' : V → Option (Ty α))
    (hty : argsTypedD source exits regs ptys D ann = true) (hty' : argsTypedD source' exits regs ptys D ann' = true)
    (ins : List (V × Ty α)) (hins : (ins.map Prod.fst).Nodup) (hTins : ∀ T ∈ ins.map Prod.snd, isUC T = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source').blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile source exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile source' exits (fun i => (ins.map Prod.fst)[i]) = some g')
    {i : Fin (CFG.Cyclic.Versioning.compile source).blocks.length}
    {a : LetCase.LocallyNameless.Tm Empty Φ (ins.map Prod.fst).length}
    (hE : g.entry = .br (Fin.castAdd exits.length i) a) (hfa : opFree a = true)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) (regsβ ins) a (argsR source regs ptys i))
    {i' : Fin (CFG.Cyclic.Versioning.compile source').blocks.length}
    {a' : LetCase.LocallyNameless.Tm Empty Φ (ins.map Prod.fst).length}
    (hE' : g'.entry = .br (Fin.castAdd exits.length i') a') (hfa' : opFree a' = true)
    (da' : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) (regsβ ins) a'
      (argsR source' regs ptys i'))
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) (regsβ ins),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i]) →
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) →
        choiceObs pe ch source exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch source' exits store' (packedExitType (List.ofFn D)) := by
  have hβ : ∀ i, IsEnum ((regsβ ins).get i) := fun i => by
    simp only [regsβ, BoundCtx.get_ofFin]
    exact isUC_isEnum _ (hTins _ (List.getElem_mem _))
  let r := argsRet (pe := pe) (regs := regs) source ptys hP hT
  let r' := argsRet (pe := pe) (regs := regs) source' ptys hP' hT
  have key := Witness.regionValidity_iff_obs_reparam hvis
    (argsWitness S.toArgsShape exits ptys D ann hty _ (regsβ ins) accepted hE da)
    (argsWitness S'.toArgsShape exits ptys D ann' hty' _ (regsβ ins) accepted' hE' da') hg hg' hβ
    (isEnum_argsR₂ source ptys hP hT) (isEnum_argsR₂ source' ptys hP' hT)
    (fun j => (r j).enc) (fun j => (r j).dec) (fun j => (r j).encD) (fun j => (r j).decD) (fun j => (r j).ret)
    (fun j => (r j).encF) (fun j => (r j).decF)
    (fun j => (r' j).enc) (fun j => (r' j).dec) (fun j => (r' j).encD) (fun j => (r' j).decD)
    (fun j => (r' j).ret) (fun j => (r' j).encF) (fun j => (r' j).decF)
    (compile_prefixOneRequest source exits _ accepted S.hone)
    (compile_prefixOneRequest source' exits _ accepted' S'.hone)
    hE i.isLt hfa da hE' i'.isLt hfa' da'
  have hinj : Function.Injective (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i]) :=
    fun i j e => Fin.ext ((List.Nodup.getElem_inj_iff hins).mp e)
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

/-- **Compiled validity with finite block arguments and several registers**,
entered by `br L ()`: the core at inputs `regs`. -/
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
  obtain ⟨da⟩ := capPack_typed (Φ := Φ) regs _ 0 (Nat.zero_add _)
  have hfa : opFree (.pair .unit (capPack (Φ := Φ) 0 (regs.map Prod.fst).length (by omega)) :
      LetCase.LocallyNameless.Tm Empty Φ (regs.map Prod.fst).length) = true := by
    simp [opFree, opFree_capPack]
  obtain ⟨hl, hE⟩ := Classical.choose_spec (compile_entry_args S exits accepted)
  obtain ⟨hl', hE'⟩ := Classical.choose_spec (compile_entry_args S' exits accepted')
  exact argsIff_core hvis S.toArgsLayout S'.toArgsLayout hT hP hP' ann ann' hty hty' regs S.hnodup hT
    accepted accepted' hE hfa ((argsR_entry S he hl).symm ▸ .pair .unit da)
    hE' hfa ((argsR_entry S' he' hl').symm ▸ .pair .unit da) hg hg'

/-- **Compiled validity with an external entry argument**: the core at inputs
`p : P` and then the registers. -/
theorem EntrySource.compiledRegionValidity_iff_choiceObs_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} (S : EntrySource V K Φ source regs p)
    (S' : EntrySource V K Φ source' regs p) {exits : List K} (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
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
  have hnd : ((entryIns p P regs).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨S.p_not_reg, S.hnodup⟩
  have hPu : isUC P = true := he ▸ hP _ (lookup_mem'' S.hlookup)
  have hTins : ∀ T ∈ (entryIns p P regs).map Prod.snd, isUC T = true := by
    intro T hm
    simp only [entryIns, List.map_cons, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact hPu
    · exact hT T hm
  obtain ⟨dc⟩ := capPack_typed (Φ := Φ) (entryIns p P regs) (regs.map Prod.fst).length 1 (by simp; omega)
  have d0 : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) (regsβ (entryIns p P regs))
      (.bv ⟨0, by simp⟩) P := by
    have e : (regsβ (entryIns p P regs)).get ⟨0, by simp⟩ = P := by simp [regsβ]
    exact e ▸ .bv
  have da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) (regsβ (entryIns p P regs))
      (.pair (.bv ⟨0, by simp⟩) (capPack 1 (regs.map Prod.fst).length (by simp; omega)))
      (argRowTy P (regs.map Prod.snd)) := .pair d0 dc
  have hfa : opFree (.pair (.bv ⟨0, by simp⟩) (capPack (Φ := Φ) 1 (regs.map Prod.fst).length (by simp; omega)) :
      LetCase.LocallyNameless.Tm Empty Φ ((entryIns p P regs).map Prod.fst).length) = true := by
    simp [opFree, opFree_capPack]
  obtain ⟨hl, hE⟩ := Classical.choose_spec (compile_entry_ext S P exits accepted)
  obtain ⟨hl', hE'⟩ := Classical.choose_spec (compile_entry_ext S' P exits accepted')
  have hR : argsR source regs ptys (Classical.choose (compile_entry_ext S P exits accepted)) =
      argRowTy P (regs.map Prod.snd) := by rw [argsR_label hl, he]
  have hR' : argsR source' regs ptys (Classical.choose (compile_entry_ext S' P exits accepted')) =
      argRowTy P (regs.map Prod.snd) := by rw [argsR_label hl', he']
  exact argsIff_core hvis S.toArgsLayout S'.toArgsLayout hT hP hP' ann ann' hty hty' (entryIns p P regs) hnd hTins
    accepted accepted' hE hfa (hR.symm ▸ da) hE' hfa (hR'.symm ▸ da) hg hg'

end IffMain

end Silmaril.Isotope.Bridge.NamedFlat
