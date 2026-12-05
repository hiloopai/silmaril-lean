module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Regs.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Check
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Norm.Thms

/-! # Proofs: several internal registers -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (regRowTy packL)
open SSA.FiniteSum (append)

universe w

section Entry

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {F : Type} {α : Type}

omit [DecidableEq K] in
/-- First-match lookup finds an injective key at its own index. -/
theorem first_inj {n : Nat} {keys : Fin n → V} (hinj : Function.Injective keys) (i : Fin n) :
    first keys (keys i) = some i := by
  unfold first
  cases h : (List.finRange n).find? (fun j => decide (keys j = keys i)) with
  | some j =>
    have hit : keys j = keys i :=
      of_decide_eq_true (List.find?_some (p := fun k : Fin n => decide (keys k = keys i)) h)
    exact congrArg some (hinj hit)
  | none =>
    have miss := List.find?_eq_none.mp h i (by simp)
    simp at miss

omit [DecidableEq K] in
/-- The packet of the initial register values elaborates to the capture slots. -/
theorem value_pack (rs : List V) (hnd : rs.Nodup) :
    ∀ (len off : Nat) (h : off + len = rs.length),
      value (first (fun i : Fin rs.length => (rs[i], 0))) (Version.pack (fun _ => 0) (rs.drop off)) =
        some (capPack (Φ := F) off len (by omega)) := by
  have hinj : Function.Injective (fun i : Fin rs.length => (rs[i], 0)) := by
    intro i j e
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (congrArg Prod.fst e))
  intro len
  induction len with
  | zero =>
    intro off h
    have : rs.drop off = [] := List.drop_eq_nil_of_le (by omega)
    simp [this, Version.pack, value, capPack]
  | succ k ih =>
    intro off h
    have hlt : off < rs.length := by omega
    rw [List.drop_eq_getElem_cons hlt]
    simp only [Version.pack, value, Option.bind_eq_some_iff, Option.map_eq_some_iff]
    refine ⟨.bv ⟨off, hlt⟩, ?_, capPack (off + 1) k (by omega), ?_, ?_⟩
    · exact ⟨⟨off, hlt⟩, first_inj hinj ⟨off, hlt⟩, rfl⟩
    · exact ih (off + 1) (by omega)
    · rfl

theorem lookup_mem'' {B : Type*} {l : List (K × B)} {k : K} {b : B} (h : l.lookup k = some b) : (k, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

variable {source : CFG V K F} {regs : List (V × Ty α)}

/-- **The versioned entry packs every initial register value.** -/
theorem versioned_entry_regs (S : RegsSource V K F source regs) :
    (CFG.Cyclic.Versioning.compile source).entry =
      .term (.br S.entryLabel (.pair .unit (Version.pack (fun _ => 0) (regs.map Prod.fst)))) := by
  have hp := S.hparam _ (lookup_mem'' S.hlookup)
  have hdest : CFG.Cyclic.Versioning.destinations source S.entryLabel = some (regs.map Prod.fst) := by
    simp only [CFG.Cyclic.Versioning.destinations, CFG.Cyclic.Versioning.destinationsWith, S.hlookup,
      Option.map_some, CFG.Cyclic.Versioning.slots, S.hregs, Option.some.injEq]
    refine List.filter_eq_self.mpr fun x hx => ?_
    simp only [ne_eq, decide_eq_true_eq]
    rintro rfl
    exact hp hx
  show CFG.Cyclic.Versioning.versionBody source.entry _ _ _ _ = _
  simp only [CFG.Cyclic.Versioning.versionBody, S.hentry, CFG.Body.toRegion, CFG.Term.toRegion, Version.version,
    hdest, Version.rn, CFG.Body.ofRegion?, CFG.Term.ofRegion?, Option.map_some, Option.get_some]

/-- **Entry transport**: the elaborated entry jumps to a row with the packet of
the captured initial values. -/
theorem compile_entry_regs (S : RegsSource V K F source regs) (exits : List K)
    {g : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      (regs.map Prod.fst).length}
    (accepted : compile source exits (fun i => (regs.map Prod.fst)[i]) = some g) :
    ∃ i : Fin (CFG.Cyclic.Versioning.compile source).blocks.length,
      g.entry = .br (Fin.castAdd exits.length i) (.pair .unit (capPack 0 (regs.map Prod.fst).length (by omega))) := by
  obtain ⟨i, a, he, hi, ha⟩ := elaborate_entry (CFG.Cyclic.Versioning.compile source) exits _ accepted
    (versioned_entry_regs S)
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
  · rename_i j _
    exact ⟨j, by rw [he, ← Option.some.inj hi]⟩
  · rename_i hnone
    exfalso
    have hmem : (S.entryLabel, CFG.Cyclic.Versioning.compileBlock source S.entryBlock) ∈
        (CFG.Cyclic.Versioning.compile source).blocks := by
      simp only [CFG.Cyclic.Versioning.compile, List.mem_map]
      exact ⟨_, lookup_mem'' S.hlookup, rfl⟩
    exact List.findFinIdx?_eq_none_iff.mp hnone _ hmem (by simp)

end Entry

section Typing

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]

/-- The packet decoder as a body: one `let2` read per register. -/
def unpackB : List V → V × Nat → Nat → CFG.Body (V × Nat) K Φ → CFG.Body (V × Nat) K Φ
  | [], _, _, b => b
  | y :: ys, src, d, b => .let2 (y, d + 1) (y, d + 2) (.val (.var src)) (unpackB ys (y, d + 2) (d + 2) b)

omit [DecidableEq V] [DecidableEq K] [HasTy Φ (Ty α)] [DecidableEq α] in
theorem ofRegion_unpack : ∀ (ys : List V) (src : V × Nat) (d : Nat) (B : CFG.Body (V × Nat) K Φ),
    CFG.Body.ofRegion? (Version.unpack ys src d B.toRegion) = some (unpackB ys src d B)
  | [], _, _, B => body_roundtrip' B
  | y :: ys, src, d, B => by
    simp only [Version.unpack, CFG.Body.ofRegion?, ofRegion_unpack ys _ _ B, Option.map_some, unpackB]

omit [DecidableEq V] [DecidableEq K] [HasTy Φ (Ty α)] [DecidableEq α] in
theorem unpackBody_eq (ys : List V) (src : V × Nat) (d : Nat) (B : CFG.Body (V × Nat) K Φ) :
    CFG.Cyclic.Versioning.unpackBody ys src d B = unpackB ys src d B :=
  Option.some.inj ((Option.some_get _).trans (ofRegion_unpack ys src d B))

omit [DecidableEq K] [HasTy Φ (Ty α)] [DecidableEq α] in
theorem lookup_of_mem : ∀ {regs : List (V × Ty α)} {x : V} {T : Ty α}, (regs.map Prod.fst).Nodup →
    (x, T) ∈ regs → regs.lookup x = some T
  | (y, U) :: rest, x, T, hnd, hm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with e | hm
    · cases e
      simp [List.lookup]
    · have hxy : x ≠ y := fun e => hnd.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) hm)
      have hb : (x == y) = false := beq_false_of_ne hxy
      simp [List.lookup, hb, lookup_of_mem hnd.2 hm]

omit [DecidableEq K] [HasTy Φ (Ty α)] [DecidableEq α] in
theorem lookup_none : ∀ {regs : List (V × Ty α)} {x : V}, x ∉ regs.map Prod.fst → regs.lookup x = none
  | [], _, _ => rfl
  | (y, U) :: rest, x, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hb : (x == y) = false := beq_false_of_ne h.1
    simp [List.lookup, hb, lookup_none h.2]

variable (decl : V × Nat → Option (Ty α)) (jump : TyCtx (V × Nat) α → K → Ty α → Bool) (Γ₀ : TyCtx V α)
  (B : CFG.Body (V × Nat) K Φ)

omit [DecidableEq K] in
/-- **Unpacking types every register at its current version.** -/
theorem unpack_typed : ∀ (regs : List (V × Ty α)) (src : V × Nat) (d : Nat) (cur : V → Nat)
    (Γ' : TyCtx (V × Nat) α), (regs.map Prod.fst).Nodup →
    Γ' src = some (LambdaSSA.Acyclic.FlatLetCase.packL (regs.map Prod.snd)) →
    (∀ x A, Γ₀ x = some A → x ∉ regs.map Prod.fst → Γ' (x, cur x) = some A) →
    (∀ x A T, Γ₀ x = some A → (x, T) ∈ regs → A = T) →
    (∀ Γ'', VAgree (Version.unpackCur (regs.map Prod.fst) cur d) Γ₀ Γ'' → bodyTypedD decl jump Γ'' B = true) →
    bodyTypedD decl jump Γ' (unpackB (regs.map Prod.fst) src d B) = true
  | [], src, d, cur, Γ', _, _, hout, _, hB => hB Γ' fun x A hx => hout x A hx (by simp)
  | (y, T) :: rest, src, d, cur, Γ', hnd, hsrc, hout, hpair, hB => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, unpackB, bodyTypedD, opTy, valTy, hsrc, LambdaSSA.Acyclic.FlatLetCase.packL]
    refine unpack_typed rest (y, d + 2) (d + 2) (Version.setv cur y (d + 1)) _ hnd.2 (by simp [TyCtx.set])
      (fun x A hx hxr => ?_) (fun x A U hx hm => hpair x A U hx (List.mem_cons_of_mem _ hm)) hB
    by_cases hxy : x = y
    · subst hxy
      have hA := hpair x A T hx List.mem_cons_self
      subst hA
      simp [TyCtx.set, Version.setv]
    · have hne₁ : (x, cur x) ≠ (y, d + 1) := fun e => hxy (congrArg Prod.fst e)
      have hne₂ : (x, cur x) ≠ (y, d + 2) := fun e => hxy (congrArg Prod.fst e)
      simp only [TyCtx.set, Version.setv, hxy, ↓reduceIte, hne₁, hne₂]
      exact hout x A hx (by simp [hxy, hxr])

end Typing


section Rows

open LambdaSSA.Acyclic.FlatLetCase (Body Witness castLD)

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]
  {source : CFG V K Φ} {regs : List (V × Ty α)}

/-- **The compiled block is typed** at the several-register row type. -/
theorem compileBlock_typedRegs (S : RegsSource V K Φ source regs) (exits : List K) (D : Fin exits.length → Ty α)
    (ann : V → Option (Ty α)) (b : CFG.Block V K Φ) (hp : b.param ∉ regs.map Prod.fst)
    (hb : regsBlockTypedD source exits regs D ann b = true) :
    bodyTypedD (fun q => regsDecl regs ann q.1) (labelJump (regsLabelTy source exits regs D))
      (TyCtx.set (fun _ => none) (b.param, 0) (regRowTy (regs.map Prod.snd)))
      (CFG.Cyclic.Versioning.compileBlock source b).body = true := by
  have hslots : CFG.Cyclic.Versioning.slots source b = regs.map Prod.fst := by
    simp only [CFG.Cyclic.Versioning.slots, S.hregs]
    refine List.filter_eq_self.mpr fun x hx => ?_
    simp only [ne_eq, decide_eq_true_eq]
    rintro rfl
    exact hp hx
  simp only [CFG.Cyclic.Versioning.compileBlock, CFG.Cyclic.Versioning.compileBlockWith, hslots, unpackBody_eq]
  have hop : opTy (Φ := Φ) (TyCtx.set (fun _ => none) (b.param, 0) (regRowTy (regs.map Prod.snd)))
      (.val (.var (b.param, 0))) = some (.product .unit (packL (regs.map Prod.snd))) := by
    simp [opTy, valTy, TyCtx.set]
  rw [bodyTypedD, hop]
  dsimp only
  refine unpack_typed _ _ (regsCtx b.param regs) _ regs (b.param, 2) 2 (Version.setv (fun _ => 0) b.param 1) _
    S.hnodup (by simp [TyCtx.set]) (fun x A hx hxr => ?_) (fun x A T hx hm => ?_) (fun Γ'' hag => ?_)
  · simp only [regsCtx, TyCtx.set] at hx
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
    simp only [regsCtx, TyCtx.set, hxp, ↓reduceIte, lookup_of_mem S.hnodup hm, Option.some.injEq] at hx
    exact hx.symm
  · exact body_version_typedD (regsLabelTy source exits regs D) (CFG.Cyclic.Versioning.destinations source)
      (regsDecl regs ann) b.body (CFG.Cyclic.Versioning.registers source) _ (2 + 2 * (regs.map Prod.fst).length)
      (regsCtx b.param regs) Γ''
      (b' := CFG.Cyclic.Versioning.versionBody b.body (CFG.Cyclic.Versioning.destinations source)
        (CFG.Cyclic.Versioning.registers source)
        (Version.unpackCur (regs.map Prod.fst) (Version.setv (fun _ => 0) b.param 1) 2)
        (2 + 2 * (regs.map Prod.fst).length)) hag hb
      (by unfold CFG.Cyclic.Versioning.versionBody; exact (Option.some_get _).symm)

/-- **Every row of a typed several-register source is typed.** -/
theorem compile_block_typedRegs (S : RegsSource V K Φ source regs) (exits : List K) (D : Fin exits.length → Ty α)
    (ann : V → Option (Ty α)) (hty : regsTypedD source exits regs D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      (regs.map Prod.fst).length}
    (accepted : compile source exits (fun i => (regs.map Prod.fst)[i]) = some g)
    (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) :
    Nonempty (Body Φ (append (fun _ => regRowTy (regs.map Prod.snd)) D)
      ((BoundCtx.ofFin fun i : Fin (regs.map Prod.fst).length =>
        (regs.map Prod.snd)[i.val]'(by simpa using i.isLt)).snoc (regRowTy (regs.map Prod.snd))) (g.block j)) := by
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
  rw [hget] at hj
  have hmem : source.blocks[j.val] ∈ source.blocks := List.getElem_mem _
  have hp := S.hparam _ hmem
  have hb : regsBlockTypedD source exits regs D ann source.blocks[j.val].2 = true := by
    simp only [regsTypedD, List.all_eq_true] at hty
    exact hty _ hmem
  refine body_typedD (labelIndex (CFG.Cyclic.Versioning.compile source).blocks exits)
    (append (fun _ => regRowTy (regs.map Prod.snd)) D) (regsLabelTy source exits regs D) ?_
    (fun q => regsDecl regs ann q.1) _ _ _ _ ?_ (compileBlock_typedRegs S exits D ann _ hp hb) hj
  · intro ℓ A i hA hi
    simp only [regsLabelTy, hi, Option.map_some, Option.some.injEq] at hA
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

omit [DecidableEq V] [DecidableEq α] in
/-- The packet of the captured initial values is typed. -/
theorem capPack_typed (regs : List (V × Ty α)) :
    ∀ (len off : Nat) (h : off + len = (regs.map Prod.fst).length),
      Nonempty (LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) (regsβ regs)
        (capPack off len (by omega)) (packL ((regs.map Prod.snd).drop off)))
  | 0, off, h => by
    have : (regs.map Prod.snd).drop off = [] := List.drop_eq_nil_of_le (by simp at h ⊢; omega)
    rw [this]
    exact ⟨.unit⟩
  | len + 1, off, h => by
    have hlt : off < (regs.map Prod.snd).length := by simp at h ⊢; omega
    rw [List.drop_eq_getElem_cons hlt]
    obtain ⟨d⟩ := capPack_typed regs len (off + 1) (by omega)
    have hv : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) (regsβ regs)
        (.bv ⟨off, by simp at h ⊢; omega⟩) (regs.map Prod.snd)[off] := by
      have e : (regsβ regs).get ⟨off, by simp at h ⊢; omega⟩ = (regs.map Prod.snd)[off] := by
        simp [regsβ]
      exact e ▸ .bv
    exact ⟨.pair hv d⟩

end Rows


section Iff

open LambdaSSA.Region (packedExitType)
open LambdaSSA.Acyclic.FlatLetCase (Body Witness castLD RepairedRegionValidity IsEnum isUC enumL opFree)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv choicePrimitive)

variable {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]

omit [DecidableEq α] in
theorem isUC_isEnum : ∀ (T : Ty α), isUC T = true → IsEnum T
  | .unit, _ => .unit
  | .coprod A B, h => by
    simp only [isUC, Bool.and_eq_true] at h
    exact .coprod (isUC_isEnum A h.1) (isUC_isEnum B h.2)
  | .base _, h => absurd h (by simp [isUC])
  | .product _ _, h => absurd h (by simp [isUC])
  | .empty, h => absurd h (by simp [isUC])

omit [HasTy Φ (Ty α)] [DecidableEq α] in
theorem opFree_capPack {m : Nat} : ∀ (len off : Nat) (h : off + len ≤ m), opFree (capPack (Φ := Φ) off len h) = true
  | 0, _, _ => rfl
  | len + 1, off, h => by simp [capPack, opFree, opFree_capPack len (off + 1)]

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {source : CFG V K Φ} {regs : List (V × Ty α)}

/-- **The direct typing witness** of a typed several-register source. -/
noncomputable def RegsSource.typedWitness (S : RegsSource V K Φ source regs) (exits : List K)
    (D : Fin exits.length → Ty α) (ann : V → Option (Ty α)) (hty : regsTypedD source exits regs D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      (regs.map Prod.fst).length}
    (accepted : compile source exits (fun i => (regs.map Prod.fst)[i]) = some g) :
    Witness g (regsβ regs) (fun _ => regRowTy (regs.map Prod.snd)) D where
  entry := (congrArg (Body Φ (append (fun _ => regRowTy (regs.map Prod.snd)) D) (regsβ regs))
      (Classical.choose_spec (compile_entry_regs S exits accepted))).mpr
    (Body.br _ ⟨_, castLD (SSA.FiniteSum.append_left (fun _ => regRowTy (regs.map Prod.snd)) D _).symm
      (.pair .unit (Classical.choice (capPack_typed regs _ 0 (Nat.zero_add _))))⟩)
  block j := Classical.choice (compile_block_typedRegs S exits D ann hty accepted j)

end Iff


section IffMain

open LambdaSSA.Region (packedExitType packedExitValue)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Acyclic.FlatLetCase (Body Witness castLD RepairedRegionValidity IsEnum isUC enumL opFree
  rowNorm_nonempty' isEnum_enumL' prefixOneRequest)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv choicePrimitive)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs : List (V × Ty α)}

/-- **Compiled validity of several internal registers.** -/
theorem RegsSource.compiledRegionValidity_iff_choiceObs_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} (S : RegsSource V K Φ source regs) (S' : RegsSource V K Φ source' regs)
    {exits : List K} (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true) {D : Fin exits.length → Ty α}
    (ann ann' : V → Option (Ty α))
    (hty : regsTypedD source exits regs D ann = true) (hty' : regsTypedD source' exits regs D ann' = true)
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
  obtain ⟨r⟩ := rowNorm_nonempty' (Φ := Φ) (pe := pe) (regs.map Prod.snd) hT
  have hβ : ∀ i, IsEnum ((regsβ regs).get i) := fun i => by
    simp only [regsβ, BoundCtx.get_ofFin]
    exact isUC_isEnum _ (hT _ (List.getElem_mem _))
  obtain ⟨da⟩ := capPack_typed (Φ := Φ) regs _ 0 (Nat.zero_add _)
  have hfa : opFree (.pair .unit (capPack (Φ := Φ) 0 (regs.map Prod.fst).length (by omega)) :
      LetCase.LocallyNameless.Tm Empty Φ (regs.map Prod.fst).length) = true := by
    simp [opFree, opFree_capPack]
  have key := Witness.regionValidity_iff_obs_reparam hvis (S.typedWitness exits D ann hty accepted)
    (S'.typedWitness exits D ann' hty' accepted') hg hg' hβ (R₂ := fun _ => enumL (regs.map Prod.snd))
    (R₂' := fun _ => enumL (regs.map Prod.snd)) (fun _ => isEnum_enumL' _ hT) (fun _ => isEnum_enumL' _ hT)
    (fun _ => r.enc) (fun _ => r.dec) (fun _ => r.encD) (fun _ => r.decD) (fun _ => r.ret) (fun _ => r.encF)
    (fun _ => r.decF)
    (fun _ => r.enc) (fun _ => r.dec) (fun _ => r.encD) (fun _ => r.decD) (fun _ => r.ret) (fun _ => r.encF)
    (fun _ => r.decF)
    (compile_prefixOneRequest source exits _ accepted S.hone)
    (compile_prefixOneRequest source' exits _ accepted' S'.hone)
    (Classical.choose_spec (compile_entry_regs S exits accepted))
    (Classical.choose (compile_entry_regs S exits accepted)).isLt hfa (.pair .unit da)
    (Classical.choose_spec (compile_entry_regs S' exits accepted'))
    (Classical.choose (compile_entry_regs S' exits accepted')).isLt hfa (.pair .unit da)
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
