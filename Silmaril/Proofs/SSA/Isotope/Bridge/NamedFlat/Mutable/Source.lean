module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Source.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Version.Flat.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Prefix.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.OneRequest
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Valid.Thms

/-! # Proofs: versioning keeps one-request blocks prefixed one-request -/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL

universe v w

variable {V K : Type w} {F : Type v}

theorem rnOp_callFree (cur : V → Nat) (o : Op V F) : (Version.rnOp cur o).callFree = o.callFree := by
  cases o <;> rfl

theorem term_roundtrip : ∀ τ : CFG.Term V K F, CFG.Term.ofRegion? τ.toRegion = some τ
  | .br _ _ => rfl
  | .case o x t y u => by
    simp [CFG.Term.toRegion, CFG.Term.ofRegion?, term_roundtrip t, term_roundtrip u]

theorem body_roundtrip' : ∀ b : CFG.Body V K F, CFG.Body.ofRegion? b.toRegion = some b
  | .let1 x o β => by simp [CFG.Body.toRegion, CFG.Body.ofRegion?, body_roundtrip' β]
  | .let2 x y o β => by simp [CFG.Body.toRegion, CFG.Body.ofRegion?, body_roundtrip' β]
  | .term (.br _ _) => rfl
  | .term (.case o x t y u) => by
    simp [CFG.Body.toRegion, CFG.Term.toRegion, CFG.Body.ofRegion?, CFG.Term.ofRegion?, term_roundtrip t,
      term_roundtrip u]

variable [DecidableEq V] [DecidableEq K]

theorem term_version_callFree : ∀ (τ : CFG.Term V K F) (lenv : K → Option (List V)) (live : List V)
    (cur : V → Nat) (d : Nat) {t' : CFG.Term (V × Nat) K F}, τ.callFree = true →
      CFG.Term.ofRegion? (Version.version lenv live cur d τ.toRegion) = some t' → t'.callFree = true
  | .br ℓ a, lenv, _, cur, _, t', _, h => by
    simp only [CFG.Term.toRegion, Version.version] at h
    split at h <;> (simp only [CFG.Term.ofRegion?, Option.some.injEq] at h; subst h; rfl)
  | .case o x t y u, lenv, live, cur, d, t', hc, h => by
    simp only [CFG.Term.callFree, Bool.and_eq_true] at hc
    simp only [CFG.Term.toRegion, Version.version, CFG.Term.ofRegion?, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨l, hl, r, hr, rfl⟩ := h
    simp [CFG.Term.callFree, rnOp_callFree, hc.1.1, term_version_callFree t _ _ _ _ hc.1.2 hl,
      term_version_callFree u _ _ _ _ hc.2 hr]

theorem body_version_callFree : ∀ (b : CFG.Body V K F) (lenv : K → Option (List V)) (live : List V)
    (cur : V → Nat) (d : Nat) {b' : CFG.Body (V × Nat) K F}, b.callFree = true →
      CFG.Body.ofRegion? (Version.version lenv live cur d b.toRegion) = some b' → b'.callFree = true
  | .let1 x o β, lenv, live, cur, d, b', hc, h => by
    simp only [CFG.Body.callFree, Bool.and_eq_true] at hc
    simp only [CFG.Body.toRegion, Version.version, CFG.Body.ofRegion?, Option.map_eq_some_iff] at h
    obtain ⟨β', hβ, rfl⟩ := h
    simp [CFG.Body.callFree, rnOp_callFree, hc.1, body_version_callFree β _ _ _ _ hc.2 hβ]
  | .let2 x y o β, lenv, live, cur, d, b', hc, h => by
    simp only [CFG.Body.callFree, Bool.and_eq_true] at hc
    simp only [CFG.Body.toRegion, Version.version, CFG.Body.ofRegion?, Option.map_eq_some_iff] at h
    obtain ⟨β', hβ, rfl⟩ := h
    simp [CFG.Body.callFree, rnOp_callFree, hc.1, body_version_callFree β _ _ _ _ hc.2 hβ]
  | .term (.br ℓ a), lenv, live, cur, d, b', hc, h => by
    simp only [CFG.Body.toRegion, CFG.Term.toRegion, Version.version] at h
    split at h <;> (simp only [CFG.Body.ofRegion?, CFG.Term.ofRegion?, Option.map_some,
      Option.some.injEq] at h; subst h; rfl)
  | .term (.case o x t y u), lenv, live, cur, d, b', hc, h => by
    simp only [CFG.Body.toRegion, CFG.Term.toRegion, Version.version, CFG.Body.ofRegion?,
      Option.map_eq_some_iff] at h
    obtain ⟨τ', hτ, rfl⟩ := h
    exact term_version_callFree (.case o x t y u) lenv live cur d hc hτ

theorem body_version_oneRequest (b : CFG.Body V K F) (lenv : K → Option (List V)) (live : List V)
    (cur : V → Nat) (d : Nat) {b' : CFG.Body (V × Nat) K F} (hb : b.oneRequest = true)
    (h : CFG.Body.ofRegion? (Version.version lenv live cur d b.toRegion) = some b') : b'.oneRequest = true := by
  match b, hb, h with
  | .let1 x (.app f a) β, hb, h =>
    simp only [CFG.Body.oneRequest] at hb
    simp only [CFG.Body.toRegion, Version.version, Version.rnOp, CFG.Body.ofRegion?,
      Option.map_eq_some_iff] at h
    obtain ⟨β', hβ, rfl⟩ := h
    exact body_version_callFree β _ _ _ _ hb hβ

omit [DecidableEq V] [DecidableEq K] in
theorem oneRequest_prefix (b : CFG.Body V K F) (h : b.oneRequest = true) : b.prefixOneRequest = true := by
  match b, h with
  | .let1 x (.app f a) β, h => simp [CFG.Body.prefixOneRequest, h]

omit [DecidableEq V] [DecidableEq K] in
theorem unpack_prefix : ∀ (regs : List V) (src : V × Nat) (d : Nat) (r : Region (V × Nat) K F)
    {b' : CFG.Body (V × Nat) K F},
    (∀ b'', CFG.Body.ofRegion? r = some b'' → b''.prefixOneRequest = true) →
      CFG.Body.ofRegion? (Version.unpack regs src d r) = some b' → b'.prefixOneRequest = true
  | [], _, _, r, b', hr, h => hr b' h
  | y :: ys, src, d, r, b', hr, h => by
    simp only [Version.unpack, CFG.Body.ofRegion?, Option.map_eq_some_iff] at h
    obtain ⟨b₁, h₁, rfl⟩ := h
    simp [CFG.Body.prefixOneRequest, Op.callFree, unpack_prefix ys _ _ r hr h₁]

/-- **A versioned one-request block is prefixed one-request.** -/
theorem compileBlock_prefix (graph : CFG V K F) (block : CFG.Block V K F) (hb : block.body.oneRequest = true) :
    (CFG.Cyclic.Versioning.compileBlock graph block).body.prefixOneRequest = true := by
  simp only [CFG.Cyclic.Versioning.compileBlock, CFG.Cyclic.Versioning.compileBlockWith,
    CFG.Cyclic.Versioning.unpackBody, CFG.Cyclic.Versioning.versionBody, CFG.Body.prefixOneRequest,
    Op.callFree, Bool.true_and]
  refine unpack_prefix _ _ _ _ (fun b'' h'' => ?_) (Option.some_get _).symm
  rw [body_roundtrip', Option.some.injEq] at h''
  subst h''
  exact oneRequest_prefix _ (body_version_oneRequest _ _ _ _ _ hb (Option.some_get _).symm)

/-- **Versioning keeps one-request tables prefixed one-request.** -/
theorem versioned_prefixOneRequestBlocks (graph : CFG V K F) (hone : graph.oneRequestBlocks = true) :
    (CFG.Cyclic.Versioning.compile graph).prefixOneRequestBlocks = true := by
  simp only [CFG.oneRequestBlocks, List.all_eq_true] at hone
  simp only [CFG.prefixOneRequestBlocks, CFG.Cyclic.Versioning.compile, List.all_eq_true, List.mem_map]
  rintro _ ⟨item, hi, rfl⟩
  exact compileBlock_prefix graph item.2 (hone item hi)

end Silmaril.SSA.LambdaRTL

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (opFree oneRequestBlock prefixOneRequest)

universe v w

variable {V K : Type w} {F : Type v} [DecidableEq V]

/-- **An elaborated prefixed one-request body is a prefixed one-request block.** -/
theorem body_prefixOneRequest {labels : Nat} (index : K → Option (Fin labels)) :
    ∀ {n : Nat} (names : Names V n) (β : CFG.Body V K F), β.prefixOneRequest = true →
      ∀ {f : LambdaSSA.Flat F labels n}, body index names β = some f → prefixOneRequest f = true
  | _, names, .let1 x o β, hb, f, h => by
    have h' := h
    simp only [body, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h'
    obtain ⟨a, ha, k, hk, rfl⟩ := h'
    simp only [CFG.Body.prefixOneRequest, Bool.or_eq_true, Bool.and_eq_true] at hb
    simp only [prefixOneRequest, Bool.or_eq_true, Bool.and_eq_true]
    rcases hb with hb | ⟨ho, hβ⟩
    · exact Or.inl (body_oneRequest index names _ hb h)
    · exact Or.inr ⟨operand_opFree names o ho ha, body_prefixOneRequest index _ β hβ hk⟩
  | _, names, .let2 x y o β, hb, f, h => by
    simp only [body, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, k, hk, rfl⟩ := h
    simp only [CFG.Body.prefixOneRequest, Bool.and_eq_true] at hb
    simp only [prefixOneRequest, Bool.and_eq_true]
    exact ⟨operand_opFree names o hb.1 ha, body_prefixOneRequest index _ β hb.2 hk⟩
  | _, _, .term _, hb, _, _ => by simp [CFG.Body.prefixOneRequest] at hb

variable [DecidableEq K]

/-- Every block of an elaborated prefixed one-request table is a prefixed
one-request block. -/
theorem elaborate_prefixOneRequest {n : Nat} (graph : CFG V K F) (exits : List K) (captures : Fin n → V)
    {g : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n} (accepted : elaborate graph exits captures = some g)
    (hpre : graph.prefixOneRequestBlocks = true) (j : Fin graph.blocks.length) :
    prefixOneRequest (g.block j) = true := by
  simp only [elaborate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
  obtain ⟨entry, -, blocks, hblocks, rfl⟩ := accepted
  have hj := tabulate_some _ _ hblocks j
  refine body_prefixOneRequest _ _ _ ?_ hj
  simp only [CFG.prefixOneRequestBlocks, List.all_eq_true] at hpre
  exact hpre _ (List.getElem_mem _)

/-- **Prefix transport**: every row of the versioned elaboration of a
one-request table is a prefixed one-request block. -/
theorem compile_prefixOneRequest {n : Nat} (source : CFG V K F) (exits : List K) (names : Fin n → V)
    {g : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}
    (accepted : compile source exits names = some g) (hone : source.oneRequestBlocks = true)
    (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) : prefixOneRequest (g.block j) = true :=
  elaborate_prefixOneRequest _ exits _ accepted (versioned_prefixOneRequestBlocks source hone) j

section Entry

variable {source : CFG V K F} {r : V}

omit [DecidableEq V] in
theorem lookup_mem' {B : Type*} {l : List (K × B)} {k : K} {b : B} (h : l.lookup k = some b) : (k, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

/-- **The versioned entry** packs the initial value of `r` into the packet. -/
theorem versioned_entry (S : RegSource V K F source r) :
    (CFG.Cyclic.Versioning.compile source).entry =
      .term (.br S.entryLabel (.pair .unit (.pair (.var (r, 0)) .unit))) := by
  have hp := S.hparam _ (lookup_mem' S.hlookup)
  have hdest : CFG.Cyclic.Versioning.destinations source S.entryLabel = some [r] := by
    simp only [CFG.Cyclic.Versioning.destinations, CFG.Cyclic.Versioning.destinationsWith, S.hlookup,
      Option.map_some, CFG.Cyclic.Versioning.slots, S.hregs, Option.some.injEq]
    simp [Ne.symm hp]
  show CFG.Cyclic.Versioning.versionBody source.entry _ _ _ _ = _
  simp only [CFG.Cyclic.Versioning.versionBody, S.hentry, CFG.Body.toRegion, CFG.Term.toRegion, Version.version,
    hdest, Version.rn, Version.pack, CFG.Body.ofRegion?, CFG.Term.ofRegion?, Option.map_some, Option.get_some]

/-- **Entry transport**: the versioned elaboration's entry jumps to a block
with the argument `((), (r₀, ()))`, where `r₀` is the one capture. -/
theorem compile_entry (S : RegSource V K F source r) (exits : List K)
    {g : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length 1}
    (accepted : compile source exits (fun _ => r) = some g) :
    ∃ i : Fin (CFG.Cyclic.Versioning.compile source).blocks.length,
      g.entry = .br (Fin.castAdd exits.length i) (.pair .unit (.pair (.bv 0) .unit)) := by
  obtain ⟨i, a, he, hi, ha⟩ := elaborate_entry (CFG.Cyclic.Versioning.compile source) exits (fun _ => (r, 0))
    accepted (versioned_entry S)
  have hav : a = .pair .unit (.pair (.bv 0) .unit) := by
    simp only [value, first, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
    obtain ⟨t₁, h₁, t₂, ⟨t₃, ⟨j, hj, rfl⟩, t₄, h₄, rfl⟩, rfl⟩ := ha
    simp only [Option.some.injEq] at h₁ h₄
    subst h₁ h₄
    have : j = 0 := Subsingleton.elim _ _
    subst this
    rfl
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
      exact ⟨_, lookup_mem' S.hlookup, rfl⟩
    exact List.findFinIdx?_eq_none_iff.mp hnone _ hmem (by simp)

end Entry

section Table

open LambdaSSA.Acyclic.FlatLetCase
open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

variable {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α] {V K : Type 1} [DecidableEq V] [DecidableEq K]
  {source : CFG V K Φ} {r : V}

/-- **The source-checked table**: prefix rows and the entry come from the
source; only the typing check is supplied. -/
noncomputable def RegSource.toRegTable (S : RegSource V K Φ source r) {exits : List K} {T : Ty α}
    {D : Fin exits.length → Ty α}
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length 1}
    (accepted : compile source exits (fun _ => r) = some g)
    (hcheck : ∀ j, (Body.check? (append (fun _ => packTy T) D)
      (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).snoc (packTy T)) (g.block j)).isSome) :
    RegTable V K α Φ source exits r T D where
  g := g
  accepted := accepted
  hcheck := hcheck
  hpre := compile_prefixOneRequest source exits _ accepted S.hone
  entryRow := Classical.choose (compile_entry S exits accepted)
  entryArg := .pair .unit (.pair (.bv 0) .unit)
  hentry := Classical.choose_spec (compile_entry S exits accepted)
  da := .pair .unit (.pair .bv .unit)
  hfa := rfl

variable {ε : Type} [HasEff Φ ε] {pe : ε}

/-- **Compiled validity of one-register sources.** -/
theorem RegSource.compiledRegionValidity_iff_choiceObs_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} (S : RegSource V K Φ source r) (S' : RegSource V K Φ source' r)
    {exits : List K} {T : Ty α} (hT : IsEnum T) {D : Fin exits.length → Ty α}
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length 1}
    {g' : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source').blocks.length exits.length 1}
    (accepted : compile source exits (fun _ => r) = some g) (accepted' : compile source' exits (fun _ => r) = some g')
    (hcheck : ∀ j, (Body.check? (append (fun _ => packTy T) D)
      (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).snoc (packTy T)) (g.block j)).isSome)
    (hcheck' : ∀ j, (Body.check? (append (fun _ => packTy T) D)
      (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).snoc (packTy T)) (g'.block j)).isSome)
    (hg : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      ∀ ρ : BoundEnv (CVal α Φ) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (encEnv ρ 0).map ULift.up = store r → (encEnv ρ 0).map ULift.up = store' r →
        choiceObs pe ch source exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch source' exits store' (packedExitType (List.ofFn D)) :=
  RegTable.compiledRegionValidity_iff_choiceObs hvis hT (S.toRegTable accepted hcheck)
    (S'.toRegTable accepted' hcheck')

end Table

end Silmaril.Isotope.Bridge.NamedFlat
