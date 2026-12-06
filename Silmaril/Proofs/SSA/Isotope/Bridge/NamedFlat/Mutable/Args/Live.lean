module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.LiveOut.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args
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
/-- Lookup in the live-out table is lookup in the source. -/
theorem lookup_attach (names : K → List V) (g : CFG V K F) (ℓ : K) :
    (attach names g).blocks.lookup ℓ = (g.blocks.lookup ℓ).map fun b =>
      (⟨b.param, attachBody (fun label => (g.blocks.lookup label).isNone) names b.body⟩ : CFG.Block V K F) := by
  simp only [attach]
  exact lookup_map_snd (K := K) (fun b : CFG.Block V K F =>
    (⟨b.param, attachBody (fun label => (g.blocks.lookup label).isNone) names b.body⟩ : CFG.Block V K F)) _ _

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

section Typing

open CFG.Cyclic.LiveOut (reads)
open LambdaSSA.Acyclic.FlatLetCase (argRowTy packL)

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]

omit [DecidableEq V] [DecidableEq K] [DecidableEq α] in
/-- **Typed packing**: the live-out record's type is the packet type of the
selected registers. -/
theorem valTy_reads (Γ : TyCtx V α) : ∀ xs : List V, valTy Γ (reads xs) = packTyOf Γ xs
  | [] => rfl
  | x :: xs => by simp only [reads, valTy, packTyOf, valTy_reads Γ xs]

variable (isExit : K → Bool) (names : K → List V) (J : TyCtx V α → K → Ty α → Bool)

omit [DecidableEq K] in
theorem termTyped_attach : ∀ (Γ : TyCtx V α) (t : CFG.Term V K Φ),
    termTyped J Γ (attachTerm isExit names t) = termTyped (attachJump isExit names J) Γ t
  | Γ, .br ℓ a => by
    by_cases h : isExit ℓ = true
    · simp only [attachTerm, h, ↓reduceIte, termTyped, valTy, valTy_reads, attachJump]
      cases valTy Γ a <;> cases packTyOf Γ (names ℓ) <;> rfl
    · simp only [attachTerm, h, Bool.false_eq_true, ↓reduceIte, termTyped, attachJump]
  | Γ, .case o x l y r => by
    simp only [attachTerm, termTyped]
    cases opTy Γ o with
    | none => rfl
    | some T => cases T <;> first | rfl | simp only [termTyped_attach]

omit [DecidableEq K] in
/-- **The live-out reads preserve typing exactly**: typing an attached body is
typing the source body with the lifted exit check. -/
theorem bodyTypedD_attach (decl : V → Option (Ty α)) : ∀ (Γ : TyCtx V α) (b : CFG.Body V K Φ),
    bodyTypedD decl J Γ (attachBody isExit names b) = bodyTypedD decl (attachJump isExit names J) Γ b
  | Γ, .term t => termTyped_attach isExit names J Γ t
  | Γ, .let1 x o b => by
    simp only [attachBody, bodyTypedD]
    cases opCheck Γ (decl x) o with
    | none => rfl
    | some A => exact bodyTypedD_attach decl _ b
  | Γ, .let2 x y o b => by
    simp only [attachBody, bodyTypedD]
    cases opTy Γ o with
    | none => rfl
    | some T => cases T <;> first | rfl | exact bodyTypedD_attach decl _ b

variable {J J₁ J₂ J' : TyCtx V α → K → Ty α → Bool}

omit [DecidableEq K] in
theorem termTyped_mono (h : ∀ Γ ℓ A, J Γ ℓ A = true → J' Γ ℓ A = true) :
    ∀ (Γ : TyCtx V α) (t : CFG.Term V K Φ), termTyped J Γ t = true → termTyped J' Γ t = true
  | Γ, .br ℓ a, ht => by
    simp only [termTyped] at ht ⊢
    cases hA : valTy Γ a with
    | none => simp [hA] at ht
    | some A => simp only [hA] at ht ⊢; exact h _ _ _ ht
  | Γ, .case o x l y r, ht => by
    simp only [termTyped] at ht ⊢
    cases hop : opTy Γ o with
    | none => simp [hop] at ht
    | some T =>
      cases T <;> simp only [hop] at ht ⊢ <;> first
        | cases ht
        | (simp only [Bool.and_eq_true] at ht ⊢
           exact ⟨termTyped_mono h _ _ ht.1, termTyped_mono h _ _ ht.2⟩)

omit [DecidableEq K] in
/-- A body typed with a jump check is typed with any weaker one. -/
theorem bodyTypedD_mono (decl : V → Option (Ty α)) (h : ∀ Γ ℓ A, J Γ ℓ A = true → J' Γ ℓ A = true) :
    ∀ (Γ : TyCtx V α) (b : CFG.Body V K Φ), bodyTypedD decl J Γ b = true → bodyTypedD decl J' Γ b = true
  | Γ, .term t, hb => termTyped_mono h Γ t hb
  | Γ, .let1 x o b, hb => by
    simp only [bodyTypedD] at hb ⊢
    cases hop : opCheck Γ (decl x) o with
    | none => simp [hop] at hb
    | some A => simp only [hop] at hb ⊢; exact bodyTypedD_mono decl h _ b hb
  | Γ, .let2 x y o b, hb => by
    simp only [bodyTypedD] at hb ⊢
    cases hop : opTy Γ o with
    | none => simp [hop] at hb
    | some T =>
      cases T <;> simp only [hop] at hb ⊢ <;> first
        | cases hb
        | exact bodyTypedD_mono decl h _ b hb

omit [DecidableEq K] in
theorem termTyped_and :
    ∀ (Γ : TyCtx V α) (t : CFG.Term V K Φ), termTyped J₁ Γ t = true → termTyped J₂ Γ t = true →
      termTyped (fun Γ ℓ A => J₁ Γ ℓ A && J₂ Γ ℓ A) Γ t = true
  | Γ, .br ℓ a, h₁, h₂ => by
    simp only [termTyped] at h₁ h₂ ⊢
    cases hA : valTy Γ a with
    | none => simp [hA] at h₁
    | some A => simp only [hA, Bool.and_eq_true] at h₁ h₂ ⊢; exact ⟨h₁, h₂⟩
  | Γ, .case o x l y r, h₁, h₂ => by
    simp only [termTyped] at h₁ h₂ ⊢
    cases hop : opTy Γ o with
    | none => simp [hop] at h₁
    | some T =>
      cases T <;> simp only [hop] at h₁ h₂ ⊢ <;> first
        | cases h₁
        | (simp only [Bool.and_eq_true] at h₁ h₂ ⊢
           exact ⟨termTyped_and _ _ h₁.1 h₂.1, termTyped_and _ _ h₁.2 h₂.2⟩)

omit [DecidableEq K] in
/-- **Two checks along the same path environments combine.** -/
theorem bodyTypedD_and (decl : V → Option (Ty α)) :
    ∀ (Γ : TyCtx V α) (b : CFG.Body V K Φ), bodyTypedD decl J₁ Γ b = true → bodyTypedD decl J₂ Γ b = true →
      bodyTypedD decl (fun Γ ℓ A => J₁ Γ ℓ A && J₂ Γ ℓ A) Γ b = true
  | Γ, .term t, h₁, h₂ => termTyped_and Γ t h₁ h₂
  | Γ, .let1 x o b, h₁, h₂ => by
    simp only [bodyTypedD] at h₁ h₂ ⊢
    cases hop : opCheck Γ (decl x) o with
    | none => simp [hop] at h₁
    | some A => simp only [hop] at h₁ h₂ ⊢; exact bodyTypedD_and decl _ b h₁ h₂
  | Γ, .let2 x y o b, h₁, h₂ => by
    simp only [bodyTypedD] at h₁ h₂ ⊢
    cases hop : opTy Γ o with
    | none => simp [hop] at h₁
    | some T =>
      cases T <;> simp only [hop] at h₁ h₂ ⊢ <;> first
        | cases h₁
        | exact bodyTypedD_and decl _ b h₁ h₂

omit [DecidableEq V] in
theorem lookup_isSome_of_mem {B : Type w} : ∀ {l : List (K × B)} {k : K} {b : B}, (k, b) ∈ l → (l.lookup k).isSome
  | (k', b') :: l, k, b, h => by
    by_cases e : k = k'
    · subst e
      simp [List.lookup]
    · have hb : (k == k') = false := beq_false_of_ne e
      rcases List.mem_cons.mp h with h | h
      · cases h
        exact absurd rfl e
      · simp [List.lookup, hb, lookup_isSome_of_mem h]

omit [HasTy Φ (Ty α)] [DecidableEq α] in
/-- **Label types, by labels**: a block label has its row type, and an exit
its payload type. -/
theorem argsLabelTy_eq (g : CFG V K Φ) (exits : List K) (regs : List (V × Ty α)) (ptys : K → Ty α)
    (D : Fin exits.length → Ty α) (ℓ : K) :
    argsLabelTy g exits regs ptys D ℓ =
      if (g.blocks.lookup ℓ).isSome then some (argRowTy (ptys ℓ) (regs.map Prod.snd))
      else (exits.findFinIdx? fun e => ℓ == e).map D := by
  unfold argsLabelTy labelIndex
  split
  · rename_i i hi
    have hlab : ℓ = ((CFG.Cyclic.Versioning.compile g).blocks[i]).1 :=
      beq_iff_eq.mp (List.findFinIdx?_eq_some_iff.mp hi).1
    obtain ⟨item, hm, he⟩ := compile_label_mem (source := g) i
    have hsome : (g.blocks.lookup ℓ).isSome := by
      rw [hlab, ← he]
      exact lookup_isSome_of_mem (b := item.2) hm
    simp only [hsome, ↓reduceIte, Option.map_some, SSA.FiniteSum.append_left, argsR, ← hlab]
  · rename_i hnone
    have hnot : (g.blocks.lookup ℓ).isSome = false := by
      cases h : g.blocks.lookup ℓ with
      | none => rfl
      | some b =>
        exfalso
        have hmem : (ℓ, CFG.Cyclic.Versioning.compileBlock g b) ∈ (CFG.Cyclic.Versioning.compile g).blocks := by
          simp only [CFG.Cyclic.Versioning.compile, List.mem_map]
          exact ⟨_, lookup_mem'' h, rfl⟩
        exact List.findFinIdx?_eq_none_iff.mp hnone _ hmem (by simp)
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, Option.map_map]
    congr 1
    funext i
    simp

omit [DecidableEq K] in
theorem filter_param_eq {g : CFG V K Φ} {p : V} (hparam : ∀ item ∈ g.blocks, item.2.param = p) {ℓ : K}
    {b : CFG.Block V K Φ} (h : (ℓ, b) ∈ g.blocks) :
    CFG.Cyclic.Versioning.slots g b = (CFG.Cyclic.Versioning.registers g).filter (fun reg => decide (reg ≠ p)) := by
  have hp := hparam _ h
  simp only at hp
  simp only [CFG.Cyclic.Versioning.slots, hp]

variable {source : CFG V K Φ} {regs : List (V × Ty α)} {p : V} {exits : List K}
  {D : Fin exits.length → Ty α} {fields : K → List (V × Ty α)} {ptys : K → Ty α} {ann : V → Option (Ty α)}

/-- **The live-out table's typing from a typed source and the exit
invariant**, from the layout facts it uses: one shared formal, and the
register support (with and without the live-out reads) equal to `regs`. -/
theorem attach_typed_of (hparam : ∀ item ∈ source.blocks, item.2.param = p)
    (hregsA : (CFG.Cyclic.Versioning.registers (attach (liveNames fields) source)).filter
      (fun reg => decide (reg ≠ p)) = regs.map Prod.fst)
    (hsupp : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regs.map Prod.fst)
    (hty : argsTypedD source exits regs ptys D ann = true) (hinv : liveInvD source regs ptys fields ann = true) :
    argsTypedD (attach (liveNames fields) source) exits regs ptys (liveD exits D fields) ann = true := by
  have hdest : ∀ ℓ, CFG.Cyclic.Versioning.destinations source ℓ =
      (source.blocks.lookup ℓ).map fun _ => regs.map Prod.fst := by
    intro ℓ
    unfold CFG.Cyclic.Versioning.destinations CFG.Cyclic.Versioning.destinationsWith
    cases h : source.blocks.lookup ℓ with
    | none => rfl
    | some b => simp only [Option.map_some, filter_param_eq hparam (lookup_mem'' h), hsupp]
  have hdest' : ∀ ℓ, CFG.Cyclic.Versioning.destinations (attach (liveNames fields) source) ℓ =
      (source.blocks.lookup ℓ).map fun _ => regs.map Prod.fst := by
    intro ℓ
    unfold CFG.Cyclic.Versioning.destinations CFG.Cyclic.Versioning.destinationsWith
    cases h : (attach (liveNames fields) source).blocks.lookup ℓ with
    | none =>
      rw [lookup_attach] at h
      simp only [Option.map_eq_none_iff] at h
      simp [h]
    | some b =>
      have hp : b.param = p := by
        obtain ⟨item', hm, -, hp⟩ := mem_attach _ source (lookup_mem'' h)
        exact hp ▸ hparam item' hm
      rw [lookup_attach] at h
      obtain ⟨b₀, h₀, -⟩ := Option.map_eq_some_iff.mp h
      simp only [Option.map_some, CFG.Cyclic.Versioning.slots, hp, h₀]
      exact congrArg some hregsA
  have hsome : ∀ ℓ, ((attach (liveNames fields) source).blocks.lookup ℓ).isSome = (source.blocks.lookup ℓ).isSome := by
    intro ℓ
    rw [lookup_attach]
    simp
  have hjump : ∀ Γ ℓ A,
      (packJump (CFG.Cyclic.Versioning.destinations source) (argsLabelTy source exits regs ptys D) Γ ℓ A &&
        liveExitJump source fields Γ ℓ A) = true →
      attachJump (fun label => (source.blocks.lookup label).isNone) (liveNames fields)
        (packJump (CFG.Cyclic.Versioning.destinations (attach (liveNames fields) source))
          (argsLabelTy (attach (liveNames fields) source) exits regs ptys (liveD exits D fields))) Γ ℓ A = true := by
    intro Γ ℓ A h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hs, hi⟩ := h
    unfold attachJump
    cases hl : source.blocks.lookup ℓ with
    | some b =>
      simp only [packJump, hdest, hdest', hl, Option.map_some] at hs ⊢
      rw [argsLabelTy_eq] at hs ⊢
      simp only [hsome, hl] at hs ⊢
      exact hs
    | none =>
      simp only [liveExitJump, hl, Option.isSome_none, Bool.false_or, decide_eq_true_eq] at hi
      rw [hi]
      simp only [packJump, hdest, hdest', hl, Option.map_none, decide_eq_true_eq] at hs ⊢
      rw [argsLabelTy_eq] at hs ⊢
      simp only [hsome, hl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hs ⊢
      simp only [Option.isNone_none, ↓reduceIte, decide_eq_true_eq]
      obtain ⟨i, hi', rfl⟩ := hs
      refine ⟨i, hi', ?_⟩
      have hx : ℓ = exits[i] := beq_iff_eq.mp (List.findFinIdx?_eq_some_iff.mp hi').1
      simp only [liveD, ← hx]
  simp only [argsTypedD, liveInvD, List.all_eq_true] at hty hinv ⊢
  intro item hm
  simp only [attach, List.mem_map] at hm
  obtain ⟨item₀, hm₀, rfl⟩ := hm
  simp only [argsBlockTypedD] at hty ⊢
  rw [bodyTypedD_attach]
  exact bodyTypedD_mono _ hjump _ _ (bodyTypedD_and _ _ _ (hty item₀ hm₀) (hinv item₀ hm₀))

/-- **The live-out table's typing from a typed source and the exit
invariant.** -/
theorem LiveSource.attach_typed (S : LiveSource V K Φ source regs p (liveNames fields))
    (hsupp : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regs.map Prod.fst)
    (hty : argsTypedD source exits regs ptys D ann = true) (hinv : liveInvD source regs ptys fields ann = true) :
    argsTypedD (attach (liveNames fields) source) exits regs ptys (liveD exits D fields) ann = true :=
  attach_typed_of S.hparam S.hregs hsupp hty hinv

end Typing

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
