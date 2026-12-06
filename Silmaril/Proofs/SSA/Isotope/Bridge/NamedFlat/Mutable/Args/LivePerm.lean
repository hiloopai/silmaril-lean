module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LivePerm.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveSilent.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveSilent

/-! # Proofs: register layouts that differ by a permutation -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open Silmaril.Isotope.Semantics (BoundEnv encodeValue)
open LetCase.Structural.Finite.Stop.PureAtom (CVal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

section Packets

variable {V : Type 1} [DecidableEq V] {α Φ : Type} [DecidableEq α] [HasTy Φ (Ty α)]

omit [HasTy Φ (Ty α)] in
/-- `permIdx` keeps the register: name and declared type. -/
theorem getElem_permIdx (L L' : List (V × Ty α)) (h : ∀ x ∈ L, x ∈ L') (i : Fin (L.map Prod.fst).length) :
    L'[(permIdx L L' h i).val]'(by simpa using (permIdx L L' h i).isLt) = L[i.val]'(by simpa using i.isLt) := by
  simp [permIdx, List.getElem_idxOf]

omit [HasTy Φ (Ty α)] in
theorem getElem_map_fst_permIdx (L L' : List (V × Ty α)) (h : ∀ x ∈ L, x ∈ L') (i : Fin (L.map Prod.fst).length) :
    (L'.map Prod.fst)[permIdx L L' h i] = (L.map Prod.fst)[i] := by
  simp only [Fin.getElem_fin, List.getElem_map]
  rw [getElem_permIdx]

omit [HasTy Φ (Ty α)] in
/-- **`permIdx L L'` and `permIdx L' L` are inverse** on duplicate-free
layouts. -/
theorem permIdx_permIdx (L L' : List (V × Ty α)) (h : ∀ x ∈ L, x ∈ L') (h' : ∀ x ∈ L', x ∈ L)
    (hn : L.Nodup) (i : Fin (L.map Prod.fst).length) : permIdx L' L h' (permIdx L L' h i) = i := by
  apply Fin.ext
  simp only [permIdx]
  rw [List.getElem_idxOf]
  exact hn.idxOf_getElem i.val (by simpa using i.isLt)

omit [DecidableEq α] [HasTy Φ (Ty α)] in
theorem encodeValue_cast {A B : Ty α} (e : A = B) (v : CVal α Φ A) :
    encodeValue _ B (cast (congrArg (CVal α Φ) e) v) = encodeValue _ A v := by
  subst e
  rfl

omit [HasTy Φ (Ty α)] in
theorem encEnv_permEnv (L L' : List (V × Ty α)) (h : ∀ x ∈ L', x ∈ L) (ρ : BoundEnv (CVal α Φ) (regsβ L))
    (j : Fin (L'.map Prod.fst).length) : encEnv (permEnv L L' h ρ) j.val = encEnv ρ (permIdx L' L h j).val := by
  simp only [encEnv, Fin.is_lt, ↓reduceDIte, Fin.eta, permEnv]
  exact encodeValue_cast (permIdx_ty L' L h j) _

omit [HasTy Φ (Ty α)] in
/-- **Matching stores do not depend on the layout**: a store matches an
entry packet in layout `L` iff it matches the same packet read in `L'`. -/
theorem storeMatches_permEnv {L L' : List (V × Ty α)} (hp : L.Perm L') (hn : (L.map Prod.fst).Nodup)
    (ρ : BoundEnv (CVal α Φ) (regsβ L)) (store : V → Value (ULift.{1} (RAtom α Φ))) :
    StoreMatches L ρ store ↔ StoreMatches L' (permEnv L L' (fun _ hx => hp.mem_iff.mpr hx) ρ) store := by
  have hnL : L.Nodup := List.Nodup.of_map _ hn
  constructor
  · intro hm j
    rw [encEnv_permEnv, hm, getElem_map_fst_permIdx]
  · intro hm i
    have := hm (permIdx L L' (fun _ hx => hp.mem_iff.mp hx) i)
    rw [encEnv_permEnv, permIdx_permIdx _ _ _ _ hnL, getElem_map_fst_permIdx] at this
    exact this

omit [HasTy Φ (Ty α)] in
/-- **The two packet permutations are inverse.** -/
theorem permEnv_permEnv {L L' : List (V × Ty α)} (h : ∀ x ∈ L', x ∈ L) (h' : ∀ x ∈ L, x ∈ L') (hn : L.Nodup)
    (ρ : BoundEnv (CVal α Φ) (regsβ L)) : permEnv L' L h' (permEnv L L' h ρ) = ρ := by
  funext i
  simp only [permEnv]
  have key : ∀ (k : Fin (L.map Prod.fst).length) (e : k = i) (c : CVal α Φ ((regsβ L).get k) = CVal α Φ ((regsβ L).get i)),
      cast c (ρ k) = ρ i := by
    intro k e c
    subst e
    rfl
  rw [cast_cast]
  exact key _ (permIdx_permIdx L L' h' h hn i) _

omit [HasTy Φ (Ty α)] in
/-- **Quantifying over entry packets and matching stores does not depend on
the layout.** -/
theorem forall_storeMatches_perm {L L' : List (V × Ty α)} (hp : L.Perm L') (hn : (L.map Prod.fst).Nodup)
    (Q : (V → Value (ULift.{1} (RAtom α Φ))) → (V → Value (ULift.{1} (RAtom α Φ))) → Prop) :
    (∀ ρ : BoundEnv (CVal α Φ) (regsβ L), ∀ store store', StoreMatches L ρ store → StoreMatches L ρ store' →
      Q store store') ↔
    (∀ ρ : BoundEnv (CVal α Φ) (regsβ L'), ∀ store store', StoreMatches L' ρ store → StoreMatches L' ρ store' →
      Q store store') := by
  have hn' : (L'.map Prod.fst).Nodup := ((hp.map Prod.fst).nodup_iff).mp hn
  constructor
  · intro H ρ s s' hs hs'
    exact H (permEnv L' L _ ρ) s s' ((storeMatches_permEnv hp.symm hn' ρ s).mp hs)
      ((storeMatches_permEnv hp.symm hn' ρ s').mp hs')
  · intro H ρ s s' hs hs'
    exact H (permEnv L L' _ ρ) s s' ((storeMatches_permEnv hp hn ρ s).mp hs)
      ((storeMatches_permEnv hp hn ρ s').mp hs')

omit [HasTy Φ (Ty α)] in
/-- **Packet types permute**: component `i` of layout `L` is component
`permIdx L L' i` of `L'`. -/
theorem map_snd_permIdx (L L' : List (V × Ty α)) (h : ∀ x ∈ L, x ∈ L') :
    L.map Prod.snd = List.ofFn fun i : Fin (L.map Prod.fst).length =>
      (L'[(permIdx L L' h i).val]'(by simpa using (permIdx L L' h i).isLt)).2 := by
  apply List.ext_getElem (by simp)
  intro n h₁ h₂
  simp only [List.getElem_map, List.getElem_ofFn]
  rw [getElem_permIdx]

end Packets

section Typing

open CFG.Cyclic.LiveOut (attach)
open LambdaSSA.Acyclic.FlatLetCase (packL argRowTy)

universe w

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]

omit [DecidableEq K] [HasTy Φ (Ty α)] [DecidableEq α] in
theorem lookup_eq_some_iff_mem {β : Type} : ∀ {L : List (V × β)}, (L.map Prod.fst).Nodup → ∀ {x : V} {T : β},
    L.lookup x = some T ↔ (x, T) ∈ L
  | [], _, _, _ => by simp
  | (k, v) :: L, hn, x, T => by
    rw [List.map_cons, List.nodup_cons] at hn
    by_cases hx : x = k
    · subst hx
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · exact fun h => Or.inl h.symm
      · rintro (h | h)
        · exact h.symm
        · exact absurd (List.mem_map.mpr ⟨_, h, rfl⟩) hn.1
    · have hb : (x == k) = false := beq_false_of_ne hx
      simp only [List.lookup, hb, List.mem_cons, Prod.mk.injEq, hx, false_and, false_or]
      exact lookup_eq_some_iff_mem hn.2

omit [DecidableEq K] [HasTy Φ (Ty α)] [DecidableEq α] in
/-- **Lookup by name ignores the layout order.** -/
theorem lookup_perm {β : Type} {L L' : List (V × β)} (hp : L.Perm L') (hn : (L.map Prod.fst).Nodup) (x : V) :
    L.lookup x = L'.lookup x := by
  have hn' : (L'.map Prod.fst).Nodup := ((hp.map Prod.fst).nodup_iff).mp hn
  apply Option.ext
  intro T
  rw [lookup_eq_some_iff_mem hn, lookup_eq_some_iff_mem hn', hp.mem_iff]

omit [DecidableEq V] [DecidableEq K] [HasTy Φ (Ty α)] [DecidableEq α] in
/-- **A packet is typed at a layout iff every register has its declared
type.** -/
theorem packTyOf_iff (Γ : TyCtx V α) : ∀ L : List (V × Ty α),
    packTyOf Γ (L.map Prod.fst) = some (packL (L.map Prod.snd)) ↔ ∀ e ∈ L, Γ e.1 = some e.2
  | [] => by simp [packTyOf, packL]
  | (x, T) :: L => by
    simp only [List.map_cons, packTyOf, packL, List.mem_cons, forall_eq_or_imp]
    rw [← packTyOf_iff Γ L]
    cases Γ x with
    | none => simp
    | some A =>
      cases packTyOf Γ (L.map Prod.fst) with
      | none => simp
      | some P => simp

omit [DecidableEq V] [DecidableEq K] [HasTy Φ (Ty α)] [DecidableEq α] in
/-- **Packet typing by name**: two layouts that are permutations of each
other type the same packets. -/
theorem packTyOf_perm (Γ : TyCtx V α) {L L' : List (V × Ty α)} (hp : L.Perm L') :
    packTyOf Γ (L.map Prod.fst) = some (packL (L.map Prod.snd)) ↔
      packTyOf Γ (L'.map Prod.fst) = some (packL (L'.map Prod.snd)) := by
  rw [packTyOf_iff, packTyOf_iff]
  exact ⟨fun h e he => h e (hp.mem_iff.mpr he), fun h e he => h e (hp.mem_iff.mp he)⟩

omit [DecidableEq K] [HasTy Φ (Ty α)] [DecidableEq α] in
theorem argsCtx_perm {L L' : List (V × Ty α)} (hp : L.Perm L') (hn : (L.map Prod.fst).Nodup) (p : V) (P : Ty α) :
    argsCtx p P L = argsCtx p P L' := by
  funext x
  simp only [argsCtx, TyCtx.set, lookup_perm hp hn x]

omit [DecidableEq K] [HasTy Φ (Ty α)] [DecidableEq α] in
theorem regsDecl_perm {L L' : List (V × Ty α)} (hp : L.Perm L') (hn : (L.map Prod.fst).Nodup)
    (ann : V → Option (Ty α)) : regsDecl L ann = regsDecl L' ann := by
  funext x
  simp only [regsDecl, lookup_perm hp hn x]

/-- The exit invariant ignores the layout order. -/
theorem liveInvD_perm {source : CFG V K Φ} {L L' : List (V × Ty α)} (hp : L.Perm L') (hn : (L.map Prod.fst).Nodup)
    (ptys : K → Ty α) (fields : K → List (V × Ty α)) (ann : V → Option (Ty α)) :
    liveInvD source L ptys fields ann = liveInvD source L' ptys fields ann := by
  simp only [liveInvD, regsDecl_perm hp hn, argsCtx_perm hp hn]

variable {source : CFG V K Φ} {regs regsS : List (V × Ty α)} {p : V} {exits : List K}
  {D : Fin exits.length → Ty α} {fields : K → List (V × Ty α)} {ptys : K → Ty α} {ann : V → Option (Ty α)}

/-- **The live-out table's typing, by name.** The source is typed in its own
layout `regsS`, and the live-out table in `regs`, a permutation. -/
theorem attach_typed_perm (hparam : ∀ item ∈ source.blocks, item.2.param = p)
    (hregsA : (CFG.Cyclic.Versioning.registers (attach (liveNames fields) source)).filter
      (fun reg => decide (reg ≠ p)) = regs.map Prod.fst)
    (hsuppS : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regsS.map Prod.fst)
    (hp : regsS.Perm regs) (hn : (regsS.map Prod.fst).Nodup)
    (hty : argsTypedD source exits regsS ptys D ann = true) (hinv : liveInvD source regsS ptys fields ann = true) :
    argsTypedD (attach (liveNames fields) source) exits regs ptys (liveD exits D fields) ann = true := by
  have hdest : ∀ ℓ, CFG.Cyclic.Versioning.destinations source ℓ =
      (source.blocks.lookup ℓ).map fun _ => regsS.map Prod.fst := by
    intro ℓ
    unfold CFG.Cyclic.Versioning.destinations CFG.Cyclic.Versioning.destinationsWith
    cases h : source.blocks.lookup ℓ with
    | none => rfl
    | some b => simp only [Option.map_some, filter_param_eq hparam (lookup_mem'' h), hsuppS]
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
      have hp' : b.param = p := by
        obtain ⟨item', hm, -, hq⟩ := mem_attach _ source (lookup_mem'' h)
        exact hq ▸ hparam item' hm
      rw [lookup_attach] at h
      obtain ⟨b₀, h₀, -⟩ := Option.map_eq_some_iff.mp h
      simp only [Option.map_some, CFG.Cyclic.Versioning.slots, hp', h₀]
      exact congrArg some hregsA
  have hsome : ∀ ℓ, ((attach (liveNames fields) source).blocks.lookup ℓ).isSome = (source.blocks.lookup ℓ).isSome := by
    intro ℓ
    rw [lookup_attach]
    simp
  have hjump : ∀ Γ ℓ A,
      (packJump (CFG.Cyclic.Versioning.destinations source) (argsLabelTy source exits regsS ptys D) Γ ℓ A &&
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
      simp only [hsome, hl, Option.isSome_some, ↓reduceIte, Option.isNone_some, Bool.false_eq_true] at hs ⊢
      cases hP : packTyOf Γ (regsS.map Prod.fst) with
      | none => simp [hP] at hs
      | some P =>
        simp only [hP, decide_eq_true_eq, Option.some.injEq, argRowTy, Ty.product.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rw [(packTyOf_perm Γ hp).mp hP]
        simp [argRowTy]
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
  rw [bodyTypedD_attach, ← regsDecl_perm hp hn, ← argsCtx_perm hp hn]
  exact bodyTypedD_mono _ hjump _ _ (bodyTypedD_and _ _ _ (hty item₀ hm₀) (hinv item₀ hm₀))

omit [HasTy Φ (Ty α)] [DecidableEq α] in
/-- **The live-out table has the source's rows, label by label.** -/
theorem compile_attach_labels (names : K → List V) (g : CFG V K Φ) :
    (CFG.Cyclic.Versioning.compile (attach names g)).blocks.map Prod.fst =
      (CFG.Cyclic.Versioning.compile g).blocks.map Prod.fst := by
  simp [CFG.Cyclic.Versioning.compile, attach, Function.comp_def]

end Typing

section Iff

open CFG.Cyclic.LiveOut (attach)
open LambdaSSA.Acyclic.FlatLetCase (argRowTy)
open LambdaSSA.Region (packedExitType)
open LambdaSSA.Acyclic.FlatLetCase (RepairedRegionValidity isUC)
open LetCase.Structural.Finite.Stop.PureAtom (ChoiceTotal)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs regsS regsS' : List (V × Ty α)}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **Per-label typed rows line up**: row `j` of the live-out table, in
layout `regs`, has the label of source row `j`, and its packet component `i`
is the source layout's component `permIdx regs regsS i`. -/
theorem argsR_attach_perm (names : K → List V) (source : CFG V K Φ) (regs regsS : List (V × Ty α))
    (h : ∀ x ∈ regs, x ∈ regsS) (ptys : K → Ty α)
    (j : Fin (CFG.Cyclic.Versioning.compile (attach names source)).blocks.length) :
    argsR (attach names source) regs ptys j =
      argRowTy (ptys ((CFG.Cyclic.Versioning.compile source).blocks[j.val]'(by simpa [CFG.Cyclic.Versioning.compile, attach] using j.isLt)).1)
        (List.ofFn fun i : Fin (regs.map Prod.fst).length =>
          (regsS[(permIdx regs regsS h i).val]'(by simpa using (permIdx regs regsS h i).isLt)).2) := by
  have hl := compile_attach_labels names source
  have e : ((CFG.Cyclic.Versioning.compile (attach names source)).blocks[j.val]).1 =
      ((CFG.Cyclic.Versioning.compile source).blocks[j.val]'(by simpa [CFG.Cyclic.Versioning.compile, attach] using j.isLt)).1 := by
    have := List.getElem_of_eq hl (i := j.val) (by simp)
    simpa using this
  simp only [argsR, Fin.getElem_fin, e, ← map_snd_permIdx regs regsS h]

/-- **The composed iff with a permuted layout**, in the live-out table's
layout `regs`. The sources are typed in their own layout `regsS`. -/
theorem LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_perm_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {rank rank' : K → Nat} {E E' : K → Bool}
    {exits : List K} {D : Fin exits.length → Ty α} (fields : K → List (V × Ty α))
    (S : LiveSilentSource V K Φ source regs p rank E (liveNames fields))
    (S' : LiveSilentSource V K Φ source' regs p rank' E' (liveNames fields))
    (hp : regsS.Perm regs) (hp' : regsS'.Perm regs) (hT : ∀ T ∈ regsS.map Prod.snd, isUC T = true)
    {ptys : K → Ty α} (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (hP' : ∀ item ∈ source'.blocks, isUC (ptys item.1) = true)
    (P : Ty α) (he : ptys S.entryLabel = P) (he' : ptys S'.entryLabel = P)
    (ann ann' : V → Option (Ty α))
    (hsuppS : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regsS.map Prod.fst)
    (hsuppS' : (CFG.Cyclic.Versioning.registers source').filter (fun reg => decide (reg ≠ p)) = regsS'.map Prod.fst)
    (hty : argsTypedD source exits regsS ptys D ann = true) (hty' : argsTypedD source' exits regsS' ptys D ann' = true)
    (hinv : liveInvD source regsS ptys fields ann = true) (hinv' : liveInvD source' regsS' ptys fields ann' = true)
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
        StoreMatches (entryIns p P regs) ρ store → StoreMatches (entryIns p P regs) ρ store' →
        choiceObsLive pe ch source exits (liveNames fields) store (packedExitType (List.ofFn (liveD exits D fields))) =
          choiceObsLive pe ch source' exits (liveNames fields) store'
            (packedExitType (List.ofFn (liveD exits D fields))) := by
  have hn : (regsS.map Prod.fst).Nodup := ((hp.map Prod.fst).nodup_iff).mpr S.hnodup
  have hTr : ∀ T ∈ regs.map Prod.snd, isUC T = true := fun T h => hT T ((hp.map Prod.snd).mem_iff.mpr h)
  have hPa : ∀ item ∈ (attach (liveNames fields) source).blocks, isUC (ptys item.1) = true := fun item h => by
    obtain ⟨item', hm, hl, -⟩ := mem_attach _ source h
    rw [← hl]
    exact hP item' hm
  have hPa' : ∀ item ∈ (attach (liveNames fields) source').blocks, isUC (ptys item.1) = true := fun item h => by
    obtain ⟨item', hm, hl, -⟩ := mem_attach _ source' h
    rw [← hl]
    exact hP' item' hm
  rw [SilentExitSource.compiledRegionValidity_iff_choiceObs hvis S.toAttach S'.toAttach hTr hPa hPa' P he he' ann ann'
    (attach_typed_perm S.hparam S.hregs hsuppS hp hn hty hinv)
    (attach_typed_perm S'.hparam S'.hregs hsuppS' hp' (((hp'.map Prod.fst).nodup_iff).mpr S'.hnodup) hty' hinv') accepted accepted' hg hg']
  simp only [choiceObs_attach]
  rfl

/-- **The same iff, in the source's own layout `regsS`**: entry packets
are read through the explicit permutation `permEnv`. -/
theorem LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_permS_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {rank rank' : K → Nat} {E E' : K → Bool}
    {exits : List K} {D : Fin exits.length → Ty α} (fields : K → List (V × Ty α))
    (S : LiveSilentSource V K Φ source regs p rank E (liveNames fields))
    (S' : LiveSilentSource V K Φ source' regs p rank' E' (liveNames fields))
    (hp : regsS.Perm regs) (hp' : regsS'.Perm regs) (hT : ∀ T ∈ regsS.map Prod.snd, isUC T = true)
    {ptys : K → Ty α} (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (hP' : ∀ item ∈ source'.blocks, isUC (ptys item.1) = true)
    (P : Ty α) (he : ptys S.entryLabel = P) (he' : ptys S'.entryLabel = P)
    (ann ann' : V → Option (Ty α))
    (hsuppS : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regsS.map Prod.fst)
    (hsuppS' : (CFG.Cyclic.Versioning.registers source').filter (fun reg => decide (reg ≠ p)) = regsS'.map Prod.fst)
    (hty : argsTypedD source exits regsS ptys D ann = true) (hty' : argsTypedD source' exits regsS' ptys D ann' = true)
    (hinv : liveInvD source regsS ptys fields ann = true) (hinv' : liveInvD source' regsS' ptys fields ann' = true)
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
      ∀ ρ : BoundEnv (CVal α Φ) (regsβ (entryIns p P regsS)),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        StoreMatches (entryIns p P regsS) ρ store → StoreMatches (entryIns p P regsS) ρ store' →
        choiceObsLive pe ch source exits (liveNames fields) store (packedExitType (List.ofFn (liveD exits D fields))) =
          choiceObsLive pe ch source' exits (liveNames fields) store'
            (packedExitType (List.ofFn (liveD exits D fields))) := by
  rw [LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_perm_proof hvis fields S S' hp hp' hT hP hP' P he he'
    ann ann' hsuppS hsuppS' hty hty' hinv hinv' accepted accepted' hg hg']
  have hnE : ((entryIns p P regs).map Prod.fst).Nodup := by
    simp only [entryIns, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, S.hnodup⟩
    have := congrArg (fun l => p ∈ l) S.hregs
    simp only [List.mem_filter, decide_eq_true_eq, ne_eq, not_true_eq_false, and_false] at this
    exact (this ▸ hm : False)
  exact forall_congr' fun ch => imp_congr_right fun _ =>
    forall_storeMatches_perm (List.Perm.cons _ hp.symm) hnE _

end Iff

end Silmaril.Isotope.Bridge.NamedFlat
