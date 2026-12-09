module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveExt.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LivePerm.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LivePerm

/-! # Proofs: live-out selections that add new registers -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL

universe w

section Weaken

variable {V K : Type w} [DecidableEq V] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α] {extra : List (V × Ty α)}

omit [HasTy Φ (Ty α)] [DecidableEq α] in
theorem extCtx_valTy (Γ : TyCtx V α) : ∀ a : Val V, (∀ x ∈ valNames a, extra.lookup x = none) →
    valTy (extCtx extra Γ) a = valTy Γ a
  | .var x, h => by simp [valTy, extCtx, h x (by simp [valNames])]
  | .unit, _ => rfl
  | .pair a b, h => by
    simp only [valTy]
    rw [extCtx_valTy Γ a (fun x hx => h x (by simp [valNames, hx])),
      extCtx_valTy Γ b (fun x hx => h x (by simp [valNames, hx]))]

theorem extCtx_opTy (Γ : TyCtx V α) (o : Op V Φ) (h : ∀ x ∈ opNames o, extra.lookup x = none) :
    opTy (extCtx extra Γ) o = opTy Γ o := by
  cases o <;> simp only [opTy, opNames] at h ⊢ <;> rw [extCtx_valTy Γ _ h]

theorem extCtx_opCheck (Γ : TyCtx V α) (e : Option (Ty α)) (o : Op V Φ) (h : ∀ x ∈ opNames o, extra.lookup x = none) :
    opCheck (extCtx extra Γ) e o = opCheck Γ e o := by
  cases o <;> simp only [opCheck, opNames] at h ⊢
  · exact extCtx_opTy Γ _ h
  · exact extCtx_opTy Γ _ h
  · rw [extCtx_valTy Γ _ h]
  · rw [extCtx_valTy Γ _ h]
  · exact extCtx_opTy Γ _ h

omit [HasTy Φ (Ty α)] [DecidableEq α] in
theorem extCtx_set (Γ : TyCtx V α) {y : V} (hy : extra.lookup y = none) (A : Ty α) :
    (extCtx extra Γ).set y A = extCtx extra (Γ.set y A) := by
  funext k
  simp only [TyCtx.set, extCtx]
  by_cases hk : k = y
  · subst hk
    simp [hy]
  · simp [hk]

/-- **Weakening a terminator's typing** with untouched registers. -/
theorem termTyped_ext {J J' : TyCtx V α → K → Ty α → Bool}
    (hJ : ∀ Γ ℓ A, J Γ ℓ A = true → J' (extCtx extra Γ) ℓ A = true) :
    ∀ (Γ : TyCtx V α) (t : CFG.Term V K Φ), (∀ x ∈ termNames t, extra.lookup x = none) →
      termTyped J Γ t = true → termTyped J' (extCtx extra Γ) t = true
  | Γ, .br ℓ a, hN, h => by
    simp only [termTyped] at h ⊢
    rw [extCtx_valTy Γ a hN]
    cases hv : valTy Γ a with
    | none => simp [hv] at h
    | some A =>
      simp only [hv] at h ⊢
      exact hJ _ _ _ h
  | Γ, .case o x t y u, hN, h => by
    have ho : ∀ z ∈ opNames o, extra.lookup z = none := fun z hz => hN z (by simp [termNames, hz])
    have hx : extra.lookup x = none := hN x (by simp [termNames])
    have hy : extra.lookup y = none := hN y (by simp [termNames])
    have ht : ∀ z ∈ termNames t, extra.lookup z = none := fun z hz => hN z (by simp [termNames, hz])
    have hu : ∀ z ∈ termNames u, extra.lookup z = none := fun z hz => hN z (by simp [termNames, hz])
    simp only [termTyped] at h ⊢
    rw [extCtx_opTy Γ o ho]
    cases hop : opTy Γ o with
    | none => simp [hop] at h
    | some T =>
      cases T with
      | coprod A B =>
        simp only [hop, Bool.and_eq_true] at h ⊢
        rw [extCtx_set Γ hx, extCtx_set Γ hy]
        exact ⟨termTyped_ext hJ _ t ht h.1, termTyped_ext hJ _ u hu h.2⟩
      | _ => simp [hop] at h

/-- **Weakening a body's typing** with untouched registers. The
declarations may differ only at the new registers. -/
theorem bodyTypedD_ext {decl decl' : V → Option (Ty α)} (hD : ∀ x, extra.lookup x = none → decl' x = decl x)
    {J J' : TyCtx V α → K → Ty α → Bool}
    (hJ : ∀ Γ ℓ A, J Γ ℓ A = true → J' (extCtx extra Γ) ℓ A = true) :
    ∀ (Γ : TyCtx V α) (b : CFG.Body V K Φ), (∀ x ∈ bodyNames b, extra.lookup x = none) →
      bodyTypedD decl J Γ b = true → bodyTypedD decl' J' (extCtx extra Γ) b = true
  | Γ, .term t, hN, h => termTyped_ext hJ Γ t hN h
  | Γ, .let1 x o b, hN, h => by
    have ho : ∀ z ∈ opNames o, extra.lookup z = none := fun z hz => hN z (by simp [bodyNames, hz])
    have hx : extra.lookup x = none := hN x (by simp [bodyNames])
    have hb : ∀ z ∈ bodyNames b, extra.lookup z = none := fun z hz => hN z (by simp [bodyNames, hz])
    simp only [bodyTypedD] at h ⊢
    rw [extCtx_opCheck Γ _ o ho, hD x hx]
    cases hop : opCheck Γ (decl x) o with
    | none => simp [hop] at h
    | some A =>
      simp only [hop] at h ⊢
      rw [extCtx_set Γ hx]
      exact bodyTypedD_ext hD hJ _ b hb h
  | Γ, .let2 x y o b, hN, h => by
    have ho : ∀ z ∈ opNames o, extra.lookup z = none := fun z hz => hN z (by simp [bodyNames, hz])
    have hx : extra.lookup x = none := hN x (by simp [bodyNames])
    have hy : extra.lookup y = none := hN y (by simp [bodyNames])
    have hb : ∀ z ∈ bodyNames b, extra.lookup z = none := fun z hz => hN z (by simp [bodyNames, hz])
    simp only [bodyTypedD] at h ⊢
    rw [extCtx_opTy Γ o ho]
    cases hop : opTy Γ o with
    | none => simp [hop] at h
    | some T =>
      cases T with
      | product A B =>
        simp only [hop] at h ⊢
        rw [extCtx_set Γ hx, extCtx_set _ hy]
        exact bodyTypedD_ext hD hJ _ b hb h
      | _ => simp [hop] at h

end Weaken

section Typing

open CFG.Cyclic.LiveOut (attach)
open LambdaSSA.Acyclic.FlatLetCase (packL argRowTy)

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]

omit [DecidableEq K] [HasTy Φ (Ty α)] [DecidableEq α] in
theorem lookup_append' {β : Type} : ∀ (L M : List (V × β)) (x : V), (L ++ M).lookup x = (L.lookup x).or (M.lookup x)
  | [], _, _ => by simp
  | (k, v) :: L, M, x => by
    by_cases hx : x = k
    · subst hx
      simp [List.lookup]
    · have hb : (x == k) = false := beq_false_of_ne hx
      simp only [List.cons_append, List.lookup, hb]
      exact lookup_append' L M x

omit [DecidableEq K] [HasTy Φ (Ty α)] [DecidableEq α] in
theorem lookup_none_of_not_mem {β : Type} {L : List (V × β)} {x : V} (h : x ∉ L.map Prod.fst) : L.lookup x = none :=
  List.lookup_eq_none_iff.mpr fun q hq => by
    have : x ≠ q.1 := fun e => h (List.mem_map.mpr ⟨q, hq, e.symm⟩)
    simpa using this

omit [DecidableEq K] [HasTy Φ (Ty α)] [DecidableEq α] in
/-- An untouched register occurs nowhere in the source. -/
theorem untouched_spec {g : CFG V K Φ} {x : V} (h : Untouched g x = true) :
    x ∉ bodyNames g.entry ∧ ∀ item ∈ g.blocks, item.2.param ≠ x ∧ x ∉ bodyNames item.2.body := by
  simp only [Untouched, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨fun hm => by simp [hm] at h₁, fun item hi => ⟨(h₂ item hi).1, fun hm => ?_⟩⟩
  have := (h₂ item hi).2
  simp [hm] at this

variable {source : CFG V K Φ} {regs regsS extra : List (V × Ty α)} {p : V} {exits : List K}
  {D : Fin exits.length → Ty α} {fields : K → List (V × Ty α)} {ptys : K → Ty α} {ann : V → Option (Ty α)}

omit [DecidableEq K] [HasTy Φ (Ty α)] [DecidableEq α] in
/-- **The extended entry environment is the live-out table's.** -/
theorem extCtx_argsCtx (hp : (regsS ++ extra).Perm regs) (hn : (regs.map Prod.fst).Nodup)
    (hpx : extra.lookup p = none) (P : Ty α) :
    extCtx extra (argsCtx p P regsS) = argsCtx p P regs := by
  have hn' : ((regsS ++ extra).map Prod.fst).Nodup := ((hp.map Prod.fst).nodup_iff).mpr hn
  funext x
  simp only [extCtx, argsCtx, TyCtx.set]
  rw [← lookup_perm hp hn' x, lookup_append']
  by_cases hx : x = p
  · subst hx
    simp [hpx]
  · simp only [hx, ↓reduceIte]
    cases he : extra.lookup x with
    | none => simp
    | some T =>
      have hmem : x ∈ extra.map Prod.fst :=
        List.mem_map.mpr ⟨(x, T), (lookup_eq_some_iff_mem (List.Nodup.of_append_right (by simpa using hn')) |>.mp he), rfl⟩
      have hnot : x ∉ regsS.map Prod.fst := by
        rw [List.map_append] at hn'
        exact fun h => (List.nodup_append.mp hn').2.2 _ h _ hmem rfl
      simp [lookup_none_of_not_mem hnot]

/-- **The live-out table's typing with new registers**, from the source typed
in its own layout `regsS` and the residual exit invariant on `oldFields`.
The new registers are untouched by the source, and each selected new
register is declared with its type (`hfx`). The live-out layout `regs` is a
permutation of `regsS ++ extra`. -/
theorem attach_typed_ext (hparam : ∀ item ∈ source.blocks, item.2.param = p)
    (hregsA : (CFG.Cyclic.Versioning.registers (attach (liveNames fields) source)).filter
      (fun reg => decide (reg ≠ p)) = regs.map Prod.fst)
    (hsuppS : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regsS.map Prod.fst)
    (hp : (regsS ++ extra).Perm regs) (hn : (regs.map Prod.fst).Nodup)
    (hU : ∀ x ∈ extra.map Prod.fst, Untouched source x = true)
    (hpx : extra.lookup p = none)
    (hfx : ∀ ℓ, ∀ e ∈ fields ℓ, e.1 ∈ extra.map Prod.fst → e ∈ extra)
    (hty : argsTypedD source exits regsS ptys D ann = true)
    (hinv : liveInvD source regsS ptys (oldFields extra fields) ann = true) :
    argsTypedD (attach (liveNames fields) source) exits regs ptys (liveD exits D fields) ann = true := by
  have hn' : ((regsS ++ extra).map Prod.fst).Nodup := ((hp.map Prod.fst).nodup_iff).mpr hn
  have hnx : (extra.map Prod.fst).Nodup := List.Nodup.of_append_right (by simpa using hn')
  have hdisj : ∀ x ∈ regsS.map Prod.fst, x ∉ extra.map Prod.fst := by
    intro x hx hx'
    rw [List.map_append] at hn'
    exact (List.nodup_append.mp hn').2.2 _ hx _ hx' rfl
  have hextra : ∀ e ∈ extra, extra.lookup e.1 = some e.2 := fun e he =>
    (lookup_eq_some_iff_mem hnx).mpr he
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
        liveExitJump source (oldFields extra fields) Γ ℓ A) = true →
      attachJump (fun label => (source.blocks.lookup label).isNone) (liveNames fields)
        (packJump (CFG.Cyclic.Versioning.destinations (attach (liveNames fields) source))
          (argsLabelTy (attach (liveNames fields) source) exits regs ptys (liveD exits D fields)))
        (extCtx extra Γ) ℓ A = true := by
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
        have hall := (packTyOf_iff Γ regsS).mp hP
        have hall' : ∀ e ∈ regsS ++ extra, extCtx extra Γ e.1 = some e.2 := by
          intro e he
          rcases List.mem_append.mp he with he | he
          · simp only [extCtx, lookup_none_of_not_mem (hdisj _ (List.mem_map.mpr ⟨e, he, rfl⟩)), Option.none_or]
            exact hall e he
          · simp only [extCtx, hextra e he, Option.some_or]
        rw [(packTyOf_perm (extCtx extra Γ) hp).mp ((packTyOf_iff _ _).mpr hall')]
        simp [argRowTy]
    | none =>
      simp only [liveExitJump, hl, Option.isSome_none, Bool.false_or, decide_eq_true_eq] at hi
      have hold := (packTyOf_iff Γ (oldFields extra fields ℓ)).mp hi
      have hsel : packTyOf (extCtx extra Γ) (liveNames fields ℓ) = some (packL ((fields ℓ).map Prod.snd)) := by
        apply (packTyOf_iff _ _).mpr
        intro e he
        by_cases hx : e.1 ∈ extra.map Prod.fst
        · simp only [extCtx, hextra e (hfx ℓ e he hx), Option.some_or]
        · have heo : e ∈ oldFields extra fields ℓ := by
            simp only [oldFields, List.mem_filter]
            refine ⟨he, ?_⟩
            simpa using hx
          simp only [extCtx, lookup_none_of_not_mem hx, Option.none_or]
          exact hold e heo
      rw [hsel]
      simp only [packJump, hdest, hdest', hl, Option.map_none, decide_eq_true_eq] at hs ⊢
      rw [argsLabelTy_eq] at hs ⊢
      simp only [hsome, hl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hs ⊢
      simp only [Option.isNone_none, ↓reduceIte, decide_eq_true_eq]
      obtain ⟨i, hi', rfl⟩ := hs
      refine ⟨i, hi', ?_⟩
      have hx : ℓ = exits[i] := beq_iff_eq.mp (List.findFinIdx?_eq_some_iff.mp hi').1
      simp only [liveD, ← hx]
  have hdecl : ∀ x, extra.lookup x = none → regsDecl regs ann x = regsDecl regsS ann x := by
    intro x hx
    simp only [regsDecl]
    rw [← lookup_perm hp hn' x, lookup_append', hx, Option.or_none]
  simp only [argsTypedD, liveInvD, List.all_eq_true] at hty hinv ⊢
  intro item hm
  simp only [attach, List.mem_map] at hm
  obtain ⟨item₀, hm₀, rfl⟩ := hm
  simp only [argsBlockTypedD] at hty ⊢
  have h₁ := hty item₀ hm₀
  have h₂ := hinv item₀ hm₀
  rw [hparam item₀ hm₀] at h₁ h₂ ⊢
  rw [bodyTypedD_attach, ← extCtx_argsCtx hp hn hpx]
  have hN : ∀ x ∈ bodyNames item₀.2.body, extra.lookup x = none := by
    intro x hx
    apply lookup_none_of_not_mem
    intro hxe
    exact (untouched_spec (hU x hxe)).2 item₀ hm₀ |>.2 hx
  exact bodyTypedD_ext hdecl hjump _ _ hN (bodyTypedD_and _ _ _ h₁ h₂)

end Typing

section Frame

/-! ## Untouched registers keep their supplied values -/

universe u v

variable {V K : Type w} {F : Type} {M : Type w → Type u} {α : Type w} [Monad M] [LawfulMonad M] [DecidableEq V]

omit [Monad M] [LawfulMonad M] in
theorem upd_comm (σ : V → α) {x y : V} (h : y ≠ x) (c a : α) :
    upd (upd σ x c) y a = upd (upd σ y a) x c := by
  funext z
  simp only [upd]
  by_cases hz : z = y
  · subst hz
    simp [h]
  · simp [hz]

omit [Monad M] [LawfulMonad M] in
theorem valEval_frame (m : Model F M α) (σ : V → α) (x : V) (c : α) :
    ∀ a : Val V, x ∉ valNames a → a.eval m (upd σ x c) = a.eval m σ
  | .var y, h => by
    have : y ≠ x := fun e => h (by simp [valNames, e])
    simp [Val.eval, upd, this]
  | .unit, _ => rfl
  | .pair a b, h => by
    simp only [Val.eval]
    rw [valEval_frame m σ x c a (fun ha => h (by simp [valNames, ha])),
      valEval_frame m σ x c b (fun hb => h (by simp [valNames, hb]))]

omit [LawfulMonad M] in
theorem opEval_frame (m : Model F M α) (σ : V → α) (x : V) (c : α) (o : Op V F) (h : x ∉ opNames o) :
    o.eval m (upd σ x c) = o.eval m σ := by
  cases o <;> simp only [Op.eval, opNames] at h ⊢ <;> rw [valEval_frame m σ x c _ h]

omit [LawfulMonad M] in
/-- **A terminator that never mentions `x` runs the same with `x` set, and
leaves it set.** -/
theorem termExec_frame (m : Model F M α) {R : Type w} (x : V) (c : α) :
    ∀ (t : CFG.Term V K F) (j : K → α → (V → α) → M R) (σ : V → α), x ∉ termNames t →
      t.exec m j (upd σ x c) = t.exec m (fun ℓ a σ' => j ℓ a (upd σ' x c)) σ
  | .br k a, j, σ, h => by
    simp only [CFG.Term.exec]
    rw [valEval_frame m σ x c a h]
  | .case o y t z u, j, σ, h => by
    have ho : x ∉ opNames o := fun hx => h (by simp [termNames, hx])
    have hy : y ≠ x := fun e => h (by simp [termNames, e])
    have hz : z ≠ x := fun e => h (by simp [termNames, e])
    have ht : x ∉ termNames t := fun hx => h (by simp [termNames, hx])
    have hu : x ∉ termNames u := fun hx => h (by simp [termNames, hx])
    simp only [CFG.Term.exec]
    rw [opEval_frame m σ x c o ho]
    congr 1
    funext r
    cases r with
    | inl a =>
      simp only
      rw [upd_comm σ hy, termExec_frame m x c t j _ ht]
    | inr b =>
      simp only
      rw [upd_comm σ hz, termExec_frame m x c u j _ hu]

omit [LawfulMonad M] in
/-- **A body that never mentions `x` runs the same with `x` set, and leaves
it set.** -/
theorem bodyExec_frame (m : Model F M α) {R : Type w} (x : V) (c : α) :
    ∀ (b : CFG.Body V K F) (j : K → α → (V → α) → M R) (σ : V → α), x ∉ bodyNames b →
      b.exec m j (upd σ x c) = b.exec m (fun ℓ a σ' => j ℓ a (upd σ' x c)) σ
  | .term t, j, σ, h => termExec_frame m x c t j σ h
  | .let1 y o b, j, σ, h => by
    have ho : x ∉ opNames o := fun hx => h (by simp [bodyNames, hx])
    have hy : y ≠ x := fun e => h (by simp [bodyNames, e])
    have hb : x ∉ bodyNames b := fun hx => h (by simp [bodyNames, hx])
    simp only [CFG.Body.exec]
    rw [opEval_frame m σ x c o ho]
    congr 1
    funext a
    rw [upd_comm σ hy, bodyExec_frame m x c b j _ hb]
  | .let2 y z o b, j, σ, h => by
    have ho : x ∉ opNames o := fun hx => h (by simp [bodyNames, hx])
    have hy : y ≠ x := fun e => h (by simp [bodyNames, e])
    have hz : z ≠ x := fun e => h (by simp [bodyNames, e])
    have hb : x ∉ bodyNames b := fun hx => h (by simp [bodyNames, hx])
    simp only [CFG.Body.exec]
    rw [opEval_frame m σ x c o ho]
    congr 1
    funext q
    rw [upd_comm σ hy, upd_comm _ hz, bodyExec_frame m x c b j _ hb]

/-- Execution commutes with mapping the continuation's result. -/
theorem termExec_map (m : Model F M α) {R S : Type w} (f : R → S) :
    ∀ (t : CFG.Term V K F) (j : K → α → (V → α) → M R) (σ : V → α),
      f <$> t.exec m j σ = t.exec m (fun ℓ a σ' => f <$> j ℓ a σ') σ
  | .br k a, j, σ => rfl
  | .case o y t z u, j, σ => by
    simp only [CFG.Term.exec, map_bind]
    congr 1
    funext r
    cases r with
    | inl a => exact termExec_map m f t j _
    | inr b => exact termExec_map m f u j _

theorem bodyExec_map (m : Model F M α) {R S : Type w} (f : R → S) :
    ∀ (b : CFG.Body V K F) (j : K → α → (V → α) → M R) (σ : V → α),
      f <$> b.exec m j σ = b.exec m (fun ℓ a σ' => f <$> j ℓ a σ') σ
  | .term t, j, σ => termExec_map m f t j σ
  | .let1 y o b, j, σ => by
    simp only [CFG.Body.exec, map_bind]
    congr 1
    funext a
    exact bodyExec_map m f b j _
  | .let2 y z o b, j, σ => by
    simp only [CFG.Body.exec, map_bind]
    congr 1
    funext q
    exact bodyExec_map m f b j _

variable [DecidableEq K]

/-- **One table step keeps an untouched register.** -/
theorem step_frame (m : Model F M α) (blocks : List (K × CFG.Block V K F)) (x : V) (c : α)
    (hB : ∀ item ∈ blocks, item.2.param ≠ x ∧ x ∉ bodyNames item.2.body) (t : CFG.Cyclic.Transfer V K α) :
    CFG.Cyclic.step m blocks (frameT x c t) = Sum.map (frameT x c) (frameT x c) <$> CFG.Cyclic.step m blocks t := by
  obtain ⟨ℓ, a, σ⟩ := t
  simp only [CFG.Cyclic.step, frameT]
  cases hl : blocks.lookup ℓ with
  | none => simp [frameT]
  | some block =>
    simp only
    have hb := hB _ (lookup_mem'' hl)
    rw [upd_comm σ hb.1, bodyExec_frame m x c block.body _ _ hb.2, bodyExec_map]
    congr 1
    funext ℓ' a' σ'
    simp [frameT]

end Frame

section Iter

universe u v

variable {E : Type u → Type u} {T : Type v}

/-- **Iteration commutes with a step-respecting frame.** If `f (h t)` is
`f t` with `h` applied on both sides, then iterating from `h t` is `h`
after iterating from `t`. -/
theorem iter_frame (f : T → Silmaril.Elgot.ITree.Tree E (T ⊕ T)) (h : T → T)
    (hf : ∀ t, f (h t) = Sum.map h h <$> f t) (t : T) :
    Silmaril.Elgot.iter f (h t) = h <$> Silmaril.Elgot.iter f t := by
  have hnat := congrFun (Silmaril.Elgot.ITree.iterate_naturality f (Silmaril.Elgot.liftPure h)) t
  have hunif := congrFun (Silmaril.Elgot.ITree.iterate_uniformity (Silmaril.Elgot.mapReturn f
    (Silmaril.Elgot.liftPure h)) f h (by
      funext s
      simp only [Bind.kleisliRight, Silmaril.Elgot.mapReturn, Silmaril.Elgot.liftPure, Function.comp_def,
        bind_assoc, pure_bind, hf, map_eq_pure_bind]
      congr 1
      funext r
      cases r <;> simp)) t
  simp only [Bind.kleisliRight, Silmaril.Elgot.liftPure, Function.comp_def, pure_bind] at hnat hunif
  rw [← hunif, ← hnat, map_eq_pure_bind]

end Iter

section Run

universe u

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {F : Type} {E : Type u → Type u} {α : Type w}

/-- **A whole run from a store with `x := c` is the run from the store, with
`x := c` in its result**, for `x` untouched by the source. -/
theorem run_frame (m : Model F (Silmaril.Elgot.ITree.Tree E) α) (g : CFG V K F) {x : V}
    (hU : Untouched g x = true) (c : α) (σ : V → α) :
    CFG.Cyclic.run m g (upd σ x c) = frameT x c <$> CFG.Cyclic.run m g σ := by
  have hs := untouched_spec hU
  unfold CFG.Cyclic.run
  rw [bodyExec_frame m x c g.entry _ σ hs.1, bodyExec_map]
  congr 1
  funext ℓ a σ'
  exact iter_frame _ (frameT x c) (step_frame m g.blocks x c hs.2) (ℓ, a, σ')

omit [DecidableEq V] in
theorem upd_self [DecidableEq V] (σ : V → α) (x : V) : upd σ x (σ x) = σ := by
  funext y
  simp only [upd]
  split <;> simp_all

/-- **Untouched registers keep their supplied values to every result.** -/
theorem run_keeps (m : Model F (Silmaril.Elgot.ITree.Tree E) α) (g : CFG V K F) {x : V}
    (hU : Untouched g x = true) (σ : V → α) :
    CFG.Cyclic.run m g σ = frameT x (σ x) <$> CFG.Cyclic.run m g σ := by
  conv_lhs => rw [← upd_self σ x]
  exact run_frame m g hU (σ x) σ

end Run

section Observe

open LambdaSSA.Semantics.Interaction (mapTree mapTransfer liftPrim Event)
open LetCase.Structural.Finite.Stop.PureAtom (Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- **The new exit fields observe the supplied values**: the live-out run
reads each exit's selection from a final store in which the untouched `x`
still holds its initial value `store x`. -/
theorem choiceRunLive_keeps (pe : ε) (ch : Choice α Φ) (g : CFG V K Φ) (exits : List K) (names : K → List V)
    {x : V} (hU : Untouched g x = true) (store : V → Value (ULift.{1} (RAtom α Φ))) :
    choiceRunLive pe ch g exits names store =
      mapTree (mapTransfer ULift.down)
        (CFG.Cyclic.run (treeModel (liftPrim ULift.up ULift.down (choicePrimitive pe ch))) g store >>= fun t =>
          pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs
            (CFG.Cyclic.LiveOut.project (treeModel (liftPrim ULift.up ULift.down (choicePrimitive pe ch))) names
              (frameT x (store x) t))))) := by
  unfold choiceRunLive
  have hk := run_keeps (treeModel (liftPrim ULift.up ULift.down (choicePrimitive pe ch))) g hU store
  conv_lhs => rw [hk]
  rw [map_eq_pure_bind, bind_assoc]
  simp only [pure_bind]

end Observe

section Packets

open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

variable {V : Type 1} [DecidableEq V] {α Φ : Type} [DecidableEq α] [HasTy Φ (Ty α)]

omit [HasTy Φ (Ty α)] in
/-- **Projecting an expanded packet back**: a store matching a packet in a
layout matches its restriction to any sub-layout. In particular the expanded
entry packet restricted to the source layout is the old initial state. -/
theorem storeMatches_sub {L L' : List (V × Ty α)} (h : ∀ x ∈ L', x ∈ L) (ρ : BoundEnv (CVal α Φ) (regsβ L))
    (store : V → Value (ULift.{1} (RAtom α Φ))) (hm : StoreMatches L ρ store) :
    StoreMatches L' (permEnv L L' h ρ) store := by
  intro j
  rw [encEnv_permEnv, hm, getElem_map_fst_permIdx]

end Packets

section Iff

open CFG.Cyclic.LiveOut (attach)
open LambdaSSA.Region (packedExitType)
open LambdaSSA.Acyclic.FlatLetCase (RepairedRegionValidity isUC)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs regsS regsS' extra extra' : List (V × Ty α)}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] [DecidableEq α] in
/-- The shared formal is never a new register: the entry reads it. -/
theorem LiveSilentSource.formal_not_extra {source : CFG V K Φ} {p : V} {rank : K → Nat} {E : K → Bool}
    {names : K → List V} (S : LiveSilentSource V K Φ source regs p rank E names)
    (hU : ∀ x ∈ extra.map Prod.fst, Untouched source x = true) : extra.lookup p = none := by
  apply lookup_none_of_not_mem
  intro hp
  have := (untouched_spec (hU p hp)).1
  rw [S.hentry] at this
  exact this (by simp [bodyNames, termNames, valNames])

/-- **The composed iff with new registers**, in the live-out table's layout
`regs`, a permutation of `regsS ++ extra`. -/
theorem LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_ext_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {rank rank' : K → Nat} {E E' : K → Bool}
    {exits : List K} {D : Fin exits.length → Ty α} (fields : K → List (V × Ty α))
    (S : LiveSilentSource V K Φ source regs p rank E (liveNames fields))
    (S' : LiveSilentSource V K Φ source' regs p rank' E' (liveNames fields))
    (hp : (regsS ++ extra).Perm regs) (hp' : (regsS' ++ extra').Perm regs)
    (hU : ∀ x ∈ extra.map Prod.fst, Untouched source x = true)
    (hU' : ∀ x ∈ extra'.map Prod.fst, Untouched source' x = true)
    (hfx : ∀ ℓ, ∀ e ∈ fields ℓ, e.1 ∈ extra.map Prod.fst → e ∈ extra)
    (hfx' : ∀ ℓ, ∀ e ∈ fields ℓ, e.1 ∈ extra'.map Prod.fst → e ∈ extra')
    (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
    {ptys : K → Ty α} (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (hP' : ∀ item ∈ source'.blocks, isUC (ptys item.1) = true)
    (P : Ty α) (he : ptys S.entryLabel = P) (he' : ptys S'.entryLabel = P)
    (ann ann' : V → Option (Ty α))
    (hsuppS : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regsS.map Prod.fst)
    (hsuppS' : (CFG.Cyclic.Versioning.registers source').filter (fun reg => decide (reg ≠ p)) = regsS'.map Prod.fst)
    (hty : argsTypedD source exits regsS ptys D ann = true) (hty' : argsTypedD source' exits regsS' ptys D ann' = true)
    (hinv : liveInvD source regsS ptys (oldFields extra fields) ann = true)
    (hinv' : liveInvD source' regsS' ptys (oldFields extra' fields) ann' = true)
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
  have hPa : ∀ item ∈ (attach (liveNames fields) source).blocks, isUC (ptys item.1) = true := fun item h => by
    obtain ⟨item', hm, hl, -⟩ := mem_attach _ source h
    rw [← hl]
    exact hP item' hm
  have hPa' : ∀ item ∈ (attach (liveNames fields) source').blocks, isUC (ptys item.1) = true := fun item h => by
    obtain ⟨item', hm, hl, -⟩ := mem_attach _ source' h
    rw [← hl]
    exact hP' item' hm
  rw [SilentExitSource.compiledRegionValidity_iff_choiceObs hvis S.toAttach S'.toAttach hT hPa hPa' P he he' ann ann'
    (attach_typed_ext S.hparam S.hregs hsuppS hp S.hnodup hU (S.formal_not_extra hU) hfx hty hinv)
    (attach_typed_ext S'.hparam S'.hregs hsuppS' hp' S'.hnodup hU' (S'.formal_not_extra hU') hfx' hty' hinv')
    accepted accepted' hg hg']
  simp only [choiceObs_attach]
  rfl

/-- **The same iff, with entry packets in the expanded source layout**
`regsS ++ extra`: the old inputs, then one explicit input slot per new
register. -/
theorem LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_extS_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {rank rank' : K → Nat} {E E' : K → Bool}
    {exits : List K} {D : Fin exits.length → Ty α} (fields : K → List (V × Ty α))
    (S : LiveSilentSource V K Φ source regs p rank E (liveNames fields))
    (S' : LiveSilentSource V K Φ source' regs p rank' E' (liveNames fields))
    (hp : (regsS ++ extra).Perm regs) (hp' : (regsS' ++ extra').Perm regs)
    (hU : ∀ x ∈ extra.map Prod.fst, Untouched source x = true)
    (hU' : ∀ x ∈ extra'.map Prod.fst, Untouched source' x = true)
    (hfx : ∀ ℓ, ∀ e ∈ fields ℓ, e.1 ∈ extra.map Prod.fst → e ∈ extra)
    (hfx' : ∀ ℓ, ∀ e ∈ fields ℓ, e.1 ∈ extra'.map Prod.fst → e ∈ extra')
    (hT : ∀ T ∈ regs.map Prod.snd, isUC T = true)
    {ptys : K → Ty α} (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (hP' : ∀ item ∈ source'.blocks, isUC (ptys item.1) = true)
    (P : Ty α) (he : ptys S.entryLabel = P) (he' : ptys S'.entryLabel = P)
    (ann ann' : V → Option (Ty α))
    (hsuppS : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regsS.map Prod.fst)
    (hsuppS' : (CFG.Cyclic.Versioning.registers source').filter (fun reg => decide (reg ≠ p)) = regsS'.map Prod.fst)
    (hty : argsTypedD source exits regsS ptys D ann = true) (hty' : argsTypedD source' exits regsS' ptys D ann' = true)
    (hinv : liveInvD source regsS ptys (oldFields extra fields) ann = true)
    (hinv' : liveInvD source' regsS' ptys (oldFields extra' fields) ann' = true)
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
      ∀ ρ : BoundEnv (CVal α Φ) (regsβ (entryIns p P (regsS ++ extra))),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        StoreMatches (entryIns p P (regsS ++ extra)) ρ store →
        StoreMatches (entryIns p P (regsS ++ extra)) ρ store' →
        choiceObsLive pe ch source exits (liveNames fields) store (packedExitType (List.ofFn (liveD exits D fields))) =
          choiceObsLive pe ch source' exits (liveNames fields) store'
            (packedExitType (List.ofFn (liveD exits D fields))) := by
  rw [LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_ext_proof hvis fields S S' hp hp' hU hU' hfx hfx'
    hT hP hP' P he he' ann ann' hsuppS hsuppS' hty hty' hinv hinv' accepted accepted' hg hg']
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
