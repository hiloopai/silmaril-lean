module

public import Silmaril.SSA.Krishnaswami.Model.RAStep.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAStep.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace RA

section Local

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {B : Type u}
  [Nominal 𝔸 B]

theorem proof_relStep_ne_none {R : W → B → W → Prop} {w : W} :
    relStep (𝔸 := 𝔸) R w ≠ none ↔ ∃ b w', R w b w' := by
  constructor
  · intro h
    by_contra hn
    exact h (relStep_none hn)
  · intro h
    rw [relStep_some h]
    exact Option.some_ne_none _

theorem proof_relStep_mem {R : W → B → W → Prop} {w w' : W} {O : Set (Res 𝔸 (B × W))}
    {Bs : Finset 𝔸} {b : B} (h : relStep R w = some O) (hmem : Res.mk Bs (b, w') ∈ O)
    (hsub : Bs ⊆ supp (b, w')) : Bs = ∅ ∧ R w b w' := by
  have hex : ∃ b w', R w b w' := proof_relStep_ne_none.1 (by rw [h]; exact Option.some_ne_none _)
  rw [relStep_some hex] at h
  obtain rfl := Option.some.inj h
  obtain ⟨b₀, w₀, hR, e⟩ := hmem
  obtain ⟨e', rfl⟩ := res_eq_empty e hsub
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  exact ⟨rfl, hR⟩

theorem proof_relStep_ne_empty {R : W → B → W → Prop} {w : W} : relStep (𝔸 := 𝔸) R w ≠ some ∅ := by
  intro h
  have hex : ∃ b w', R w b w' := proof_relStep_ne_none.1 (by rw [h]; exact Option.some_ne_none _)
  rw [relStep_some hex] at h
  obtain ⟨b, w', hR⟩ := hex
  have hm : Res.mk (𝔸 := 𝔸) ∅ (b, w') ∈ ({o | ∃ b w', R w b w' ∧ o = Res.mk ∅ (b, w')} :
      Set (Res 𝔸 (B × W))) := ⟨b, w', hR, rfl⟩
  rw [Option.some.inj h] at hm
  exact hm

theorem proof_relStep_local {R : W → B → W → Prop} {sa : Finset 𝔸}
    (L1 : ∀ {h g w : W} {b : B} {h' : W}, R h b h' → Join h g w → ∃ w', Join h' g w' ∧ R w b w')
    (L2 : ∀ {h g w : W} {b : B} {w' : W} {b₀ : B} {h₀ : W}, R h b₀ h₀ → Join h g w → R w b w' →
      ∃ h', Join h' g w' ∧ R h b h') : LocalStep (𝔸 := 𝔸) (relStep R) sa where
  safe := fun {h g w} h0 hj => by
    obtain ⟨b, h', hR⟩ := proof_relStep_ne_none.1 h0
    obtain ⟨w', -, hR'⟩ := L1 hR hj
    exact proof_relStep_ne_none.2 ⟨b, w', hR'⟩
  frame := fun {h g w} O Bs b w' h0 hj hs hmem hsub _ _ => by
    obtain ⟨b₀, h₀, hR⟩ := proof_relStep_ne_none.1 h0
    obtain ⟨-, hRw⟩ := proof_relStep_mem hs hmem hsub
    obtain ⟨h', hj', -⟩ := L2 hR hj hRw
    exact ⟨h', hj'⟩
  move := fun {h g w} O Bs b w' h' g₂ w₂ h0 hj hs hmem hsub _ _ hj' hj₂ _ => by
    obtain ⟨b₀, h₀, hR⟩ := proof_relStep_ne_none.1 h0
    obtain ⟨rfl, hRw⟩ := proof_relStep_mem hs hmem hsub
    obtain ⟨h'', hj'', hRh⟩ := L2 hR hj hRw
    obtain rfl := join_cancel hj' hj''
    obtain ⟨w₂', hj₂', hR₂⟩ := L1 hRh hj₂
    exact ⟨w₂', _, hj₂', relStep_some ⟨b, w₂', hR₂⟩, b, w₂', hR₂, rfl⟩

theorem proof_relStep_smul {R R' : W → B → W → Prop} (π : FinPerm 𝔸)
    (h₁ : ∀ w b w', R w b w' → R' (π • w) (π • b) (π • w'))
    (h₂ : ∀ w b w', R' w b w' → R (π⁻¹ • w) (π⁻¹ • b) (π⁻¹ • w')) (w : W) :
    relStep (𝔸 := 𝔸) R' (π • w) = (relStep (𝔸 := 𝔸) R w).map fun O => (fun x => π • x) '' O := by
  by_cases hex : ∃ b w', R w b w'
  · have hex' : ∃ b w', R' (π • w) b w' := by
      obtain ⟨b, w', h⟩ := hex
      exact ⟨_, _, h₁ _ _ _ h⟩
    rw [relStep_some hex, relStep_some hex']
    show some _ = some _
    congr 1
    ext o
    constructor
    · rintro ⟨b, w', hR, rfl⟩
      have h := h₂ _ _ _ hR
      rw [inv_smul_smul] at h
      refine ⟨Res.mk ∅ (π⁻¹ • b, π⁻¹ • w'), ⟨_, _, h, rfl⟩, ?_⟩
      show Res.mk ((∅ : Finset 𝔸).map π.toEmbedding) (π • π⁻¹ • b, π • π⁻¹ • w') = _
      rw [Finset.map_empty, smul_inv_smul, smul_inv_smul]
    · rintro ⟨_, ⟨b, w', hR, rfl⟩, rfl⟩
      refine ⟨π • b, π • w', h₁ _ _ _ hR, ?_⟩
      show Res.mk ((∅ : Finset 𝔸).map π.toEmbedding) (π • b, π • w') = _
      rw [Finset.map_empty]
  · have hex' : ¬ ∃ b w', R' (π • w) b w' := by
      rintro ⟨b, w', h⟩
      have h' := h₂ _ _ _ h
      rw [inv_smul_smul] at h'
      exact hex ⟨_, _, h'⟩
    rw [relStep_none hex, relStep_none hex']
    rfl

theorem proof_relStep_supp {R : W → B → W → Prop} {s : Finset 𝔸} {w : W}
    (hR : ∀ b w', R w b w' → Supports (↑s : Set 𝔸) (b, w')) {O : Set (Res 𝔸 (B × W))}
    (h : relStep R w = some O) {o : Res 𝔸 (B × W)} (ho : o ∈ O) : supp o ⊆ s := by
  have hex : ∃ b w', R w b w' := proof_relStep_ne_none.1 (by rw [h]; exact Option.some_ne_none _)
  rw [relStep_some hex] at h
  obtain rfl := Option.some.inj h
  obtain ⟨b, w', hRw, rfl⟩ := ho
  rw [Res.supp_mk, Finset.sdiff_empty]
  exact supp_subset (hR b w' hRw)

end Local

section Store

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍] {B : Type} [Nominal 𝔸 B]

omit [Nominal 𝔸 B] in
theorem Out.proof_up {k₁ k₂ : 𝔸} {F : Upd 𝔸 𝕍 B} {h g w h' : Store 𝔸 𝕍} {b : B}
    (hR : Out k₁ k₂ F h b h') (hj : Join h g w) : ∃ w', Join h' g w' ∧ Out k₁ k₂ F w b w' := by
  obtain ⟨hne, c₁, c₂, c₁', o₂, e₁, e₂, hF, rfl⟩ := hR
  have hg₁ : g.val k₁ = none := Store.join_none hj (by rw [e₁]; exact Option.some_ne_none _)
  have hg₂ : g.val k₂ = none := Store.join_none hj (by rw [e₂]; exact Option.some_ne_none _)
  exact ⟨_, Store.join_put (Store.join_put hj hg₂ _) hg₁ _, hne, c₁, c₂, c₁', o₂,
    Store.join_val hj e₁, Store.join_val hj e₂, hF, rfl⟩

omit [Nominal 𝔸 B] in
theorem Out.proof_down {k₁ k₂ : 𝔸} {F : Upd 𝔸 𝕍 B} {h g w w' h₀ : Store 𝔸 𝕍} {b b₀ : B}
    (hR : Out k₁ k₂ F h b₀ h₀) (hj : Join h g w) (hw : Out k₁ k₂ F w b w') :
    ∃ h', Join h' g w' ∧ Out k₁ k₂ F h b h' := by
  obtain ⟨hne, d₁, d₂, -, -, e₁, e₂, -, -⟩ := hR
  obtain ⟨-, c₁, c₂, c₁', o₂, f₁, f₂, hF, rfl⟩ := hw
  obtain rfl : d₁ = c₁ := Option.some.inj ((Store.join_val hj e₁).symm.trans f₁)
  obtain rfl : d₂ = c₂ := Option.some.inj ((Store.join_val hj e₂).symm.trans f₂)
  have hg₁ : g.val k₁ = none := Store.join_none hj (by rw [e₁]; exact Option.some_ne_none _)
  have hg₂ : g.val k₂ = none := Store.join_none hj (by rw [e₂]; exact Option.some_ne_none _)
  exact ⟨_, Store.join_put (Store.join_put hj hg₂ _) hg₁ _, hne, d₁, d₂, c₁', o₂, e₁, e₂, hF,
    rfl⟩

theorem Out.proof_smul {k₁ k₂ : 𝔸} {F F' : Upd 𝔸 𝕍 B} {w w' : Store 𝔸 𝕍} {b : B} (π : FinPerm 𝔸)
    (hF : ∀ c₁ c₂ b c₁' o₂, F c₁ c₂ b c₁' o₂ → F' (π • c₁) (π • c₂) (π • b) (π • c₁') (π • o₂))
    (h : Out k₁ k₂ F w b w') : Out (π k₁) (π k₂) F' (π • w) (π • b) (π • w') := by
  obtain ⟨hne, c₁, c₂, c₁', o₂, e₁, e₂, h, rfl⟩ := h
  refine ⟨fun e => hne (π.injective e), π • c₁, π • c₂, π • c₁', π • o₂, ?_, ?_, hF _ _ _ _ _ h,
    ?_⟩
  · rw [Store.smul_val_apply, e₁]
    rfl
  · rw [Store.smul_val_apply, e₂]
    rfl
  · rw [Store.smul_put, Store.smul_put]
    rfl

variable [Infinite 𝔸]

theorem proof_out_supp {k₁ k₂ : 𝔸} {F : Upd 𝔸 𝕍 B} {sa : Finset 𝔸}
    (hF : ∀ π : FinPerm 𝔸, (∀ n ∈ sa, π n = n) → ∀ c₁ c₂ b c₁' o₂, F c₁ c₂ b c₁' o₂ →
      π • c₁ = c₁ → π • c₂ = c₂ → π • b = b ∧ π • c₁' = c₁' ∧ π • o₂ = o₂)
    {w : Store 𝔸 𝕍} {O : Set (Res 𝔸 (B × Store 𝔸 𝕍))} (h : relStep (Out k₁ k₂ F) w = some O)
    {o : Res 𝔸 (B × Store 𝔸 𝕍)} (ho : o ∈ O) : supp o ⊆ sa ∪ supp w := by
  refine proof_relStep_supp (fun b w' hR π hπ => ?_) h ho
  obtain ⟨-, c₁, c₂, c₁', o₂, e₁, e₂, hF', rfl⟩ := hR
  have hπw : ∀ n ∈ supp w, π n = n := fun n hn =>
    hπ n (Finset.mem_coe.2 (Finset.mem_union_right _ hn))
  have hw : π • w = w := smul_eq_of_fixes_supp hπw
  obtain ⟨hb, hc, ho₂⟩ := hF π (fun n hn => hπ n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
    _ _ _ _ _ hF' (Store.smul_val_fix hπw e₁) (Store.smul_val_fix hπw e₂)
  show (π • b, π • (w.put k₂ o₂).put k₁ (some c₁')) = _
  rw [Store.smul_put, Store.smul_put, hw, hb, ho₂, hπw k₁ (Store.mem_supp_of_val e₁),
    hπw k₂ (Store.mem_supp_of_val e₂), Option.smul_some, hc]

theorem proof_newStep_some {k : 𝔸} {s : Finset 𝔸} {f : Cell 𝔸 𝕍 → Option (Cell 𝔸 𝕍)}
    {w : Store 𝔸 𝕍} {c c' : Cell 𝔸 𝕍} (e : w.val k = some c) (e' : f c = some c') :
    newStep k s f w =
      some {o | ∃ l, l ∉ supp (𝔸 := 𝔸) w ∧ l ∉ s ∧ o = Res.mk {l} (l, w.put l (some c'))} := by
  unfold newStep
  rw [e, Option.bind_some, e']
  rfl

theorem proof_newStep_ne_none {k : 𝔸} {s : Finset 𝔸} {f : Cell 𝔸 𝕍 → Option (Cell 𝔸 𝕍)}
    {w : Store 𝔸 𝕍} : newStep k s f w ≠ none ↔ ∃ c c', w.val k = some c ∧ f c = some c' := by
  constructor
  · intro h
    cases e : w.val k with
    | none =>
      refine (h ?_).elim
      unfold newStep
      rw [e]
      rfl
    | some c =>
      cases e' : f c with
      | none =>
        refine (h ?_).elim
        unfold newStep
        rw [e, Option.bind_some, e']
        rfl
      | some c' => exact ⟨c, c', rfl, e'⟩
  · rintro ⟨c, c', e, e'⟩
    rw [proof_newStep_some e e']
    exact Option.some_ne_none _

theorem proof_newStep_mem {k : 𝔸} {s : Finset 𝔸} {f : Cell 𝔸 𝕍 → Option (Cell 𝔸 𝕍)}
    (hf : ∀ c c' (π : FinPerm 𝔸), f c = some c' → π • c = c → (∀ n ∈ s, π n = n) → π • c' = c')
    {w w' : Store 𝔸 𝕍} {O : Set (Res 𝔸 (𝔸 × Store 𝔸 𝕍))} {Bs : Finset 𝔸} {b : 𝔸}
    (hstep : newStep k s f w = some O) (hmem : Res.mk Bs (b, w') ∈ O)
    (hsub : Bs ⊆ supp (b, w')) (hdw : Disjoint Bs (supp w)) (hds : Disjoint Bs s) :
    ∃ c c', w.val k = some c ∧ f c = some c' ∧ Bs = {b} ∧ b ∉ supp (𝔸 := 𝔸) w ∧ b ∉ s ∧
      w' = w.put b (some c') := by
  obtain ⟨c, c', e, e'⟩ := proof_newStep_ne_none.1 (by rw [hstep]; exact Option.some_ne_none _)
  rw [proof_newStep_some e e'] at hstep
  obtain rfl := Option.some.inj hstep
  obtain ⟨l, hl, hls, heq⟩ := hmem
  obtain ⟨π, hπ, hfix, -, hB⟩ := Res.exists_perm_of_mk_eq heq.symm (supp w ∪ s)
    (Finset.disjoint_singleton_left.2 (by rw [Finset.mem_union, not_or]; exact ⟨hl, hls⟩))
    (Finset.disjoint_union_right.2 ⟨hdw, hds⟩)
  obtain ⟨hπl, hπw⟩ : π l = b ∧ π • w.put l (some c') = w' := Prod.mk.inj hπ
  have hlin : l ∈ supp (𝔸 := 𝔸) (l, w.put l (some c')) := by
    rw [supp_prod, supp_name]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self l)
  have hb : b ∈ Bs := hπl ▸ (hB l hlin).1 (Finset.mem_singleton_self l)
  have hfw : ∀ n ∈ supp w, π n = n := fun n hn => hfix n (Finset.mem_union_left _ hn)
  have hw : π • w = w := smul_eq_of_fixes_supp hfw
  have hc' : π • c' = c' := hf c c' π e' (Store.smul_val_fix hfw e)
    fun n hn => hfix n (Finset.mem_union_right _ hn)
  refine ⟨c, c', e, e', ?_, Finset.disjoint_left.1 hdw hb, Finset.disjoint_left.1 hds hb, ?_⟩
  · refine Finset.Subset.antisymm (fun n hn => ?_) (Finset.singleton_subset_iff.2 hb)
    have h1 : n ∈ supp (𝔸 := 𝔸) (π • ((l, w.put l (some c')) : 𝔸 × Store 𝔸 𝕍)) := by
      rw [hπ]
      exact hsub hn
    have h2 := (hB _ (supp_smul_subset h1)).2 (by rw [FinPerm.apply_inv_self]; exact hn)
    rw [Finset.mem_singleton] at h2 ⊢
    rw [← hπl, ← h2, FinPerm.apply_inv_self]
  · rw [← hπw, Store.smul_put, hw, hπl, Option.smul_some, hc']

theorem proof_newStep_local {k : 𝔸} {s : Finset 𝔸} {f : Cell 𝔸 𝕍 → Option (Cell 𝔸 𝕍)}
    (hf : ∀ c c' (π : FinPerm 𝔸), f c = some c' → π • c = c → (∀ n ∈ s, π n = n) → π • c' = c')
    {sa : Finset 𝔸} (hs : s ⊆ sa) : LocalStep (𝔸 := 𝔸) (newStep k s f) sa where
  safe := fun {h g w} h0 hj => by
    obtain ⟨c, c', e, e'⟩ := proof_newStep_ne_none.1 h0
    exact proof_newStep_ne_none.2 ⟨c, c', Store.join_val hj e, e'⟩
  frame := fun {h g w} O Bs b w' _ hj hst hmem hsub hda hdw => by
    obtain ⟨c, c', -, -, -, hb, -, rfl⟩ := proof_newStep_mem hf hst hmem hsub hdw (hda.mono_right hs)
    exact ⟨h.put b (some c'), Store.join_put hj (Store.frame_none hj hb) _⟩
  move := fun {h g w} O Bs b w' h' g₂ w₂ h0 hj hst hmem hsub hda hdw hj' hj₂ hd => by
    obtain ⟨c₀, c₀', e₀, e₀'⟩ := proof_newStep_ne_none.1 h0
    obtain ⟨c, c', e, e', rfl, hb, hbs, rfl⟩ :=
      proof_newStep_mem hf hst hmem hsub hdw (hda.mono_right hs)
    obtain rfl : c₀ = c := Option.some.inj ((Store.join_val hj e₀).symm.trans e)
    obtain rfl : c₀' = c' := Option.some.inj (e₀'.symm.trans e')
    obtain rfl := join_cancel hj' (Store.join_put hj (Store.frame_none hj hb) (some c₀'))
    have hbg : b ∉ supp (𝔸 := 𝔸) g₂ := Finset.disjoint_singleton_left.1 hd
    have hb₂ : b ∉ supp (𝔸 := 𝔸) w₂ := by
      rw [Store.w1 _ _ _ hj₂, Finset.mem_union, not_or]
      exact ⟨fun hin => hb (Store.supp_le_left hj hin), hbg⟩
    exact ⟨w₂.put b (some c₀'), _, Store.join_put hj₂ (Store.val_eq_none hbg) _,
      proof_newStep_some (Store.join_val hj₂ e₀) e₀', b, hb₂, hbs, rfl⟩

theorem proof_newStep_smul (π : FinPerm 𝔸) {f f' : Cell 𝔸 𝕍 → Option (Cell 𝔸 𝕍)}
    (hf : ∀ c, f' (π • c) = π • f c) (k : 𝔸) (s : Finset 𝔸) (w : Store 𝔸 𝕍) :
    newStep (π k) (s.map π.toEmbedding) f' (π • w) =
      (newStep k s f w).map fun O => (fun x => π • x) '' O := by
  cases e : w.val k with
  | none =>
    have e₁ : (π • w).val (π k) = none := by
      rw [Store.smul_val_apply, e]
      rfl
    unfold newStep
    rw [e, e₁]
    rfl
  | some c =>
    have e₁ : (π • w).val (π k) = some (π • c) := by
      rw [Store.smul_val_apply, e]
      rfl
    cases e' : f c with
    | none =>
      have e₁' : f' (π • c) = none := by
        rw [hf, e']
        rfl
      unfold newStep
      rw [e, e₁, Option.bind_some, Option.bind_some, e', e₁']
      rfl
    | some c' =>
      have e₁' : f' (π • c) = some (π • c') := by
        rw [hf, e']
        rfl
      rw [proof_newStep_some e e', proof_newStep_some e₁ e₁']
      show some _ = some _
      congr 1
      ext o
      constructor
      · rintro ⟨l, hl, hls, rfl⟩
        refine ⟨Res.mk {π⁻¹ l} (π⁻¹ l, w.put (π⁻¹ l) (some c')),
          ⟨π⁻¹ l, fun hin => hl (mem_supp_smul.2 hin), fun hin => hls (FinPerm.mem_map.2 hin),
            rfl⟩, ?_⟩
        show Res.mk (({π⁻¹ l} : Finset 𝔸).map π.toEmbedding)
          (π (π⁻¹ l), π • w.put (π⁻¹ l) (some c')) = _
        rw [Finset.map_singleton, Store.smul_put, FinPerm.toEmbedding_apply,
          FinPerm.apply_inv_self]
        rfl
      · rintro ⟨_, ⟨l, hl, hls, rfl⟩, rfl⟩
        refine ⟨π l, fun hin => hl ?_, fun hin => hls ?_, ?_⟩
        · have := mem_supp_smul.1 hin
          rwa [FinPerm.inv_apply_self] at this
        · have := FinPerm.mem_map.1 hin
          rwa [FinPerm.inv_apply_self] at this
        · show Res.mk (({l} : Finset 𝔸).map π.toEmbedding) (π l, π • w.put l (some c')) = _
          rw [Finset.map_singleton, Store.smul_put, FinPerm.toEmbedding_apply]
          rfl

theorem proof_newStep_supp {k : 𝔸} {s : Finset 𝔸} {f : Cell 𝔸 𝕍 → Option (Cell 𝔸 𝕍)}
    (hf : ∀ c c' (π : FinPerm 𝔸), f c = some c' → π • c = c → (∀ n ∈ s, π n = n) → π • c' = c')
    {sa : Finset 𝔸} (hs : s ⊆ sa) {w : Store 𝔸 𝕍} {O : Set (Res 𝔸 (𝔸 × Store 𝔸 𝕍))}
    (hstep : newStep k s f w = some O) {o : Res 𝔸 (𝔸 × Store 𝔸 𝕍)} (ho : o ∈ O) :
    supp o ⊆ sa ∪ supp w := by
  obtain ⟨c, c', e, e'⟩ := proof_newStep_ne_none.1 (by rw [hstep]; exact Option.some_ne_none _)
  rw [proof_newStep_some e e'] at hstep
  obtain rfl := Option.some.inj hstep
  obtain ⟨l, -, -, rfl⟩ := ho
  have hsup : supp (𝔸 := 𝔸) ((l, w.put l (some c')) : 𝔸 × Store 𝔸 𝕍) ⊆
      insert l (sa ∪ supp w) := by
    refine supp_subset fun π hπ => ?_
    have hπl : π l = l := hπ l (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
    have hπw : ∀ n ∈ supp w, π n = n := fun n hn =>
      hπ n (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ hn)))
    have hc' : π • c' = c' := hf c c' π e' (Store.smul_val_fix hπw e) fun n hn =>
      hπ n (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hs hn))))
    show (π l, π • w.put l (some c')) = _
    rw [Store.smul_put, smul_eq_of_fixes_supp hπw, hπl, Option.smul_some, hc']
  intro n hn
  rw [Res.supp_mk, Finset.mem_sdiff] at hn
  rcases Finset.mem_insert.1 (hsup hn.1) with h | h
  · exact (hn.2 (Finset.mem_singleton.2 h)).elim
  · exact h

theorem proof_newStep_ne_empty {k : 𝔸} {s : Finset 𝔸} {f : Cell 𝔸 𝕍 → Option (Cell 𝔸 𝕍)}
    {w : Store 𝔸 𝕍} : newStep k s f w ≠ some ∅ := by
  intro h
  obtain ⟨c, c', e, e'⟩ := proof_newStep_ne_none.1 (by rw [h]; exact Option.some_ne_none _)
  rw [proof_newStep_some e e'] at h
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) w ∪ s)
  rw [Finset.mem_union, not_or] at hl
  have hm : Res.mk {l} (l, w.put l (some c')) ∈
      ({o | ∃ l, l ∉ supp (𝔸 := 𝔸) w ∧ l ∉ s ∧ o = Res.mk {l} (l, w.put l (some c'))} :
        Set (Res 𝔸 (𝔸 × Store 𝔸 𝕍))) := ⟨l, hl.1, hl.2, rfl⟩
  rw [Option.some.inj h] at hm
  exact hm

end Store

end RA

end SSA
