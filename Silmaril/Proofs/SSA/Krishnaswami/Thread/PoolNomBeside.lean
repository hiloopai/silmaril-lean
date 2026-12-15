module

public import Silmaril.SSA.Krishnaswami.Thread.PoolNomBeside.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolNomBeside.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Mix.proof_smul {β : Type*} [MulAction (FinPerm 𝔸) β] (π : FinPerm 𝔸) {m m₁ m₂ : FMap 𝔸 β}
    (h : Mix m m₁ m₂) : Mix (π • m) (π • m₁) (π • m₂) := fun a => by
  rw [FMap.smul_val, FMap.smul_val, FMap.smul_val]
  rcases h (π⁻¹ a) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1], by rw [h2]; rfl⟩
  · exact Or.inr ⟨by rw [h1], by rw [h2]; rfl⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

omit [DecidableEq 𝔸] [Infinite 𝔸] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem Tbl.proof_smul_nil (π : FinPerm 𝔸) : π • (Tbl.nil : Tbl 𝔸 W Fml) = Tbl.nil := by
  show (⟨π • FMap.empty, π • FMap.empty⟩ : Tbl 𝔸 W Fml) = ⟨FMap.empty, FMap.empty⟩
  rw [FMap.smul_empty, FMap.smul_empty]

theorem Split.proof_smul (π : FinPerm 𝔸) {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} (h : Split σ σ₁ σ₂) :
    Split (π • σ) (π • σ₁) (π • σ₂) where
  tbl := by rw [Cfg.smul_toTbl, Cfg.smul_toTbl, h.tbl]
  nil := by
    rw [Cfg.smul_toTbl, h.nil, Tbl.proof_smul_nil]
  pool := h.pool.proof_smul π
  out := h.out.proof_smul π
  rest := NomSepAlg.join_smul π h.rest
  tok := h.tok.proof_smul π
  tokL := fun s hs => by
    rw [← FinPerm.apply_inv_self π s] at hs ⊢
    exact FMap.smul_val_of_none π (h.tokL _ (Finset.mem_union.2
      ((Finset.mem_union.1 hs).imp FMap.mem_smul_dom.1 FMap.mem_smul_dom.1)))
  tokR := fun s hs => by
    rw [← FinPerm.apply_inv_self π s] at hs ⊢
    exact FMap.smul_val_of_none π (h.tokR _ (Finset.mem_union.2
      ((Finset.mem_union.1 hs).imp FMap.mem_smul_dom.1 FMap.mem_smul_dom.1)))

theorem Cfg.proof_supports_prod {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {s : Set 𝔸}
    (hσ : Supports s σ) (hg : Supports s g) (h : BigJoin (σ.part g) σ.slots z) : Supports s z :=
  fun π hπ => by
    have h1 := Cfg.prod_smul π h
    rw [← Cfg.slots_smul, hσ π hπ, hg π hπ] at h1
    exact h1.func h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem NodeOf.proof_cast {c₀ c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {l : Lbl 𝔸 W Fml}
    {B N B' N' : Finset 𝔸} (h : NodeOf c l B N c') (hc₀ : c = c₀) (hB : B = B') (hN : N = N')
    (hc : c' = c'') : NodeOf c₀ l B' N' c'' := by
  subst hc₀ hB hN hc
  exact h

theorem NodeOf.proof_smul (π : FinPerm 𝔸) {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : Lbl 𝔸 W Fml}
    {B N : Finset 𝔸} (h : NodeOf c l B N c') :
    NodeOf (π • c) (π • l) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • c') := by
  cases h with
  | @join a κ pq =>
    exact (NodeOf.join (a := π a) (κ := fun r => π • κ (π⁻¹ • r)) (pq := π • pq)).proof_cast
      (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .join) a κ).symm rfl
      (map_supp π pq).symm rfl
  | @detach a κ =>
    exact (NodeOf.detach (a := π a) (κ := fun r => π • κ (π⁻¹ • r))).proof_cast
      (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .detach) a κ).symm rfl rfl rfl
  | @newlock R κ ℓ r =>
    exact (NodeOf.newlock (R := π • R) (κ := fun r => π • κ (π⁻¹ • r)) (ℓ := π ℓ)
      (r := π • r)).proof_cast (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .newlock) R κ).symm
      (Finset.map_singleton π.toEmbedding ℓ).symm (Finset.map_singleton π.toEmbedding ℓ).symm
      (congrArg (fun x => π • κ x) (FinPerm.inv_apply_self π ℓ))
  | @acquire ℓ κ r =>
    exact (NodeOf.acquire (ℓ := π ℓ) (κ := fun r => π • κ (π⁻¹ • r)) (r := π • r)).proof_cast
      (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .acquire) ℓ κ).symm rfl
      (map_supp π r).symm rfl
  | @release ℓ κ r =>
    exact (NodeOf.release (ℓ := π ℓ) (κ := fun r => π • κ (π⁻¹ • r)) (r := π • r)).proof_cast
      (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .release) ℓ κ).symm rfl rfl rfl
  | @destroy ℓ κ r =>
    exact (NodeOf.destroy (ℓ := π ℓ) (κ := fun r => π • κ (π⁻¹ • r)) (r := π • r)).proof_cast
      (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .destroy) ℓ κ).symm rfl
      (map_supp π r).symm rfl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem NodeOf.proof_made_subset {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : Lbl 𝔸 W Fml}
    {B N : Finset 𝔸} (h : NodeOf c l B N c') : B ⊆ N := by
  cases h <;> first | exact Finset.Subset.refl _ | exact Finset.empty_subset _

variable {M : Machine 𝔸 S W}

omit [Nominal 𝔸 X] in
theorem BStep.proof_cast {σ₂ σ₂' σ₂'' : Cfg 𝔸 S W Fml X} {s : 𝔸} {B N B' N' : Finset 𝔸}
    {l l' : MvLbl 𝔸 W Fml X} (h : BStep M sem σ₂ s B N l σ₂') (hB : B = B') (hN : N = N')
    (hl : l = l') (hσ : σ₂' = σ₂'') : BStep M sem σ₂ s B' N' l' σ₂'' := by
  subst hB hN hl hσ
  exact h

theorem BStep.proof_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {s : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ₂ s B N l σ₂') :
    BStep M sem (π • σ₂) (π s) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) (π • σ₂') := by
  cases h with
  | @base k v κ p g₀ w B N b w' h' hs₂ hnf hjw hact hjw' hdv hN =>
    have hnf' : M.step ⟨k, π • v⟩ (π • p).1 ≠ none := by
      have h1 : M.step ⟨k, π • v⟩ (π • p.1) = (M.step ⟨k, v⟩ p.1).map fun O => (π • ·) '' O :=
        hE π ⟨k, v⟩ p.1
      intro h2
      rw [show (π • p).1 = π • p.1 from rfl, h1, Option.map_eq_none_iff] at h2
      exact hnf h2
    refine (BStep.base (v := π • v) (κ := fun r => π • κ (π⁻¹ • r)) (g₀ := π • g₀) (w := π • w)
      (b := π • b) (w' := π • w') (h' := π • h') (N := N.map π.toEmbedding)
      (Cfg.pool_smul_node π hs₂) hnf' (NomSepAlg.join_smul π hjw) (hact.smul hE π)
      (NomSepAlg.join_smul π hjw') ?_ ?_).proof_cast rfl rfl rfl ?_
    · rw [← map_supp]
      exact (Finset.disjoint_map _).2 hdv
    · rw [← map_supp, ← map_supp, ← Finset.map_union]
      exact Finset.map_subset_map.2 hN
    · rw [Cfg.smul_setThr]
      exact congrArg (fun r => (π • σ₂).setThr (π s) (π • κ r) (π • h', (π • p).2))
        (inv_smul_smul π b)
  | @fork P Q κ p pc pp pp' a T₀ T₀' hs₂ hP hpc hsplit hap hao hact =>
    refine (BStep.fork (P := π • P) (Q := π • Q) (κ := fun r => π • κ (π⁻¹ • r)) (a := π a)
      (Cfg.pool_smul_node π hs₂) (hP.smul hsem π) (hsem π _ _ hpc) (NomSepAlg.join_smul π hsplit)
      (fun h => hap (FMap.mem_smul_dom.1 h)) (fun h => hao (FMap.mem_smul_dom.1 h))
      (hact.smul hsem π)).proof_cast (Finset.map_singleton π.toEmbedding a).symm
      (Finset.map_singleton π.toEmbedding a).symm rfl ?_
    have e : π⁻¹ • (Sum.inl (π a) : 𝔸 ⊕ PUnit) = Sum.inl a :=
      congrArg Sum.inl (FinPerm.inv_apply_self π a)
    rw [Cfg.smul_setTok, Cfg.smul_setThr, Cfg.smul_setThr]
    exact congrArg (fun r => (((π • σ₂).setThr (π a) (π • κ (Sum.inr PUnit.unit)) (π • pc)).setThr
      (π s) (π • κ r) (π • pp')).setTok (π a) (π • Q)) e
  | @stop κ p Q hs₂ htok hpQ =>
    exact (BStep.stop (κ := fun r => π • κ (π⁻¹ • r)) (Cfg.pool_smul_node π hs₂)
      (FMap.smul_val_of_some π htok) (hsem π _ _ hpQ)).proof_cast rfl rfl
      rfl (by rw [Cfg.smul_dropTok, Cfg.smul_dropThr])
  | @stopRest κ p r' Q hs₂ htok hpQ hj =>
    exact (BStep.stopRest (κ := fun r => π • κ (π⁻¹ • r)) (Cfg.pool_smul_node π hs₂)
      (FMap.smul_val_of_some π htok) (hsem π _ _ hpQ) (NomSepAlg.join_smul π hj)).proof_cast rfl rfl rfl
      (by rw [Cfg.smul_dropTok, Cfg.smul_setRest, Cfg.smul_dropThr])
  | @ret x p hs₂ =>
    have ht' : (π • σ₂).pool.val (π s) = some (Tree.ret (π • x), π • p) :=
      (FMap.smul_val_of_some π hs₂).trans (congrArg (fun c => some (c, π • p)) (Tree.smul_ret π x))
    exact (BStep.ret ht').proof_cast rfl rfl rfl (by rw [Cfg.smul_putOut, Cfg.smul_dropThr])
  | @node c c' p p' l B N T₀ T₀' hs₂ hn hact =>
    exact (BStep.node (c := π • c) (p := π • p) (FMap.smul_val_of_some π hs₂) (hn.proof_smul π) (hact.smul hsem π)).proof_cast rfl rfl
      rfl (by rw [Cfg.smul_setThr])

omit [Nominal 𝔸 X] in
theorem BStep.proof_made_subset (hW : NomSepAlg.W1 𝔸 W) {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {s : 𝔸}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} (h : BStep M sem σ₂ s B N l σ₂') : B ⊆ N := by
  cases h with
  | @base k v κ p g₀ w B N b w' h' hs₂ hnf hjw hact hjw' hdv hN =>
    obtain ⟨O, -, -, hB, hBw⟩ := hact
    intro a ha
    have h1 := hB ha
    have h2 : a ∉ supp w := Finset.disjoint_left.1 hBw ha
    rw [supp_prod, hW _ _ _ hjw'] at h1
    rw [hW _ _ _ hjw] at h2
    refine hN ?_
    simp only [Finset.mem_union] at h1 h2 ⊢
    tauto
  | fork _ _ _ _ _ _ _ => exact Finset.Subset.refl _
  | stop _ _ _ => exact Finset.empty_subset _
  | stopRest _ _ _ _ => exact Finset.empty_subset _
  | ret _ => exact Finset.empty_subset _
  | node _ hn _ => exact hn.proof_made_subset

omit [Nominal 𝔸 X] in
theorem BStep.proof_fresh {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {s : 𝔸}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} (h : BStep M sem σ₂ s B N l σ₂') : l.made ⊆ B := by
  cases h with
  | base _ _ _ _ _ _ _ => exact Finset.empty_subset _
  | fork _ _ _ _ _ _ _ => exact Finset.Subset.refl _
  | stop _ _ _ => exact Finset.empty_subset _
  | stopRest _ _ _ _ => exact Finset.empty_subset _
  | ret _ => exact Finset.empty_subset _
  | node _ hn _ =>
    cases hn with
    | newlock => exact Finset.Subset.refl _
    | _ => exact Finset.empty_subset _

theorem BStep.proof_supports (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N s : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ₂ t B N l σ₂') (hσ : Supports (↑s : Set 𝔸) σ₂) :
    Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) σ₂' ∧ Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) l := by
  have hW' := part_W1 (Fml := Fml) hW
  have hss : s ⊆ s ∪ B ∪ l.given := Finset.subset_union_left.trans Finset.subset_union_left
  have hσ' := hσ.mono (Finset.coe_subset.2 hss)
  have hunit : ∀ s' : Finset 𝔸, Supports (↑s' : Set 𝔸) PUnit.unit.{u + 1} := fun _ _ _ => rfl
  cases h with
  | @base k v κ p g₀ w B N b w' h' hs₂ hnf hjw hact hjw' hdv hN =>
    obtain ⟨hts, hc, hp⟩ := Cfg.supports_thr hσ hs₂
    have hv' : Supports (↑s : Set 𝔸) (v : S.Arg k) :=
      Tree.supports_node_arg (S := thrSigF 𝔸 Fml S) (k := Sum.inl k) hc
    have hv : supp v ⊆ s := supp_subset hv'
    obtain ⟨O, hO, hmem, hBsub, hBw⟩ := hact
    obtain ⟨O₂, hO₂, hmem₂⟩ := (hM ⟨k, v⟩).move hnf hjw hO hmem hBsub
      (by rw [ActSig.supp_act]; exact hdv) hBw hjw' (join_emp p.1) (join_emp h')
      (by rw [supp_emp]; exact Finset.disjoint_empty_right _)
    have h1 := hI _ _ O₂ hO₂ _ hmem₂
    rw [Res.supp_mk, ActSig.supp_act] at h1
    have hp1 : supp p.1 ⊆ s := fun x hx => hp (by
      have e : supp (𝔸 := 𝔸) p = supp p.1 ∪ supp p.2 := supp_prod p.1 p.2
      exact e ▸ Finset.mem_union_left _ hx)
    have hp2 : supp p.2 ⊆ s := fun x hx => hp (by
      have e : supp (𝔸 := 𝔸) p = supp p.1 ∪ supp p.2 := supp_prod p.1 p.2
      exact e ▸ Finset.mem_union_right _ hx)
    have hbh : supp (b, h') ⊆ s ∪ B ∪ ∅ := by
      intro x hx
      by_cases hxB : x ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxB)
      · have h2 := h1 (Finset.mem_sdiff.2 ⟨hx, hxB⟩)
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        rcases Finset.mem_union.1 h2 with h2 | h2
        · exact hv h2
        · exact hp1 h2
    rw [supp_prod] at hbh
    have hb : Supports (↑(s ∪ B ∪ ∅) : Set 𝔸) b :=
      (supp_supports b).mono (Finset.coe_subset.2 (Finset.subset_union_left.trans hbh))
    refine ⟨Cfg.supports_setThr hσ' (Finset.mem_coe.2 (hss hts))
      (Tree.supports_sub_of_supports hc hss hb) (supports_iff_supp.2 ?_),
      MvLbl.supports_iff.2 (Finset.empty_subset _)⟩
    intro x hx
    rw [supp_prod] at hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hbh (Finset.mem_union_right _ hx)
    · exact hss (hp2 hx)
  | @fork P Q κ p pc pp pp' a T₀ T₀' hs₂ hP hpc hsplit hap hao hact =>
    obtain ⟨hts, hc, hp⟩ := Cfg.supports_thr hσ hs₂
    have hPQ : Supports (↑s : Set 𝔸) ((P, Q) : Fml × Fml) := Tree.supports_node_arg hc
    have hQ : supp Q ⊆ s := supp_subset fun π hπ => congrArg Prod.snd (hPQ π hπ)
    have ha : a ∈ s ∪ {a} ∪ ∅ :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self a))
    have hl : (Lbl.fork a Q : Lbl 𝔸 W Fml).names ⊆ s ∪ {a} ∪ ∅ :=
      Finset.union_subset (Finset.singleton_subset_iff.2 ha) (hQ.trans hss)
    have e := hW' _ _ _ hsplit
    have hpc' : supp pc ⊆ s ∪ {a} ∪ ∅ := fun x hx =>
      hss (hp (e ▸ Finset.mem_union_left _ hx))
    have hpp : supp pp ⊆ s ∪ {a} ∪ ∅ := fun x hx =>
      hss (hp (e ▸ Finset.mem_union_right _ hx))
    have hinl : Supports (↑(s ∪ {a} ∪ ∅) : Set 𝔸) (Sum.inl a : 𝔸 ⊕ PUnit.{u + 1}) := fun π hπ =>
      congrArg Sum.inl (hπ a (Finset.mem_coe.2 ha))
    have hinr : Supports (↑(s ∪ {a} ∪ ∅) : Set 𝔸) (Sum.inr PUnit.unit : 𝔸 ⊕ PUnit.{u + 1}) :=
      fun _ _ => rfl
    exact ⟨Cfg.supports_setTok (Cfg.supports_setThr
      (Cfg.supports_setThr hσ' (Finset.mem_coe.2 ha)
        (Tree.supports_sub_of_supports hc hss hinr) (supports_iff_supp.2 hpc'))
      (Finset.mem_coe.2 (hss hts)) (Tree.supports_sub_of_supports hc hss hinl)
      (supports_iff_supp.2 ((hact.supp_part hW).trans (Finset.union_subset hpp hl))))
      (Finset.mem_coe.2 ha) (supports_iff_supp.2 (hQ.trans hss)),
      MvLbl.supports_iff.2 hl⟩
  | @stop κ p Q hs₂ htok hpQ =>
    obtain ⟨hts, hc, hp⟩ := Cfg.supports_thr hσ hs₂
    have hts' := Finset.mem_coe.2 (hss hts)
    exact ⟨Cfg.supports_dropTok (Cfg.supports_dropThr hσ' hts') hts',
      MvLbl.supports_iff.2 ((Finset.union_subset (Finset.singleton_subset_iff.2 hts) hp).trans hss)⟩
  | @stopRest κ p r' Q hs₂ htok hpQ hj =>
    obtain ⟨hts, hc, hp⟩ := Cfg.supports_thr hσ hs₂
    have hts' := Finset.mem_coe.2 (hss hts)
    refine ⟨Cfg.supports_dropTok (Cfg.supports_setRest (Cfg.supports_dropThr hσ' hts')
      (supports_iff_supp.2 ?_)) hts',
      MvLbl.supports_iff.2 ((Finset.union_subset (Finset.singleton_subset_iff.2 hts) hp).trans hss)⟩
    rw [hW' _ _ _ hj]
    exact (Finset.union_subset hp (Cfg.supp_rest hσ)).trans hss
  | @ret x p hs₂ =>
    obtain ⟨hts, hc, hp⟩ := Cfg.supports_thr hσ hs₂
    have hts' := Finset.mem_coe.2 (hss hts)
    exact ⟨Cfg.supports_putOut (Cfg.supports_dropThr hσ' hts') hts'
      ((Tree.supports_of_ret hc).mono (Finset.coe_subset.2 hss))
      (supports_iff_supp.2 (hp.trans hss)), MvLbl.supports_iff.2 (Finset.empty_subset _)⟩
  | @node c c' p p' l B N T₀ T₀' hs₂ hn hact =>
    obtain ⟨hts, hc, hp⟩ := Cfg.supports_thr hσ hs₂
    have hg : l.given ⊆ s ∪ B ∪ (MvLbl.node l : MvLbl 𝔸 W Fml X).given :=
      Finset.subset_union_right
    have key : l.head ⊆ s ∪ B ∪ (MvLbl.node l : MvLbl 𝔸 W Fml X).given ∧
        Supports (↑(s ∪ B ∪ (MvLbl.node l : MvLbl 𝔸 W Fml X).given) : Set 𝔸) c' := by
      cases hn with
      | @join a κ pq =>
        have ha : a ∈ s := mem_of_supports_name (Tree.supports_node_arg hc)
        exact ⟨(Finset.singleton_subset_iff.2 ha).trans hss,
          Tree.supports_sub_of_supports hc hss (hunit _)⟩
      | @detach a κ =>
        have ha : a ∈ s := mem_of_supports_name (Tree.supports_node_arg hc)
        exact ⟨(Finset.singleton_subset_iff.2 ha).trans hss,
          Tree.supports_sub_of_supports hc hss (hunit _)⟩
      | @newlock R κ ℓ r =>
        have hR : supp R ⊆ s := supp_subset (Tree.supports_node_arg hc)
        have hℓ : ℓ ∈ s ∪ {ℓ} ∪ (MvLbl.node (Lbl.newlock ℓ R r) : MvLbl 𝔸 W Fml X).given :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self ℓ))
        exact ⟨Finset.union_subset (Finset.singleton_subset_iff.2 hℓ) (hR.trans hss),
          Tree.supports_sub_of_supports hc hss (fun π hπ => hπ ℓ (Finset.mem_coe.2 hℓ))⟩
      | @acquire ℓ κ r =>
        have hℓ : ℓ ∈ s := mem_of_supports_name (Tree.supports_node_arg hc)
        exact ⟨(Finset.singleton_subset_iff.2 hℓ).trans hss,
          Tree.supports_sub_of_supports hc hss (hunit _)⟩
      | @release ℓ κ r =>
        have hℓ : ℓ ∈ s := mem_of_supports_name (Tree.supports_node_arg hc)
        exact ⟨(Finset.singleton_subset_iff.2 hℓ).trans hss,
          Tree.supports_sub_of_supports hc hss (hunit _)⟩
      | @destroy ℓ κ r =>
        have hℓ : ℓ ∈ s := mem_of_supports_name (Tree.supports_node_arg hc)
        exact ⟨(Finset.singleton_subset_iff.2 hℓ).trans hss,
          Tree.supports_sub_of_supports hc hss (hunit _)⟩
    have hl : l.names ⊆ s ∪ B ∪ (MvLbl.node l : MvLbl 𝔸 W Fml X).given :=
      (hact.names_subset hW).trans
        (Finset.union_subset (Finset.union_subset key.1 (hp.trans hss)) hg)
    exact ⟨Cfg.supports_setThr hσ' (Finset.mem_coe.2 (hss hts)) key.2
      (supports_iff_supp.2 ((hact.supp_part hW).trans (Finset.union_subset (hp.trans hss) hl))),
      MvLbl.supports_iff.2 hl⟩

section Beside

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {x x' : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}

theorem BsThr.proof_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a) (h : BsThr M sem E x B N l x') :
    BsThr M sem E (π • x) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) (π • x') := by
  cases h with
  | @mk σ₂ σ₂' g₁ g₁' q s B N l hbs hprod =>
    refine BsThr.mk (hbs.proof_smul hE hsem π) ?_
    rw [hN.part π hπ, Cfg.slots_smul]
    exact Cfg.prod_smul π hprod

theorem BsEnv.proof_smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a) {acc : Bool}
    (h : BsEnv sem E x B N l acc x') :
    BsEnv sem E (π • x) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) acc (π • x') := by
  cases h with
  | @env σ₂ g₁ g₁' q q' B N l acc hmE hnew hok hprod =>
    refine BsEnv.env (hN.move π hπ _ _ _ _ _ _ hmE) ?_ ?_ ?_
    · intro l₀ e
      have e' : l = .node (π⁻¹ • l₀) := by
        rw [← MvLbl.smul_node, ← e, inv_smul_smul]
      have h1 := hnew _ e'
      have h2 : l₀.new = (π⁻¹ • l₀).new.map π.toEmbedding := by
        rw [← Lbl.new_smul, smul_inv_smul]
      rw [h2, Cfg.smul_pool, Cfg.smul_out, FMap.smul_dom, FMap.smul_dom, ← Finset.map_union]
      exact (Finset.disjoint_map _).2 h1
    · rw [hN.part π hπ, hN.part π hπ]
      exact hok.smul hsem π
    · rw [hN.part π hπ, Cfg.slots_smul]
      exact Cfg.prod_smul π hprod
  | @take σ₂ g₁ q q' B N acc s x r r' hmE hout hr hj hprod =>
    have h1 := hN.move π hπ _ _ _ _ _ _ hmE
    rw [MvLbl.smul_cont, Cfg.smul_tok_val] at h1
    have hr' := NomSepAlg.join_smul π hr
    rw [show π • σ₂.tokPart s = (π • σ₂).tokPart (π s) from
      (Cfg.part_smul π σ₂ emp (.tok s)).symm] at hr'
    have h2 : BsEnv sem E (π • σ₂, π • g₁, π • q) (B.map π.toEmbedding) (N.map π.toEmbedding)
        .quiet acc (((π • σ₂).dropOut (π s)).dropTok (π s), π • g₁, π • q') := by
      refine BsEnv.take h1 (FMap.smul_val_of_some π hout) hr' ?_ ?_
      · rw [hN.part π hπ, hN.part π hπ]
        exact NomSepAlg.join_smul π hj
      · rw [← Cfg.smul_dropOut, ← Cfg.smul_dropTok, hN.part π hπ, Cfg.slots_smul]
        exact Cfg.prod_smul π hprod
    rw [← Cfg.smul_dropOut, ← Cfg.smul_dropTok] at h2
    exact h2

omit [MulAction (FinPerm 𝔸) E.Q] [Nominal 𝔸 X] in
theorem BsThr.proof_known (hW : NomSepAlg.W1 𝔸 W) (h : BsThr M sem E x B N l x') : B ⊆ N := by
  cases h with
  | mk hbs _ => exact hbs.proof_made_subset hW

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem BsEnv.proof_known (hN : E.Named G) {acc : Bool} (h : BsEnv sem E x B N l acc x') : B ⊆ N := by
  cases h with
  | env hmE _ _ _ => exact hN.known _ _ _ _ _ _ hmE
  | take hmE _ _ _ => exact hN.known _ _ _ _ _ _ hmE

omit [MulAction (FinPerm 𝔸) E.Q] [Nominal 𝔸 X] in
theorem BsThr.proof_fresh (h : BsThr M sem E x B N l x') : l.made ⊆ B := by
  cases h with
  | mk hbs _ => exact BStep.proof_fresh hbs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem BsEnv.proof_fresh (hN : E.Named G) {acc : Bool} (h : BsEnv sem E x B N l acc x') :
    l.made ⊆ B := by
  cases h with
  | env hmE _ _ _ => exact hN.fresh _ _ _ _ _ _ hmE
  | take hmE _ _ _ => exact Finset.empty_subset _

theorem BsThr.proof_made (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (hN : E.Named G) {s : Finset 𝔸} (hGs : G ⊆ s) (hx : Supports (↑s : Set 𝔸) x)
    (h : BsThr M sem E x B N l x') :
    Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) x' ∧ Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) l := by
  have hσ : Supports (↑s : Set 𝔸) x.1 := fun π hπ => congrArg Prod.fst (hx π hπ)
  have hq : Supports (↑s : Set 𝔸) x.2.2 := fun π hπ => congrArg (fun y => y.2.2) (hx π hπ)
  have hss : s ⊆ s ∪ B ∪ l.given := Finset.subset_union_left.trans Finset.subset_union_left
  cases h with
  | @mk σ₂ σ₂' g₁ g₁' q t B N l hbs hprod =>
    obtain ⟨h1, h2⟩ := hbs.proof_supports hW hM hI hσ
    have hq' := hq.mono (Finset.coe_subset.2 hss)
    exact ⟨supports_pair h1 (supports_pair (Cfg.proof_supports_prod h1
      (supports_iff_supp.2 (hN.supp_part (hGs.trans hss) hq')) hprod) hq'), h2⟩

theorem BsEnv.proof_made (hN : E.Named G) {s : Finset 𝔸} (hGs : G ⊆ s)
    (hx : Supports (↑s : Set 𝔸) x) {acc : Bool} (h : BsEnv sem E x B N l acc x') :
    Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) x' ∧ Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) l := by
  have hσ : Supports (↑s : Set 𝔸) x.1 := fun π hπ => congrArg Prod.fst (hx π hπ)
  have hg : Supports (↑s : Set 𝔸) x.2.1 := fun π hπ => congrArg (fun y => y.2.1) (hx π hπ)
  have hq : Supports (↑s : Set 𝔸) x.2.2 := fun π hπ => congrArg (fun y => y.2.2) (hx π hπ)
  have hss : s ⊆ s ∪ B ∪ l.given := Finset.subset_union_left.trans Finset.subset_union_left
  cases h with
  | @env σ₂ g₁ g₁' q q' B N l acc hmE hnew hok hprod =>
    obtain ⟨h1, h2⟩ := hN.made s q B N l acc q' hGs hq hmE
    have hσ' := hσ.mono (Finset.coe_subset.2 hss)
    exact ⟨supports_pair hσ' (supports_pair (Cfg.proof_supports_prod hσ'
      (supports_iff_supp.2 (hN.supp_part (hGs.trans hss) h1)) hprod) h1), h2⟩
  | @take σ₂ g₁ q q' B N acc t x r r' hmE hout hr hj hprod =>
    obtain ⟨h1, -⟩ := hN.made s q B N _ acc q' hGs hq hmE
    obtain ⟨hts, hxs, hrs⟩ := Cfg.supports_out hσ hout
    have hsub : s ∪ B ∪ (MvLbl.cont t x r (σ₂.tok.val t) : MvLbl 𝔸 W Fml X).given
        ⊆ s ∪ B ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml X).given := by
      refine Finset.union_subset Finset.subset_union_left ?_
      exact (Finset.union_subset (Finset.singleton_subset_iff.2 hts)
        (Finset.union_subset hxs (Finset.union_subset hrs (Cfg.supp_tok_val hσ)))).trans hss
    exact ⟨supports_pair
      (Cfg.supports_dropTok
        (Cfg.supports_dropOut (hσ.mono (Finset.coe_subset.2 hss)) (Finset.mem_coe.2 (hss hts)))
        (Finset.mem_coe.2 (hss hts)))
      (supports_pair (hg.mono (Finset.coe_subset.2 hss))
        (h1.mono (Finset.coe_subset.2 hsub))),
      MvLbl.supports_iff.2 (Finset.empty_subset _)⟩

end Beside

theorem Env.Named.proof_beside (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    (hN : E.Named G) (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    (E.beside M sem F).Named G where
  part π hπ x := rfl
  move π hπ x B N l acc x' hm := by
    have hm' : (BsThr M sem E x B N l x' ∧ (acc = true → F x.2.2)) ∨ BsEnv sem E x B N l acc x' :=
      hm
    rcases hm' with ⟨hb, hacc⟩ | hm'
    · exact Or.inl ⟨hb.proof_smul hE hsem hN hπ, fun h => hF π hπ _ (hacc h)⟩
    · exact Or.inr (hm'.proof_smul hsem hN hπ)
  known x B N l acc x' hm := by
    have hm' : (BsThr M sem E x B N l x' ∧ (acc = true → F x.2.2)) ∨ BsEnv sem E x B N l acc x' :=
      hm
    rcases hm' with ⟨hb, -⟩ | hm'
    · exact hb.proof_known hW
    · exact hm'.proof_known hN
  made s x B N l acc x' hGs hx hm := by
    have hm' : (BsThr M sem E x B N l x' ∧ (acc = true → F x.2.2)) ∨ BsEnv sem E x B N l acc x' :=
      hm
    rcases hm' with ⟨hb, -⟩ | hm'
    · exact hb.proof_made hW hM hI hN hGs hx
    · exact hm'.proof_made hN hGs hx
  fresh x B N l acc x' hm := by
    have hm' : (BsThr M sem E x B N l x' ∧ (acc = true → F x.2.2)) ∨ BsEnv sem E x B N l acc x' :=
      hm
    rcases hm' with ⟨hb, -⟩ | hm'
    · exact hb.proof_fresh
    · exact hm'.proof_fresh hN

end Pool

end SSA
