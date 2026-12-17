module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBackHeap.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackAct.lean
   Revision 35c1ddb8d54016a819c931eaf954b576c48e3f1d. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V35c1ddb8.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Infinite 𝔸] in
theorem BkGh.proof_made_empty (gh : BkGh 𝔸) (t : 𝔸) : gh.made t ∅ = gh := by
  obtain ⟨Pc, rt⟩ := gh
  simp [BkGh.made]

omit [Infinite 𝔸] in
theorem proof_bdPerm_mem (L : List (𝔸 × 𝔸)) (a : 𝔸) :
    bdPerm L a = a ∨ bdPerm L a ∈ (L.map Prod.fst).toFinset ∨
      bdPerm L a ∈ (L.map Prod.snd).toFinset := by
  induction L with
  | nil => exact Or.inl rfl
  | cons b L ih =>
    have e : bdPerm (b :: L) = FinPerm.swap b.1 b.2 * bdPerm L := by
      simp [bdPerm]
    rw [e, FinPerm.mul_apply]
    by_cases h1 : bdPerm L a = b.1
    · rw [h1, FinPerm.swap_apply_left]
      simp
    by_cases h2 : bdPerm L a = b.2
    · rw [h2, FinPerm.swap_apply_right]
      simp
    rw [FinPerm.swap_apply_of_ne_of_ne h1 h2]
    rcases ih with h | h | h
    · exact Or.inl h
    · simp only [List.mem_toFinset, List.mem_map] at h ⊢
      obtain ⟨c, hc, hc'⟩ := h
      exact Or.inr (Or.inl ⟨c, List.mem_cons_of_mem _ hc, hc'⟩)
    · simp only [List.mem_toFinset, List.mem_map] at h ⊢
      obtain ⟨c, hc, hc'⟩ := h
      exact Or.inr (Or.inr ⟨c, List.mem_cons_of_mem _ hc, hc'⟩)

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem FMap.proof_val_apply_of_fix {β : Type*} [MulAction (FinPerm 𝔸) β] {π : FinPerm 𝔸}
    {m : FMap 𝔸 β} (h : π • m = m) (a : 𝔸) : m.val (π a) = (m.val a).map fun b => π • b := by
  conv_lhs => rw [← h]
  exact FMap.smul_val_apply π m a

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem FMap.proof_smul_eq_of_apply {β : Type*} [MulAction (FinPerm 𝔸) β] {π : FinPerm 𝔸}
    {m : FMap 𝔸 β} (h : ∀ a, m.val (π a) = (m.val a).map fun b => π • b) : π • m = m := by
  refine FMap.ext_val (funext fun a => ?_)
  obtain ⟨c, rfl⟩ : ∃ c, π c = a := ⟨π⁻¹ a, by simp⟩
  rw [FMap.smul_val_apply, h]

omit [Infinite 𝔸] in
theorem proof_supports_lzOf {Q : Type u} [MulAction (FinPerm 𝔸) Q] {s : Set 𝔸}
    {q : Q ⊕ (Q × Part 𝔸 W Fml)} (h : Supports s q) : Supports s (lzOf q) := by
  cases q with
  | inl y => exact fun π hπ => Sum.inl_injective (h π hπ)
  | inr y => exact fun π hπ => congrArg Prod.fst (Sum.inr_injective (h π hπ))

omit [Infinite 𝔸] in
theorem proof_smul_bind_fz (hfz : ∀ (π : FinPerm 𝔸) (z : Z), fz (π • z) = π • fz z) (π : FinPerm 𝔸)
    (c : Tree (thrSigF 𝔸 Fml S).R Z) :
    π • Tree.bind c (fun z => Tree.ret (fz z)) = Tree.bind (π • c) (fun z => Tree.ret (fz z)) := by
  rw [Tree.smul_bind]
  congr 1
  funext z
  rw [Tree.smul_ret, ← hfz, smul_inv_smul]

theorem BackLib.proof_supports_pool {Q : Type u} (hfz : ∀ (π : FinPerm 𝔸) (z : Z), fz (π • z) = π • fz z)
    {U Pc D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {o : LibSt 𝔸 S W Fml Y Q} {gE : Part 𝔸 W Fml}
    {x' : LibSt 𝔸 S W Fml Y Q} (hL : BackLib fz U Pc D σ o gE x')
    (ho : Supports (↑D : Set 𝔸) o.pool) (hσ : Supports (↑D : Set 𝔸) σ) (hPc : Pc ⊆ D) :
    Supports (↑D : Set 𝔸) x'.pool := by
  intro π hπ
  have ho' := ho π hπ
  have hσ' := hσ π hπ
  have hPcπ : ∀ a, π a ∈ Pc ↔ a ∈ Pc := by
    intro a
    constructor
    · intro h
      have e : π (π a) = π a := hπ _ (Finset.mem_coe.2 (hPc h))
      rw [π.injective e] at h
      exact h
    · intro h
      rw [hπ a (Finset.mem_coe.2 (hPc h))]
      exact h
  have hoP : π • o.pool.pool = o.pool.pool := congrArg Cfg.pool ho'
  have hoT : π • o.pool.tok = o.pool.tok := congrArg Cfg.tok ho'
  have hoO : π • o.pool.out = o.pool.out := congrArg Cfg.out ho'
  have hoR : π • o.pool.rest = o.pool.rest := congrArg Cfg.rest ho'
  have hoL : π • o.pool.lk = o.pool.lk := congrArg (fun σ => σ.lk) ho'
  have hoH : π • o.pool.th = o.pool.th := congrArg (fun σ => σ.th) ho'
  have hsP : π • σ.pool = σ.pool := congrArg Cfg.pool hσ'
  have hsT : π • σ.tok = σ.tok := congrArg Cfg.tok hσ'
  have hsR : π • σ.rest = σ.rest := congrArg Cfg.rest hσ'
  have hsL : π • σ.lk = σ.lk := congrArg (fun σ => σ.lk) hσ'
  have hsH : π • σ.th = σ.th := congrArg (fun σ => σ.th) hσ'
  have eL : π • x'.pool.lk = x'.pool.lk := by
    refine FMap.proof_smul_eq_of_apply fun a => ?_
    rw [hL.lk, hL.lk, FMap.proof_val_apply_of_fix hsL, FMap.proof_val_apply_of_fix hoL]
    by_cases ha : a ∈ Pc <;> simp [ha, hPcπ]
  have eH : π • x'.pool.th = x'.pool.th := by
    refine FMap.proof_smul_eq_of_apply fun a => ?_
    rw [hL.th, hL.th, FMap.proof_val_apply_of_fix hsH, FMap.proof_val_apply_of_fix hoH]
    by_cases ha : a ∈ Pc <;> simp [ha, hPcπ]
  have eP : π • x'.pool.pool = x'.pool.pool := by
    refine FMap.proof_smul_eq_of_apply fun a => ?_
    rw [hL.pool, hL.pool, FMap.proof_val_apply_of_fix hsP, FMap.proof_val_apply_of_fix hoP]
    cases o.pool.pool.val a with
    | some e => rfl
    | none =>
      cases σ.pool.val a with
      | none => rfl
      | some e =>
        show some _ = some _
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, proof_smul_bind_fz hfz]
  have eT : π • x'.pool.tok = x'.pool.tok := by
    refine FMap.proof_smul_eq_of_apply fun a => ?_
    rw [hL.tok, hL.tok, FMap.proof_val_apply_of_fix hsT, FMap.proof_val_apply_of_fix hoT]
    cases o.pool.tok.val a with
    | some e => rfl
    | none => rfl
  have eO : π • x'.pool.out = x'.pool.out := by
    rw [hL.out, hoO]
  have eR : π • x'.pool.rest = x'.pool.rest := by
    have h1 := NomSepAlg.join_smul π hL.rest
    rw [hoR, hsR] at h1
    exact join_func h1 hL.rest
  show (⟨π • x'.pool.toTbl, π • x'.pool.pool, π • x'.pool.tok, π • x'.pool.out,
    π • x'.pool.rest⟩ : Cfg 𝔸 S W Fml Y) = x'.pool
  rw [eP, eT, eO, eR]
  show (⟨⟨π • x'.pool.lk, π • x'.pool.th⟩, x'.pool.pool, x'.pool.tok, x'.pool.out,
    x'.pool.rest⟩ : Cfg 𝔸 S W Fml Y) = x'.pool
  rw [eL, eH]

theorem proof_back_step_base (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (hfz : ∀ (π : FinPerm 𝔸) (z : Z), fz (π • z) = π • fz z)
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml Z} {q : (Env.lazyOf M sem E G Rs).Q}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    {z : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸} {k : S.Kind} {a : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, a⟩ → Tree (thrSigF 𝔸 Fml S).R Z} {p : Part 𝔸 W Fml}
    (hB : LzBack M sem E fz own G bs gh D σ ((Env.lazyOf M sem E G Rs).part q) (lzOf q) D' σ' x')
    (hK : Known (Env.lazyOf M sem E G Rs) D σ q)
    (hfit : FitsAt sem σ ((Env.lazyOf M sem E G Rs).part q) z)
    (hst : Step M sem σ ((Env.lazyOf M sem E G Rs).part q) t B N σ₁)
    (hd : Disjoint B (D ∪ supp z.1))
    (hbase : σ.pool.val t = some (Tree.node ⟨.inl k, a⟩ κ, p))
    (hsafe : SafeActs M σ) (hout : σ.out = FMap.empty) :
    ∃ (D'' : Finset 𝔸) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ', x'') ∧
      LzBack M sem E fz own G bs gh (D ∪ N ∪ supp z.1) σ₁
        ((Env.lazyOf M sem E G Rs).part q) (lzOf q) D'' σ' x'' := by
  have hna : ∀ {a' : (thrSigF 𝔸 Fml S).Act} {κ' : (thrSigF 𝔸 Fml S).R a' → Tree (thrSigF 𝔸 Fml S).R Z}
      {p' : Part 𝔸 W Fml}, σ.pool.val t = some (Tree.node a' κ', p') → a'.kind = Sum.inl k := by
    intro a' κ' p' h
    rw [hbase] at h
    exact (congrArg (fun a => a.kind) (Tree.node_act_inj (Prod.mk.inj (Option.some.inj h)).1)).symm
  cases hst with
  | @base k' v κ' p₀ e z₀ B b w' h' ht he hpe hact hj' =>
    -- the names of the source
    have hzD : supp z.1 ⊆ D := Known.supp_whole hK hfit
    have hDq : Supports (X := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (↑D : Set 𝔸) (lzOf q) :=
      proof_supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hK.state
    have hstep := Step.base (M := M) (sem := sem) ht he hpe hact hj'
    generalize hgdef : (Env.lazyOf M sem E G Rs).part q = g at *
    obtain ⟨pre, hbs, hP, hPool, hTbl, hLib, hInv, hHeap, hD', z', hF'⟩ := hB
    obtain ⟨-, -, hDenv, hDwait, -, hDbound, -, -⟩ := LzSt.supports_iff.1 hDq
    obtain ⟨hDopool, -, hDoenv, hDofree, -⟩ := SSA.SC.Pool.LibSt.supports_iff.1 hDenv
    have hBD : Disjoint B D := hd.mono_right Finset.subset_union_left
    have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
    -- the step is the step at the whole of the source
    obtain ⟨e₀, he₀, hpe₀⟩ := hfit.prod.take (Cfg.thr_mem_slots.2 htm)
    rw [Cfg.part_thr_of ht] at hpe₀
    obtain rfl := he.func he₀
    obtain rfl := join_func hpe hpe₀
    -- the actions of the thread are safe, and their arguments have names known
    have hsafe' : ∀ (k₂ : S.Kind) (v₂ : S.Arg k₂)
        (κ₂ : (thrSigF 𝔸 Fml S).R ⟨.inl k₂, v₂⟩ → Tree (thrSigF 𝔸 Fml S).R Z) (p₂ : Part 𝔸 W Fml),
        σ.pool.val t = some (Tree.node ⟨.inl k₂, v₂⟩ κ₂, p₂) →
          M.step ⟨k₂, v₂⟩ p₂.1 ≠ none ∧ Disjoint B (supp v₂) := fun k₂ v₂ κ₂ p₂ h₂ =>
      ⟨hsafe t k₂ v₂ κ₂ p₂ h₂, hBD.mono_right (supp_subset (Tree.supports_node_arg
        (S := thrSigF 𝔸 Fml S) (k := Sum.inl k₂) (Cfg.supports_thr hK.pool h₂).2.1))⟩
    obtain ⟨hnf, hdv⟩ := hsafe' k' v κ' p₀ ht
    -- the names after the action: those known, and those made
    have hbw : supp (b, w') ⊆ D ∪ B := by
      obtain ⟨O, hO, hmem, -, -⟩ := hact
      have hres := hI ⟨k', v⟩ z₀.1 O hO _ hmem
      rw [Res.supp_mk, ActSig.supp_act] at hres
      have hvD : supp v ⊆ D := supp_subset (Tree.supports_node_arg
        (S := thrSigF 𝔸 Fml S) (k := Sum.inl k') (Cfg.supports_thr hK.pool ht).2.1)
      intro a ha
      by_cases haB : a ∈ B
      · exact Finset.mem_union_right _ haB
      · rcases Finset.mem_union.1 (hres (Finset.mem_sdiff.2 ⟨ha, haB⟩)) with h1 | h1
        · exact Finset.mem_union_left _ (hvD h1)
        · exact Finset.mem_union_left _ (hzD h1)
    have hBN : B ⊆ supp (b, w') := by
      obtain ⟨O, -, -, hB', -⟩ := hact
      exact hB'
    -- the thread in the target
    have ht₂ : x'.pool.pool.val t = some (Tree.node ⟨.inl k', v⟩
        (fun r => Tree.bind (κ' r) fun z => Tree.ret (fz z)), p₀) := by
      rw [hLib.pool, FMap.not_mem_dom_iff.1 fun h => Finset.disjoint_left.1 hInv.libThr h htm, ht]
      simp [Tree.bind_node]
    have htm₂ : t ∈ x'.pool.pool.dom := FMap.mem_dom_of_eq_some ht₂
    have hbs₂ := BStep.base (sem := sem) ht₂ hnf hpe.1 hact hj' hdv (subset_refl (supp b ∪ supp h'))
    -- the frame in the source
    obtain ⟨cc, hcc, hgcc⟩ := Cfg.take_env hfit.prod
    obtain ⟨ct, hct, hpct⟩ := hcc.take (Finset.mem_erase.2 ⟨by simp, Cfg.thr_mem_slots.2 htm⟩)
    rw [Cfg.part_thr_of ht] at hpct
    obtain ⟨ct', hct', hgct'⟩ := he.take (Finset.mem_erase.2 ⟨by simp, Cfg.env_mem_slots⟩)
    rw [Finset.erase_right_comm] at hct'
    obtain rfl := hct'.func hct
    have hgct : Join g ct' e := hgct'
    obtain ⟨hc, hhc, hcg⟩ := join_assoc' hj' (join_comm hgct.1)
    obtain ⟨Y₀, hY₀⟩ := hHeap hc w' hcg
    have hhe := back_heap_eq hP hPool hTbl hLib hInv hout hcc hF'.prod
    obtain ⟨f, hf, hpf⟩ := join_assoc hpct.1 hhe
    obtain ⟨f₂, hf₂, hhf₂⟩ := join_assoc hhc hY₀
    obtain rfl := join_func hf₂ hf
    -- the frame in the target
    obtain ⟨e₂, he₂, hpe₂⟩ := Cfg.take_thr hLib.prod ht₂
    obtain ⟨c', hc', hgc'⟩ := Cfg.take_env hF'.prod
    obtain ⟨f', hf', hpf'⟩ := join_assoc hpe₂.1 hgc'.1
    obtain rfl : f' = f₂ := join_cancel (join_comm hpf') (join_comm hpf)
    obtain ⟨X₁, hX₁, hX₁c⟩ := join_assoc' hhf₂ hf'
    -- the pool of the liberal environment after the step, and its product
    have hgE : E.part x'.env = E.part (lzOf q).env.env := congrArg E.part hLib.env
    have hsl₂ : (x'.pool.setThr t ((κ' b).bind fun z => Tree.ret (fz z)) (h', p₀.2)).slots =
        x'.pool.slots := by
      rw [Cfg.slots_setThr, Finset.insert_eq_of_mem (Cfg.thr_mem_slots.2 htm₂)]
    have hg₁' : BigJoin ((x'.pool.setThr t ((κ' b).bind fun z => Tree.ret (fz z)) (h', p₀.2)).part
        (E.part (lzOf q).env.env))
        (x'.pool.setThr t ((κ' b).bind fun z => Tree.ret (fz z)) (h', p₀.2)).slots
        ((X₁, x'.prod.2) : Part 𝔸 W Fml) := by
      rw [Cfg.part_setThr, hsl₂]
      exact BigJoin.replace (Cfg.thr_mem_slots.2 htm₂) he₂ ⟨hX₁, hpe₂.2⟩
    -- the names of the whole of the target: those known, and those that are bound later
    have hz'U : supp z'.1 ⊆ D ∪ (pre.map Prod.snd).toFinset := by
      rw [hW _ _ _ hhe]
      refine Finset.union_subset ?_ ?_
      · have h1 := hW _ _ _ hgcc.1
        exact ((Finset.subset_union_right.trans h1.symm.subset).trans hzD).trans
          Finset.subset_union_left
      · intro n hn
        have hc := supp_fst_subset_part hInv.seenProd (mem_supp_smul.1 hn)
        have hcD : (bdPerm pre)⁻¹ n ∈ D := hInv.seenD hc
        have e1 : n = bdPerm pre ((bdPerm pre)⁻¹ n) := by simp
        rcases proof_bdPerm_mem pre ((bdPerm pre)⁻¹ n) with h | h | h
        · rw [e1, h]
          exact Finset.mem_union_left _ hcD
        · rw [e1]
          refine Finset.mem_union_left _ (hDwait ?_)
          simp only [List.mem_toFinset, List.mem_map] at h
          obtain ⟨c, hc, hc'⟩ := h
          rw [← hc']
          exact hP.wait c hc
        · rw [e1]
          exact Finset.mem_union_right _ h
    have hbsU : (bs.map Prod.snd).toFinset ⊆ D ∪ (pre.map Prod.snd).toFinset := by
      intro n hn
      rw [hbs] at hn
      simp only [List.map_append, List.toFinset_append, Finset.mem_union] at hn
      rcases hn with hn | hn
      · exact Finset.mem_union_right _ hn
      · simp only [List.mem_toFinset, List.mem_map] at hn
        obtain ⟨c, hc, rfl⟩ := hn
        exact Finset.mem_union_left _ (hDbound c hc).2
    have hdisj : Disjoint (B \ x'.free) (D' ∪ supp z'.1) := by
      refine Finset.disjoint_left.2 fun n hn hn' => ?_
      obtain ⟨hnB, hnV⟩ := Finset.mem_sdiff.1 hn
      have hnD : n ∉ D := Finset.disjoint_left.1 hBD hnB
      have hnU : n ∈ D ∪ (pre.map Prod.snd).toFinset := by
        rcases Finset.mem_union.1 hn' with h | h
        · rcases Finset.mem_union.1 (hD' h) with h | h
          · exact Finset.mem_union_left _ h
          · exact hbsU h
        · exact hz'U h
      have hnU' : n ∈ (pre.map Prod.snd).toFinset \ D :=
        Finset.mem_sdiff.2 ⟨(Finset.mem_union.1 hnU).resolve_left hnD, hnD⟩
      exact hnV (hLib.free.2.2 hnU')
    -- the move of the target
    have hDσ₂ : Supports (↑D : Set 𝔸) x'.pool :=
      BackLib.proof_supports_pool hfz hLib hDopool hK.pool hInv.pcD
    have hDqE : Supports (↑D : Set 𝔸) x'.env := by
      rw [hLib.env]
      exact hDoenv
    have hlb : LbThr M sem E x' (B \ x'.free) (supp b ∪ supp h') .quiet
        ⟨x'.pool.setThr t ((κ' b).bind fun z => Tree.ret (fz z)) (h', p₀.2), (X₁, x'.prod.2),
          x'.env, x'.free \ B, x'.priv⟩ :=
      LbThr.out (E := E) (q := x'.env) (g₁ := x'.prod) (V := x'.free) (P := x'.priv) hbs₂ rfl
        ⟨D, hDσ₂, hDqE, Finset.disjoint_of_subset_left Finset.inter_subset_left hBD⟩
        (by rw [hgE]; exact hg₁')
    have hF'' : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part
        ⟨x'.pool.setThr t ((κ' b).bind fun z => Tree.ret (fz z)) (h', p₀.2), (X₁, x'.prod.2),
          x'.env, x'.free \ B, x'.priv⟩) ((Y₀, z'.2) : Part 𝔸 W Fml) :=
      ⟨BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hc') ⟨hX₁c, hgc'.2⟩,
        ⟨hF'.agree.hdls, hF'.agree.cells, hF'.agree.runs, hF'.agree.stopped⟩, hF'.good, hF'.out⟩
    have hmv : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move (D', σ', x') false
        (D' ∪ (supp b ∪ supp h') ∪ supp z'.1, σ',
          ⟨x'.pool.setThr t ((κ' b).bind fun z => Tree.ret (fz z)) (h', p₀.2), (X₁, x'.prod.2),
            x'.env, x'.free \ B, x'.priv⟩) :=
      EMove.mk hF' (Or.inl ⟨hlb, fun h => absurd h (by simp)⟩) (Move.quiet rfl) ⟨_, hF''⟩ hdisj
    refine ⟨_, _, Sys.Reach.move hmv, pre, hbs, hP,
      ⟨hPool.pool, hPool.tok, hPool.out, hPool.rest⟩, ⟨hTbl.lk, hTbl.th⟩, ?_, ?_, hHeap, ?_, _, hF''⟩
    · -- the liberal environment after the move
      refine ⟨fun n => ?_, hLib.tok, hLib.out, hLib.rest, hLib.lk, hLib.th, hg₁', hLib.env,
        ⟨?_, ?_, ?_⟩, hLib.priv⟩
      · by_cases hn : n = t
        · subst hn
          simp only [Cfg.setThr, FMap.val_insert_self,
            FMap.not_mem_dom_iff.1 fun h => Finset.disjoint_left.1 hInv.libThr h htm]
          rfl
        · simp only [Cfg.setThr, FMap.val_insert_of_ne _ hn]
          exact hLib.pool n
      · intro n hn
        exact Finset.mem_sdiff.2 ⟨hLib.free.1 hn, fun h => Finset.disjoint_left.1 hBD h (hDofree hn)⟩
      · intro n hn
        obtain ⟨hnV, hnB⟩ := Finset.mem_sdiff.1 hn
        rcases Finset.mem_union.1 (hLib.free.2.1 hnV) with h | h
        · exact Finset.mem_union_left _ h
        · obtain ⟨hnU, hnD⟩ := Finset.mem_sdiff.1 h
          refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hnU, fun h₁ => ?_⟩)
          simp only [Finset.mem_union] at h₁
          rcases h₁ with (h₁ | h₁ | h₁) | h₁
          · exact hnD h₁
          · exact hnD (hzD h₁)
          · rcases Finset.mem_union.1 (hbw h₁) with h₂ | h₂
            · exact hnD h₂
            · exact hnB h₂
          · exact hnD (hzD h₁)
      · intro n hn
        obtain ⟨hnU, hnD₁⟩ := Finset.mem_sdiff.1 hn
        have hnD : n ∉ D := fun h => hnD₁ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        refine Finset.mem_sdiff.2 ⟨hLib.free.2.2 (Finset.mem_sdiff.2 ⟨hnU, hnD⟩), fun h => hnD₁ ?_⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (hBN h)))
    · -- the invariants
      have hDD₁ : D ⊆ D ∪ (supp z₀.1 ∪ supp (b, w')) ∪ supp z₀.1 :=
        Finset.subset_union_left.trans Finset.subset_union_left
      have hdom : (σ.setThr t (κ' b) (h', p₀.2)).pool.dom = σ.pool.dom := by
        simp only [Cfg.setThr, FMap.dom_insert, Finset.insert_eq_of_mem htm]
      have hval : ∀ s, s ≠ t → (σ.setThr t (κ' b) (h', p₀.2)).pool.val s = σ.pool.val s :=
        fun s hs => FMap.val_insert_of_ne _ hs _
      have hvalt : (σ.setThr t (κ' b) (h', p₀.2)).pool.val t = some (κ' b, (h', p₀.2)) :=
        FMap.val_insert_self _ _ _
      exact { hInv with
        seenD := hInv.seenD.trans hDD₁
        pcD := hInv.pcD.trans hDD₁
        libThr := by rw [hdom]; exact hInv.libThr
        conf := by
          obtain ⟨s₀, hs₀, hs₀d⟩ := hInv.conf
          exact ⟨s₀ ∪ B, hstep.supports_made hW hI hM hs₀ hsafe',
            Finset.disjoint_union_left.2 ⟨hs₀d, hBD.mono_right (Finset.union_subset hDwait hDofree)⟩⟩
        cpTh := by rw [hdom]; exact hInv.cpTh
        tsThr := by
          intro s c p' hs n hn hnP
          by_cases hst : s = t
          · subst hst
            rw [hvalt] at hs
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
            exact hInv.tsThr s _ p₀ ht n hn hnP
          · rw [hval s hst] at hs
            exact hInv.tsThr s c p' hs n hn hnP
        tsOld := by
          intro s c p' hs
          by_cases hst : s = t
          · subst hst
            rw [hvalt] at hs
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
            exact hInv.tsOld s _ p₀ ht
          · rw [hval s hst] at hs
            exact hInv.tsOld s c p' hs }
    · -- the names known in the target
      have hUbs : (pre.map Prod.snd).toFinset ⊆ (bs.map Prod.snd).toFinset := by
        rw [hbs, List.map_append, List.toFinset_append]
        exact Finset.subset_union_left
      have hDD₁ : D ⊆ D ∪ (supp z₀.1 ∪ supp (b, w')) ∪ supp z₀.1 :=
        Finset.subset_union_left.trans Finset.subset_union_left
      have hN' : supp (𝔸 := 𝔸) b ∪ supp h' ⊆ supp (b, w') := by
        rw [supp_prod, hW _ _ _ hj']
        exact Finset.union_subset_union subset_rfl Finset.subset_union_left
      refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
      · exact hD'.trans (Finset.union_subset_union hDD₁ subset_rfl)
      · refine hN'.trans fun n hn => ?_
        simp only [Finset.mem_union]
        tauto
      · exact hz'U.trans (Finset.union_subset_union hDD₁ hUbs)
  | fork ht => exact absurd (hna ht) (by simp)
  | stop ht => exact absurd (hna ht) (by simp)
  | stopRest ht => exact absurd (hna ht) (by simp)
  | ret ht =>
    rw [hbase] at ht
    exact absurd (Prod.mk.inj (Option.some.inj ht)).1.symm (Tree.ret_ne_node _ _ _)
  | join ht => exact absurd (hna ht) (by simp)
  | detach ht => exact absurd (hna ht) (by simp)
  | newlock ht => exact absurd (hna ht) (by simp)
  | acquire ht => exact absurd (hna ht) (by simp)
  | release ht => exact absurd (hna ht) (by simp)
  | destroy ht => exact absurd (hna ht) (by simp)

end SSA.V35c1ddb8.SC.Pool
