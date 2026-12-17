module

public import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackShared.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackAux.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdEnvLem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdKey.lean
   Revision 086d6bf5475828856f8feeec52f913435c46d3e7. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V086d6bf5.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V0ec8184a.SC.Pool (lib_part_smul)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem proof_fwdk_bigJoin_sub {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {x : Part 𝔸 W Fml} {T : Finset 𝔸} (h : BigJoin f s x) (hf : ∀ i ∈ s, tkn (f i) ⊆ T) :
    tkn x ⊆ T := by
  induction h with
  | empty => rw [tkn_emp]; exact Finset.empty_subset _
  | @insert i s r x hi _ hj ih =>
    rw [tkn_join hj]
    exact Finset.union_subset (hf i (Finset.mem_insert_self i s))
      (ih fun j hj' => hf j (Finset.mem_insert_of_mem hj'))

theorem proof_fwdk_keyFree_rest
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {k e f e' f' h h' A B : Finset 𝔸}
    (he : e' ∪ f' ⊆ e ∪ f ∪ B) (hh : h' ⊆ h ∪ B)
    (h0 : Disjoint (k ∪ e ∪ f ∪ h) A) (hB : Disjoint B A) : Disjoint (k ∪ e' ∪ f' ∪ h') A := by
  simp only [Finset.disjoint_union_left] at h0 ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h0
  have h5 : Disjoint (e' ∪ f') A :=
    Disjoint.mono_left he (Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨h2, h3⟩, hB⟩)
  rw [Finset.disjoint_union_left] at h5
  exact ⟨⟨⟨h1, h5.1⟩, h5.2⟩, Disjoint.mono_left hh (Finset.disjoint_union_left.2 ⟨h4, hB⟩)⟩

theorem proof_fwd_tact_dom {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') : T'.lk.dom ∪ T'.th.dom ⊆ T.lk.dom ∪ T.th.dom ∪ l.made := by
  intro x hx
  cases h with
  | fork a Q _ _ =>
    simp only [Tbl.thIns, FMap.dom_insert, Lbl.made, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢
    tauto
  | stop a Q pq hQ _ _ =>
    have := FMap.mem_dom_of_eq_some hQ
    simp only [Tbl.thIns, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at hx ⊢
    aesop
  | join a Q pq _ _ _ =>
    simp only [Tbl.thDel, FMap.dom_erase, Finset.mem_union, Finset.mem_erase] at hx ⊢
    tauto
  | detach a Q e _ _ _ _ =>
    simp only [Tbl.thDel, FMap.dom_erase, Finset.mem_union, Finset.mem_erase] at hx ⊢
    tauto
  | newlock ℓ R pR _ _ _ _ _ =>
    simp only [Tbl.lkIns, FMap.dom_insert, Lbl.made, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢
    tauto
  | acquire ℓ cl r _ _ hT _ _ =>
    have := FMap.mem_dom_of_eq_some hT
    simp only [Tbl.lkIns, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at hx ⊢
    aesop
  | release ℓ cl pR _ _ hT _ _ _ =>
    have := FMap.mem_dom_of_eq_some hT
    simp only [Tbl.lkIns, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at hx ⊢
    aesop
  | destroy ℓ R r _ _ _ =>
    simp only [Tbl.lkDel, FMap.dom_erase, Finset.mem_union, Finset.mem_erase] at hx ⊢
    tauto

theorem proof_fwdk_keys_of
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {a b c d e f h A : Finset 𝔸} (h0 : Disjoint (a ∪ b ∪ c ∪ d ∪ e ∪ f ∪ h) A) :
    Disjoint (a ∪ b ∪ c ∪ d) A :=
  h0.mono_left (Finset.subset_union_left.trans (Finset.subset_union_left.trans
    Finset.subset_union_left))

theorem proof_fwdk_keyFree {a b c d a' b' c' d' e f h A B : Finset 𝔸}
    (hK : a' ∪ b' ∪ c' ∪ d' ⊆ a ∪ b ∪ c ∪ d ∪ B)
    (h0 : Disjoint (a ∪ b ∪ c ∪ d ∪ e ∪ f ∪ h) A) (hB : Disjoint B A) :
    Disjoint (a' ∪ b' ∪ c' ∪ d' ∪ e ∪ f ∪ h) A := by
  have h1 : Disjoint (a' ∪ b' ∪ c' ∪ d') A :=
    Disjoint.mono_left hK (Finset.disjoint_union_left.2 ⟨proof_fwdk_keys_of h0, hB⟩)
  simp only [Finset.disjoint_union_left] at h0 h1 ⊢
  tauto

theorem proof_fwdk_slotFree_env {σ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {A : Finset 𝔸}
    (h : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) A) (h' : Disjoint (tkn g') A) :
    ∀ i ∈ σ.slots, Disjoint (tkn (σ.part g' i)) A := by
  intro i hi
  by_cases hie : i = .env
  · subst hie; exact h'
  · rw [Cfg.part_env (g := g), Function.update_of_ne hie]
    exact h i hi

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

private theorem keys_fin
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {P O L H P' O' L' H' B : Finset 𝔸} (hp : P' ⊆ P ∪ B)
    (ho : O' ⊆ P ∪ O ∪ B) (hlh : L' ∪ H' ⊆ L ∪ H ∪ B) :
    P' ∪ O' ∪ L' ∪ H' ⊆ P ∪ O ∪ L ∪ H ∪ B := by
  intro a ha
  have hp := @hp a
  have ho := @ho a
  have hlh := @hlh a
  simp only [Finset.mem_union] at ha hp ho hlh ⊢
  tauto

private theorem made_sub_tbl {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {B : Finset 𝔸} (h : TAct sem T p l T' p') (hB : l.made ⊆ B) :
    T'.lk.dom ∪ T'.th.dom ⊆ T.lk.dom ∪ T.th.dom ∪ B :=
  (proof_fwd_tact_dom h).trans (Finset.union_subset_union subset_rfl hB)

theorem proof_fwd_step_keys
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') :
    σ'.pool.dom ∪ σ'.out.dom ∪ σ'.lk.dom ∪ σ'.th.dom ⊆
      σ.pool.dom ∪ σ.out.dom ∪ σ.lk.dom ∪ σ.th.dom ∪ B := by
  have ins : ∀ {β : Type u} (m : FMap 𝔸 β) (t : 𝔸) (v : β), t ∈ m.dom → (m.insert t v).dom ⊆ m.dom ∪ B :=
    fun m t v ht => by
      rw [FMap.dom_insert, Finset.insert_eq_of_mem ht]; exact Finset.subset_union_left
  have era : ∀ {β : Type u} (m : FMap 𝔸 β) (t : 𝔸), (m.erase t).dom ⊆ m.dom ∪ B :=
    fun m t => by rw [FMap.dom_erase]; exact (Finset.erase_subset _ _).trans Finset.subset_union_left
  have outR : σ.out.dom ⊆ σ.pool.dom ∪ σ.out.dom ∪ B :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have tbl0 : σ.lk.dom ∪ σ.th.dom ⊆ σ.lk.dom ∪ σ.th.dom ∪ B := Finset.subset_union_left
  cases h with
  | base ht _ _ _ _ =>
    exact keys_fin (ins _ _ _ (FMap.mem_dom_of_eq_some ht)) outR tbl0
  | @fork P Q κ p pc pp pp' z b T' ht _ _ _ _ _ hact _ _ =>
    have htm := FMap.mem_dom_of_eq_some ht
    refine keys_fin ?_ outR (made_sub_tbl hact subset_rfl)
    show ((σ.pool.insert b _).insert t _).dom ⊆ σ.pool.dom ∪ {b}
    rw [FMap.dom_insert, FMap.dom_insert]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | hx
    · exact Or.inl htm
    · exact Or.inr rfl
    · exact Or.inl hx
  | stop ht _ hth _ =>
    have := FMap.mem_dom_of_eq_some hth
    refine keys_fin (era _ _) outR ?_
    show (σ.lk.dom ∪ (σ.th.insert t _).dom) ⊆ _
    rw [FMap.dom_insert, Finset.insert_eq_of_mem this]
    exact tbl0
  | stopRest ht _ _ _ _ =>
    exact keys_fin (era _ _) outR tbl0
  | ret ht =>
    have htm := FMap.mem_dom_of_eq_some ht
    refine keys_fin (era _ _) ?_ tbl0
    show (σ.out.insert t _).dom ⊆ _
    rw [FMap.dom_insert]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_union] at hx ⊢
    rcases hx with rfl | hx
    · exact Or.inl (Or.inl htm)
    · exact Or.inl (Or.inr hx)
  | join ht hact | detach ht hact | acquire ht hact | release ht hact | destroy ht hact =>
    exact keys_fin (ins _ _ _ (FMap.mem_dom_of_eq_some ht)) outR
      (made_sub_tbl hact (Finset.empty_subset _))
  | newlock ht hact =>
    exact keys_fin (ins _ _ _ (FMap.mem_dom_of_eq_some ht)) outR (made_sub_tbl hact subset_rfl)

theorem proof_fwd_step_runs
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hF : FitsAt sem σ g z) :
    ∃ z', FitsAt sem σ' g z' ∧ z'.2.2.2.dom ⊆ z.2.2.2.dom ∪ B := by
  have H := h.fitsAt hF
  cases h with
  | @base k v κ p e z₀ B b w' h' ht he hpe hact hj' =>
    have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
    have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
    obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
    rw [Cfg.part_thr_of ht] at hpE
    obtain rfl := he.func hE
    obtain rfl := join_func hpe hpE
    refine ⟨((w', z₀.2) : Part 𝔸 W Fml), ⟨?_,
      ⟨hF.agree.hdls, hF.agree.cells, hF.agree.runs, hF.agree.stopped⟩, hF.good, ?_⟩,
      fun b hb => Finset.mem_union_left _ hb⟩
    · rw [Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts]
      exact BigJoin.replace hts he ⟨hj', hpe.2⟩
    · show Disjoint (σ.pool.insert t _).dom σ.out.dom
      rw [FMap.dom_insert, Finset.insert_eq_of_mem htm]
      exact hF.out
  | fork | newlock | stop | stopRest | ret | detach | release =>
    obtain ⟨z', hz', -, hr⟩ := H
    exact ⟨z', hz', hr⟩
  | join ht hact | acquire ht hact | destroy ht hact =>
    obtain ⟨z', hz', -, hzr⟩ := hact.fitsAt_thr_fst trivial hF ht _
    exact ⟨z', hz', fun b hb => Finset.mem_union_left _ (hzr ▸ hb)⟩

theorem proof_fwdk_tkn_agree
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml]
    {T : Tbl 𝔸 W Fml} {z : Part 𝔸 W Fml} (h : T.Agree z) :
    tkn z ⊆ T.lk.dom ∪ T.th.dom ∪ z.2.2.2.dom := by
  intro a ha
  simp only [tkn, Finset.mem_union] at ha ⊢
  rcases ha with (ha | ha) | ha
  · obtain ⟨v, hv⟩ := FMap.mem_dom_iff.1 ha
    rw [h.hdls a] at hv
    cases e : T.th.val a with
    | none => rw [e] at hv; cases hv
    | some _ => exact Or.inl (Or.inr (FMap.mem_dom_of_eq_some e))
  · obtain ⟨v, hv⟩ := FMap.mem_dom_iff.1 ha
    rw [h.cells a] at hv
    cases e : T.lk.val a with
    | none => rw [e] at hv; cases hv
    | some _ => exact Or.inl (Or.inl (FMap.mem_dom_of_eq_some e))
  · exact Or.inr ha

theorem proof_fwd_step_slotFree {σ σ' : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸} {B N A : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hF : FitsAt sem σ g z)
    (hk : Disjoint (σ.pool.dom ∪ σ.out.dom ∪ σ.lk.dom ∪ σ.th.dom) A)
    (hs : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) A) (hB : Disjoint B A) :
    ∀ i ∈ σ'.slots, Disjoint (tkn (σ'.part g i)) A := by
  obtain ⟨z', hz', hr⟩ := proof_fwd_step_runs h hF
  have hz : Disjoint (tkn z) A := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb e
    subst e
    have := proof_fwdk_bigJoin_sub (T := (tkn z).filter (· ∉ A)) hF.prod (fun i hi c hc =>
      Finset.mem_filter.2 ⟨tkn_mono (sub_of_slot hF.prod hi) hc,
        Finset.disjoint_left.1 (hs i hi) hc⟩) ha
    exact (Finset.mem_filter.1 this).2 hb
  have hkeys := proof_fwd_step_keys h
  intro i hi
  refine Finset.disjoint_of_subset_left ((tkn_mono (sub_of_slot hz'.prod hi)).trans
    (proof_fwdk_tkn_agree hz'.agree)) ?_
  refine Finset.disjoint_union_left.2 ⟨?_, ?_⟩
  · refine Disjoint.mono_left ?_ (Finset.disjoint_union_left.2 ⟨hk, hB⟩)
    intro a ha
    apply hkeys
    simp only [Finset.mem_union] at ha ⊢
    show ((a ∈ σ'.pool.dom ∨ a ∈ σ'.out.dom) ∨ a ∈ σ'.toTbl.lk.dom) ∨ a ∈ σ'.toTbl.th.dom
    tauto
  · refine Finset.disjoint_of_subset_left hr (Finset.disjoint_union_left.2 ⟨?_, hB⟩)
    refine Finset.disjoint_of_subset_left ?_ hz
    intro a ha
    simp only [tkn, Finset.mem_union]
    exact Or.inr ha

theorem proof_fwd_eact_dom {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T p l T' p') : T'.lk.dom ∪ T'.th.dom ⊆ T.lk.dom ∪ T.th.dom ∪ l.made := by
  cases h with
  | fork _ _ hact _ => exact proof_fwd_tact_dom hact
  | stop _ _ _ _ _ hact => exact proof_fwd_tact_dom hact
  | gone _ _ _ _ _ _ => exact Finset.subset_union_left
  | node _ hact => exact proof_fwd_tact_dom hact

theorem proof_fwd_adj_runs
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml]
    (l : SSA.Pool.Lbl 𝔸 W Fml) (z : Part 𝔸 W Fml) :
    (l.adj z).2.2.2.dom ⊆ z.2.2.2.dom ∪ l.made := by
  cases l with
  | fork a Q =>
    show (z.2.2.2.insert a ⟨Q⟩).dom ⊆ _
    rw [FMap.dom_insert]
    intro b hb
    simp only [Finset.mem_insert, Lbl.made, Finset.mem_union, Finset.mem_singleton] at hb ⊢
    tauto
  | stop a p =>
    show (z.2.2.2.erase a).dom ⊆ _
    rw [FMap.dom_erase]
    exact (Finset.erase_subset _ _).trans Finset.subset_union_left
  | _ => exact Finset.subset_union_left

theorem proof_fwd_move_keys
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hm : Move sem σ g l σ' g') :
    σ'.pool.dom ∪ σ'.out.dom ∪ σ'.lk.dom ∪ σ'.th.dom ⊆
      σ.pool.dom ∪ σ.out.dom ∪ σ.lk.dom ∪ σ.th.dom ∪ l.made := by
  cases hm with
  | quiet _ => exact Finset.subset_union_left
  | node hact _ =>
    have h1 := proof_fwd_eact_dom hact
    intro a ha
    have h1 := @h1 a
    unfold MvLbl.made
    simp only [Finset.mem_union, Cfg.withTbl] at ha h1 ⊢
    tauto
  | cont _ _ _ =>
    intro a ha
    unfold MvLbl.made
    simp only [Finset.mem_union, Finset.notMem_empty, or_false] at ha ⊢
    rcases ha with ((ha | ha) | ha) | ha
    · exact Or.inl (Or.inl (Or.inl ha))
    · have h1 : a ∈ (σ.out.erase _).dom := ha
      rw [FMap.dom_erase] at h1
      exact Or.inl (Or.inl (Or.inr (Finset.mem_of_mem_erase h1)))
    · exact Or.inl (Or.inr ha)
    · exact Or.inr ha

theorem proof_fwd_move_slotFree {σ σ' : Cfg 𝔸 S W Fml X} {g g' z : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} {A : Finset 𝔸}
    (hm : Move sem σ g l σ' g') (hF : FitsAt sem σ g z) (hF' : Fits sem σ' g')
    (hk : Disjoint (σ.pool.dom ∪ σ.out.dom ∪ σ.lk.dom ∪ σ.th.dom) A)
    (hs : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) A) (hB : Disjoint l.made A) :
    ∀ i ∈ σ'.slots, Disjoint (tkn (σ'.part g' i)) A := by
  obtain ⟨z', hz'⟩ := hF'
  have hr : z'.2.2.2.dom ⊆ z.2.2.2.dom ∪ l.made := by
    rw [hm.whole_runs hF hz'.prod]
    cases l with
    | node l₀ => exact proof_fwd_adj_runs l₀ z
    | quiet => exact Finset.subset_union_left
    | cont _ _ _ _ => exact Finset.subset_union_left
  have hz : Disjoint (tkn z) A := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb e
    subst e
    have := proof_fwdk_bigJoin_sub (T := (tkn z).filter (· ∉ A)) hF.prod (fun i hi c hc =>
      Finset.mem_filter.2 ⟨tkn_mono (sub_of_slot hF.prod hi) hc,
        Finset.disjoint_left.1 (hs i hi) hc⟩) ha
    exact (Finset.mem_filter.1 this).2 hb
  have hkeys := proof_fwd_move_keys hm
  intro i hi
  refine Finset.disjoint_of_subset_left ((tkn_mono (sub_of_slot hz'.prod hi)).trans
    (proof_fwdk_tkn_agree hz'.agree)) ?_
  refine Finset.disjoint_union_left.2 ⟨?_, ?_⟩
  · refine Disjoint.mono_left ?_ (Finset.disjoint_union_left.2 ⟨hk, hB⟩)
    intro a ha
    apply hkeys
    simp only [Finset.mem_union] at ha ⊢
    show ((a ∈ σ'.pool.dom ∨ a ∈ σ'.out.dom) ∨ a ∈ σ'.toTbl.lk.dom) ∨ a ∈ σ'.toTbl.th.dom
    tauto
  · refine Finset.disjoint_of_subset_left hr (Finset.disjoint_union_left.2 ⟨?_, hB⟩)
    refine Finset.disjoint_of_subset_left ?_ hz
    intro a ha
    simp only [tkn, Finset.mem_union]
    exact Or.inr ha

theorem proof_fwd_bstep_keys
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ t B N l σ') (hm : l.made = ∅) :
    σ'.pool.dom ∪ σ'.out.dom ⊆ σ.pool.dom ∪ σ.out.dom := by
  have ins : ∀ {β : Type u} (m : FMap 𝔸 β) (t : 𝔸) (v : β), t ∈ m.dom → (m.insert t v).dom ⊆ m.dom :=
    fun m t v ht => by rw [FMap.dom_insert, Finset.insert_eq_of_mem ht]
  have era : ∀ {β : Type u} (m : FMap 𝔸 β) (t : 𝔸), (m.erase t).dom ⊆ m.dom :=
    fun m t => by rw [FMap.dom_erase]; exact Finset.erase_subset _ _
  cases h with
  | base ht _ _ _ _ _ _ =>
    exact Finset.union_subset_union (ins _ _ _ (FMap.mem_dom_of_eq_some ht)) subset_rfl
  | fork => unfold MvLbl.made Lbl.made at hm; simp at hm
  | stop ht _ _ => exact Finset.union_subset_union (era _ _) subset_rfl
  | stopRest ht _ _ _ => exact Finset.union_subset_union (era _ _) subset_rfl
  | ret ht =>
    have htm := FMap.mem_dom_of_eq_some ht
    intro a ha
    simp only [Cfg.putOut, Cfg.dropThr, FMap.dom_erase, FMap.dom_insert, Finset.mem_union,
      Finset.mem_erase, Finset.mem_insert] at ha ⊢
    rcases ha with ha | rfl | ha
    · exact Or.inl ha.2
    · exact Or.inl htm
    · exact Or.inr ha
  | node ht _ _ =>
    exact Finset.union_subset_union (ins _ _ _ (FMap.mem_dom_of_eq_some ht)) subset_rfl

theorem proof_fwdk_keyFree' {a b c d a' b' c' d' e f e' f' h A B : Finset 𝔸}
    (hK : a' ∪ b' ∪ c' ∪ d' ⊆ a ∪ b ∪ c ∪ d ∪ B) (he : e' ∪ f' ⊆ e ∪ f)
    (h0 : Disjoint (a ∪ b ∪ c ∪ d ∪ e ∪ f ∪ h) A) (hB : Disjoint B A) :
    Disjoint (a' ∪ b' ∪ c' ∪ d' ∪ e' ∪ f' ∪ h) A := by
  have h1 : Disjoint (a' ∪ b' ∪ c' ∪ d') A :=
    Disjoint.mono_left hK (Finset.disjoint_union_left.2 ⟨proof_fwdk_keys_of h0, hB⟩)
  have h2 : Disjoint (e ∪ f) A := h0.mono_left (fun x hx => by
    simp only [Finset.mem_union] at hx ⊢; tauto)
  have h3 : Disjoint (e' ∪ f') A := Disjoint.mono_left he h2
  simp only [Finset.disjoint_union_left] at h0 h1 h3 ⊢
  tauto

theorem proof_fwd_step_pool
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') :
    σ'.pool.dom ∪ σ'.out.dom ⊆ σ.pool.dom ∪ σ.out.dom ∪ B := by
  have ins : ∀ {β : Type u} (m : FMap 𝔸 β) (t : 𝔸) (v : β), t ∈ m.dom → (m.insert t v).dom ⊆ m.dom :=
    fun m t v ht => by rw [FMap.dom_insert, Finset.insert_eq_of_mem ht]
  have era : ∀ {β : Type u} (m : FMap 𝔸 β) (t : 𝔸), (m.erase t).dom ⊆ m.dom :=
    fun m t => by rw [FMap.dom_erase]; exact Finset.erase_subset _ _
  have fin : ∀ {P O P' O' : Finset 𝔸}, P' ⊆ P → O' ⊆ O → P' ∪ O' ⊆ P ∪ O ∪ B :=
    fun h1 h2 => (Finset.union_subset_union h1 h2).trans Finset.subset_union_left
  cases h with
  | base ht _ _ _ _ => exact fin (ins _ _ _ (FMap.mem_dom_of_eq_some ht)) subset_rfl
  | @fork P Q κ p pc pp pp' z b T' ht _ _ _ _ _ hact _ _ =>
    have htm := FMap.mem_dom_of_eq_some ht
    intro a ha
    simp only [Cfg.setTok, Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_insert,
      Finset.mem_union, Finset.mem_singleton] at ha ⊢
    rcases ha with (rfl | rfl | ha) | ha
    · exact Or.inl (Or.inl htm)
    · exact Or.inr rfl
    · exact Or.inl (Or.inl ha)
    · exact Or.inl (Or.inr ha)
  | stop ht _ _ _ => exact fin (era _ _) subset_rfl
  | stopRest ht _ _ _ _ => exact fin (era _ _) subset_rfl
  | ret ht =>
    have htm := FMap.mem_dom_of_eq_some ht
    intro a ha
    simp only [Cfg.putOut, Cfg.dropThr, FMap.dom_erase, FMap.dom_insert, Finset.mem_union,
      Finset.mem_erase, Finset.mem_insert] at ha ⊢
    rcases ha with ha | rfl | ha
    · exact Or.inl (Or.inl ha.2)
    · exact Or.inl (Or.inl htm)
    · exact Or.inl (Or.inr ha)
  | join ht _ | detach ht _ | newlock ht _ | acquire ht _ | release ht _ | destroy ht _ =>
    exact fin (ins _ _ _ (FMap.mem_dom_of_eq_some ht)) subset_rfl

variable [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]

theorem FwdAt.proof_free_known {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) : x.env.free ⊆ l.1 := by
  have hK := hat.knownL
  rw [hat.st] at hK
  have hx : Supports (↑l.1 : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hK.state
  exact (LibSt.supports_iff.1 (LzSt.supports_iff.1 hx).2.2.1).2.2.2.1

theorem FwdAt.proof_privTk_fresh {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) {B : Finset 𝔸} (hB : Disjoint B l.1) :
    Disjoint (tkn ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) (x.priv ∪ B) := by
  have hK := hat.knownL
  rw [hat.st] at hK
  have hx : Supports (↑l.1 : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hK.state
  have he : Supports (↑l.1 : Set 𝔸) x.env := (LzSt.supports_iff.1 hx).2.2.1
  have hp : Supports (↑l.1 : Set 𝔸) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) := fun π hπ => by
    rw [← lib_part_smul, he π hπ]
  refine Finset.disjoint_union_right.2 ⟨hat.privTk, ?_⟩
  exact (hB.symm.mono_left (tkn_subset_of_supports hp))

end SSA.V086d6bf5.SC.Pool
