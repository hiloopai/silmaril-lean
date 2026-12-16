module

public import Silmaril.SSA.RARawTriples.Defs

/-!
New whole-tree simulation for Neel Krishnaswami's heap and raw RA machines.
The bisimulation and fresh-history argument adapt his `Tree.smul_mapSig`
and `raW_triple_alloc` to a fixed thread and an actual step representative.
-/

public section

namespace Silmaril.Proofs.SSA.RARawTriples

open _root_.SSA Nom RA SepAlg Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
variable {τ : A} {r : Bool} {h : Heap A} {w : WStore A (Val A)}

omit [Infinite A] in
theorem smul_lower (π : FinPerm A) (τ : A) (c : Tree (heapSig A).R X) :
    π • lower τ c = lower (π τ) (π • c) := by
  unfold lower
  refine Tree.eq_of_bisim (fun u u' => ∃ c : Tree (heapSig A).R X,
    u = π • Tree.mapSig (action τ) (reply τ) c ∧
    u' = Tree.mapSig (action (π τ)) (reply (π τ)) (π • c)) ?_ ⟨c, rfl, rfl⟩
  rintro u u' ⟨c, rfl, rfl⟩
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k, a⟩, κ, rfl⟩
  · exact Or.inr (Or.inl ⟨by rw [Tree.mapSig_bot, Tree.smul_bot],
      by rw [Tree.smul_bot, Tree.mapSig_bot]⟩)
  · exact Or.inl (by rw [Tree.mapSig_ret, Tree.smul_ret, Tree.smul_ret, Tree.mapSig_ret])
  · rw [Tree.mapSig_node, Tree.smul_node, Tree.smul_node, Tree.mapSig_node]
    cases k <;> exact Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, rfl, fun b => ⟨_, rfl, rfl⟩⟩))

omit [Infinite A] in
theorem represents_false : Represents false τ h w ↔ w ∈ scA τ h.val := by
  constructor
  · rintro ⟨σ, hs, hr⟩
    have : σ = h.val := funext fun x => (hr x).resolve_right fun hn => by cases hn.1
    rwa [this] at hs
  · exact fun hs => ⟨_, hs, fun _ => Or.inl rfl⟩

omit [Infinite A] in
theorem represents_smul (π : FinPerm A) (hr : Represents r τ h w) :
    Represents r (π τ) (π • h) (π • w) := by
  obtain ⟨σ, hs, hl⟩ := hr
  refine ⟨_, hs.smul π, fun x => ?_⟩
  rw [Heap.smul_val]
  rcases hl (π⁻¹ x) with he | ⟨ht, he, hv⟩
  · exact Or.inl (congrArg (π • ·) he)
  · exact Or.inr ⟨ht, by rw [he]; rfl, by rw [hv]; rfl⟩

omit [Infinite A] in
private theorem supports_result {Q : Set (X × Heap A)} {s : Finset A}
    (hQ : Supports (↑s : Set A) Q) :
    Supports (↑(insert τ s) : Set A)
      {p : X × WStore A (Val A) | ∃ h, (p.1, h) ∈ Q ∧ Represents r τ h p.2} := by
  refine supports_set fun π hf p ⟨h, hm, hr⟩ => ⟨π • h, ?_, ?_⟩
  · exact Supports.smul_mem hQ (fun a ha => hf a (Finset.mem_insert_of_mem ha)) hm
  · have := represents_smul π hr
    rwa [hf τ (Finset.mem_insert_self _ _)] at this

/-- The same bound names and the converted reply give a heap outcome. This is
on the part alone. The frame is removed using locality before applying it. -/
private def Matches (r : Bool) (τ : A) (a : (heapSig A).Act) (h : Heap A)
    (w : WStore A (Val A)) : Prop :=
  (raMachine A (Val A)).step (action τ a) w.val ≠ none ∧
  ∀ O B (b : (raSig A (Val A)).R (action τ a)) (w' : WStore A (Val A)),
    (raMachine A (Val A)).step (action τ a) w.val = some O →
    Res.mk B (b, w'.val) ∈ O → B ⊆ supp (b, w'.val) →
    Disjoint B (supp (action τ a)) → Disjoint B (supp w.val) → Disjoint B (supp h) →
    ∃ h' O', (heapMachine A).step a h = some O' ∧
      Res.mk B (reply τ a b, h') ∈ O' ∧ B ⊆ supp (reply τ a b, h') ∧ Represents r τ h' w'

omit [Infinite A] in
private theorem represents_set {σ : A → Option (Val A)} {x : A} {v : Val A}
    (hr : ∀ y, σ y = h.val y ∨ (r = true ∧ h.val y = none ∧ σ y = some (.num 0)))
    (hs : SC w.val τ (upd σ x (some v))) : Represents r τ (h.set x v) w := by
  refine ⟨_, hs, fun y => ?_⟩
  rw [Heap.set_val]
  by_cases hy : y = x
  · subst y
    exact Or.inl (by rw [upd_self, ite_eq_left rfl])
  · rw [ite_eq_right hy, upd_ne _ _ hy]
    exact hr y

private theorem matches_alloc {v : Val A} (hr : Represents r τ h w) :
    Matches r τ ⟨.alloc, v⟩ h w := by
  obtain ⟨σ, ⟨V, e, hτ, hall⟩, hc⟩ := hr
  refine ⟨RA.alloc_ne_none_iff.mpr ⟨V, e⟩, ?_⟩
  intro O B b w' hs hm hsub hda hdw hdh
  change A at b
  change (raMachine A (Val A)).step ⟨.alloc, (τ, v)⟩ w.val = some O at hs
  rw [RA.step_alloc] at hs
  obtain ⟨c, c', ec, ef, rfl, hb, hbv, hw'⟩ := newStep_mem
    (fun c c' π hf hc hπ => allocF_fix hf hc (smul_eq_of_fixes_supp (𝔸 := A) hπ))
    hs hm hsub hdw (hda.mono_right (supp_val_subset_alloc τ v))
  refine ⟨h.set b v, _, step_alloc v h, ⟨b, Finset.disjoint_singleton_left.mp hdh, hbv, rfl⟩,
    ?_, represents_set hc ?_⟩
  · change {b} ⊆ supp (b, h.set b v)
    rw [supp_prod, supp_name]
    exact Finset.subset_union_left
  obtain rfl : c = .view V := Option.some.inj (ec.symm.trans e)
  obtain rfl : Cell.hist (Hist.empty.add 0 (v, V)) = c' := Option.some.inj ef
  have hbτ : b ≠ τ := fun he => hb (he ▸ Store.mem_supp_of_val e)
  rw [hw']
  refine ⟨V, by rw [Store.put_val_ne _ _ hbτ.symm]; exact e,
    by rw [upd_ne _ _ hbτ.symm]; exact hτ, fun z hz => ?_⟩
  by_cases ez : z = b
  · right
    rw [ez, Store.put_val_self, upd_self, hasView_ts_zero e rfl hb]
    refine ⟨v, _, V, rfl, rfl, ⟨by rw [Hist.add_msg_self]; exact Option.some_ne_none _,
      fun t ht => ?_⟩, Hist.add_msg_self _ _ _⟩
    by_cases et : t = 0
    · exact Nat.le_of_eq et
    · rw [Hist.add_msg, ifn et] at ht
      exact (ht rfl).elim
  · rw [Store.put_val_ne _ _ ez, upd_ne _ _ ez]
    exact hall z hz

private theorem write_enabled {x : A} {v : Val A} {σ : A → Option (Val A)}
    (hs : SC w.val τ σ) (hx : σ x ≠ none) :
    (raMachine A (Val A)).step ⟨.write, (τ, x, v)⟩ w.val ≠ none := by
  obtain ⟨V, hv, hτ, hall⟩ := hs
  rcases hall x (fun e => hx (e ▸ hτ)) with ⟨h0, -⟩ | ⟨_, H, _, -, he, -⟩
  · exact (hx h0).elim
  · exact RA.write_ne_none_iff.mpr ⟨V, H, hv, he⟩

private theorem matches_action {a : (heapSig A).Act} (hr : Represents r τ h w)
    (ha : a.kind = .free → r = true) (h0 : (heapMachine A).step a h ≠ none) :
    Matches r τ a h w := by
  obtain ⟨σ, hs, hl⟩ := id hr
  have live (x : A) (hx : h.val x ≠ none) : σ x = h.val x :=
    (hl x).resolve_right fun he => hx he.2.1
  rcases a with ⟨k, arg⟩
  cases k with
  | read =>
    change A at arg
    obtain ⟨v, he⟩ := read_ne_none h0
    have hx : σ arg = some v := (live arg (by rw [he]; exact Option.some_ne_none _)).trans he
    constructor
    · obtain ⟨V, hv, hτ, hall⟩ := hs
      have hn : arg ≠ τ := fun e => by rw [e, hτ] at hx; cases hx
      rcases hall arg hn with ⟨h1, -⟩ | ⟨_, H, _, -, eH, -, hm⟩
      · rw [h1] at hx
        cases hx
      · exact RA.read_ne_none_iff.mpr ⟨V, H, V.ts arg, _, hv, eH, le_refl _, hm⟩
    · intro O B b w' hstep hm hsub _ _ _
      change (raMachine A (Val A)).step ⟨.read, (τ, arg)⟩ w.val = some O at hstep
      rw [RA.step_read] at hstep
      obtain ⟨rfl, hR⟩ := relStep_mem hstep hm hsub
      obtain ⟨hb, hs'⟩ := SC.read w.2 hs hR
      obtain rfl := Option.some.inj (hb.symm.trans hx)
      exact ⟨h, _, (_root_.SSA.step_read arg h).trans (by rw [he]; rfl), rfl, Finset.empty_subset _, σ, hs', hl⟩
  | write =>
    obtain ⟨x, v⟩ := arg
    have hd := write_ne_none h0
    have hx := (h.hdom x).1 hd
    refine ⟨write_enabled hs ((live x hx).symm ▸ hx), ?_⟩
    intro O B b w' hstep hm hsub _ _ _
    change (raMachine A (Val A)).step ⟨.write, (τ, x, v)⟩ w.val = some O at hstep
    rw [RA.step_write] at hstep
    obtain ⟨rfl, hR⟩ := relStep_mem hstep hm hsub
    exact ⟨h.set x v, _, (_root_.SSA.step_write x v h).trans (ite_eq_left hd), rfl, Finset.empty_subset _,
      represents_set hl (SC.write hs hR)⟩
  | alloc => exact matches_alloc hr
  | free =>
    change A at arg
    have hd := free_ne_none h0
    have hx := (h.hdom arg).1 hd
    refine ⟨write_enabled hs ((live arg hx).symm ▸ hx), ?_⟩
    intro O B b w' hstep hm hsub _ _ _
    change (raMachine A (Val A)).step ⟨.write, (τ, arg, .num 0)⟩ w.val = some O at hstep
    rw [RA.step_write] at hstep
    obtain ⟨rfl, hR⟩ := relStep_mem hstep hm hsub
    refine ⟨h.erase arg, _, (step_free _ _).trans (ite_eq_left hd), rfl, Finset.empty_subset _,
      _, SC.write hs hR, fun y => ?_⟩
    rw [Heap.erase_val]
    by_cases hy : y = arg
    · subst y
      exact Or.inr ⟨ha rfl, ite_eq_left rfl, upd_self _ _ _⟩
    · rw [ite_eq_right hy, upd_ne _ _ hy]
      exact hl y
  | ch =>
    refine ⟨Option.some_ne_none _, ?_⟩
    intro O B b w' hstep hm hsub _ _ _
    change (raMachine A (Val A)).step ⟨.ch, ()⟩ w.val = some O at hstep
    rw [RA.step_ch] at hstep
    obtain rfl := Option.some.inj hstep
    have hsame : w' = w ∧ B = ∅ := by
      rcases hm with he | he <;>
        obtain ⟨ep, eb⟩ := res_eq_empty he hsub <;> exact ⟨Subtype.ext (Prod.mk.inj ep).2, eb⟩
    obtain ⟨rfl, rfl⟩ := hsame
    refine ⟨h, _, step_ch _ _, ?_, Finset.empty_subset _, hr⟩
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl

open Machine

private theorem lower_safe {D : Finset A} {c : Tree (heapSig A).R X} {Q : Set (X × Heap A)}
    (hs : (heapMachine A).Safe {emp} D c h (fun _ => Q))
    (ha : Acts (fun a : (heapSig A).Act => a.kind = .free → r = true) c)
    (hτ : τ ∈ D) (hh : supp h ⊆ D) (hr : Represents r τ h w) :
    (raW A (Val A)).Safe {emp} D (lower τ c) w
      (fun _ => {p | ∃ h, (p.1, h) ∈ Q ∧ Represents r τ h p.2}) := by
  refine ⟨fun E u w => ∃ c h, u = lower τ c ∧
    (heapMachine A).Safe {emp} E c h (fun _ => Q) ∧
    Acts (fun a : (heapSig A).Act => a.kind = .free → r = true) c ∧ τ ∈ E ∧ supp h ⊆ E ∧ Represents r τ h w,
    ⟨c, h, rfl, hs, ha, hτ, hh, hr⟩, ?_⟩
  rintro E _ y ⟨t, k, rfl, safe, acts, ht, hk, rep⟩
  refine ⟨fun π hf => by rw [smul_lower, hf τ ht, safe.supports π hf], ?_, ?_⟩
  · intro x he
    rcases Tree.cases t with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [lower, Tree.mapSig_bot] at he
      exact (Tree.bot_ne_ret _ he).elim
    · rw [lower, Tree.mapSig_ret] at he
      obtain rfl := Tree.ret_inj he
      exact ⟨k, safe.ret_mem, rep⟩
    · rw [lower, Tree.mapSig_node] at he
      exact (Tree.ret_ne_node _ _ _ he.symm).elim
  rintro _ yg g z rfl hj hg
  obtain rfl := join_func (join_emp y) hj
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [lower, Tree.mapSig_bot]
    exact ⟨fun a κ he => (Tree.bot_ne_node a κ he).elim,
      fun _ _ _ _ ⟨a, κ, _, _, he, _⟩ => (Tree.bot_ne_node a κ he).elim⟩
  · rw [lower, Tree.mapSig_ret]
    exact ⟨fun a κ he => (Tree.ret_ne_node x a κ he).elim,
      fun _ _ _ _ ⟨a, κ, _, _, he, _⟩ => (Tree.ret_ne_node x a κ he).elim⟩
  obtain ⟨hnf, hnext⟩ := safe.unfold.2.2 emp k emp k rfl (join_emp _) (join_emp _)
  obtain ⟨h0, sim⟩ := matches_action rep acts.node.1 (hnf a κ rfl)
  have nf : (raW A (Val A)).step (action τ a) y ≠ none := sub_step_ne_none.mpr h0
  have loc := (raW_localAct (action τ a)).persAct
  rw [lower, Tree.mapSig_node]
  refine ⟨fun b κ' he => by rw [← Tree.node_act_inj he]; exact loc.safe nf hg, ?_⟩
  intro B N t' z' step hd
  have hBN := step.subset
  have hstep := step.step
  obtain ⟨b, κ', O, v, he, heO, hm, hsub, ⟨s, hsup, hds⟩, hdz, -⟩ := step
  obtain rfl := Tree.node_act_inj he
  have hda := hds.mono_right (supp_subset (Tree.supports_node_act hsup))
  obtain ⟨y', hj'⟩ := loc.frame nf hg heO hm hsub hda hdz
  have alone := loc.step_move WStore.w1 nf hg hstep hj' (join_emp y) (join_emp y')
    (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)
  obtain ⟨a', κ'', O', b', he', heO', hm', hsub', -, hdy, rfl⟩ := alone
  obtain rfl := Tree.node_act_inj he'
  obtain rfl := Tree.node_inj he'
  obtain ⟨O₀, he₀, rfl⟩ := sub_step_eq heO'
  obtain ⟨k', Ok, hek, hmk, hsk, rep'⟩ := sim _ _ _ y' he₀ (mem_subSet.mp hm')
    (by rw [← (wfInv A (Val A)).supp_pair]; exact hsub') hda
    (by rw [← (wfInv A (Val A)).supp_val]; exact hdy) (hd.mono_right hk)
  let v' := reply τ a b'
  have st : (heapMachine A).StepN (Tree.node a κ) k B (supp (v', k')) (κ v') k' :=
    ⟨a, κ, Ok, v', rfl, hek, hmk, hsk, ⟨E, safe.supports, hd⟩, hd.mono_right hk, rfl, rfl⟩
  obtain ⟨k₁, _, k₂, rfl, h₁, h₂, hs'⟩ := hnext _ _ _ _ st hd
  have ek : k₁ = k' := (join_func (join_emp _) h₁).trans (join_func (join_emp _) h₂)
  subst k₁
  have hE : E ⊆ E ∪ supp z ∪ N := Finset.subset_union_left.trans Finset.subset_union_left
  have hN : supp (v', k') ⊆ E ∪ supp z ∪ N :=
    (st.names_subset heap_noInvent safe.supports).trans
      (Finset.union_subset (Finset.union_subset hE (hk.trans hE))
        (hBN.trans Finset.subset_union_right))
  refine ⟨y', emp, y', rfl, join_emp _, hj', κ v', k', rfl,
    hs'.mono monotone_const (Finset.union_subset (Finset.union_subset hE (hk.trans hE)) hN),
    acts.node.2 v', hE ht, ?_, rep'⟩
  rw [supp_prod] at hN
  exact Finset.subset_union_right.trans hN

private theorem transport {c : Tree (heapSig A).R X} {P : Set (Heap A)} {Q : Set (X × Heap A)}
    {s t : Finset A} (hc : Supports (↑s : Set A) c) (hq : Supports (↑t : Set A) Q)
    (ha : Acts (fun a : (heapSig A).Act => a.kind = .free → r = true) c)
    (tr : (heapMachine A).Triple c P Q) :
    (raW A (Val A)).Thread (fun _ => True) (lower τ c) (pre τ P)
      {p | ∃ h, (p.1, h) ∈ Q ∧ Represents r τ h p.2} := by
  have hpost := supports_result (r := r) (τ := τ) hq
  refine ⟨⟨fun _ => True, trivial, fun _ _ _ _ _ => ⟨trivial, fun _ => trivial⟩⟩,
    Safe.triple₀ raW_equivariant hpost ?_, ⟨insert τ s, ?_⟩, ⟨_, hpost⟩⟩
  · rintro w ⟨h, hp, hr⟩
    let D := insert τ (s ∪ t ∪ supp h)
    have hsD : s ⊆ D := fun _ hn => by simp [D, hn]
    have htD : t ⊆ D := fun _ hn => by simp [D, hn]
    have hhD : supp h ⊆ D := fun _ hn => by simp [D, hn]
    refine ⟨D, lower_safe ?_ ha (Finset.mem_insert_self _ _) hhD ⟨_, hr, fun _ => Or.inl rfl⟩⟩
    exact tr.safe Heap.w1 (fun a _ => (heap_localAct a).persAct) ha hq
      (supports_mono hsD hc) htD hp
  · intro π hf
    rw [smul_lower, hf τ (Finset.mem_insert_self _ _),
      hc π (fun a ha => hf a (Finset.mem_insert_of_mem ha))]

theorem heap_thread (τ : A) {c : Tree (heapSig A).R X} {P : Set (Heap A)}
    {Q : Set (X × Heap A)} {s t : Finset A} (hc : Supports (↑s : Set A) c)
    (hq : Supports (↑t : Set A) Q) (tr : (heapMachine A).Triple c P Q) :
    (raW A (Val A)).Thread (fun _ => True) (lower τ c) (pre τ P) (retiredPost τ Q) :=
  transport hc hq ⟨fun _ => True, trivial, fun _ _ _ _ _ => ⟨fun _ => rfl, fun _ => trivial⟩⟩ tr

theorem heap_thread_exact (τ : A) {c : Tree (heapSig A).R X} {P : Set (Heap A)}
    {Q : Set (X × Heap A)} {s t : Finset A} (hc : Supports (↑s : Set A) c)
    (hq : Supports (↑t : Set A) Q) (ha : Acts (fun a : (heapSig A).Act => a.kind ≠ .free) c)
    (tr : (heapMachine A).Triple c P Q) :
    (raW A (Val A)).Thread (fun _ => True) (lower τ c) (pre τ P) (post τ Q) := by
  have ht := transport (τ := τ) (r := false) hc hq (ha.mono fun _ h e => (h e).elim) tr
  simpa only [represents_false, post] using ht

/-! An exit of a triple witnesses a finite support for its postcondition.
Consequently the single-tree transport needs no support premise on the post. -/

private theorem transport_triple {c : Tree (heapSig A).R X} {P : Set (Heap A)}
    {Q : Set (X × Heap A)} {s : Finset A} (hc : Supports (↑s : Set A) c)
    (ha : Acts (fun a : (heapSig A).Act => a.kind = .free → r = true) c)
    (tr : (heapMachine A).Triple c P Q) :
    (raW A (Val A)).Triple (lower τ c) (pre τ P)
      {p | ∃ h, (p.1, h) ∈ Q ∧ Represents r τ h p.2} := by
  by_cases hs : ∃ t : Finset A, Supports (↑t : Set A) Q
  · obtain ⟨t, ht⟩ := hs
    exact (transport hc ht ha tr).triple
  have tr₀ : (heapMachine A).Triple c P ∅ := by
    intro h hh g z hj
    obtain ⟨hn, he⟩ := tr h hh g z hj
    refine ⟨hn, fun B x z' hx => ?_⟩
    obtain ⟨_, _, _, _, -, -, ⟨t, ht, -⟩, -⟩ := he B x z' hx
    exact (hs ⟨t, ht⟩).elim
  have hq : Supports (↑(∅ : Finset A) : Set A) (∅ : Set (X × Heap A)) :=
    supports_set fun _ _ _ h => h.elim
  intro w hw g z hj
  obtain ⟨hn, he⟩ := (transport hc hq ha tr₀).triple w hw g z hj
  refine ⟨hn, fun B x z' hx => ?_⟩
  obtain ⟨_, _, _, _, -, -, -, -, _, hfalse, -⟩ := he B x z' hx
  exact hfalse.elim

theorem heap_triple (τ : A) {c : Tree (heapSig A).R X} {P : Set (Heap A)}
    {Q : Set (X × Heap A)} {s : Finset A} (hc : Supports (↑s : Set A) c)
    (tr : (heapMachine A).Triple c P Q) :
    (raW A (Val A)).Triple (lower τ c) (pre τ P) (retiredPost τ Q) :=
  transport_triple hc ⟨fun _ => True, trivial, fun _ _ _ _ _ => ⟨fun _ => rfl, fun _ => trivial⟩⟩ tr

private abbrev NoFree (c : Tree (heapSig A).R X) : Prop :=
  Acts (fun a : (heapSig A).Act => a.kind ≠ .free) c

omit [Infinite A] in
private theorem noFree_smul (π : FinPerm A) {c : Tree (heapSig A).R X} (hc : NoFree c) :
    NoFree (π • c) := by
  refine ⟨fun c => NoFree (π⁻¹ • c), by simpa only [inv_smul_smul] using hc, ?_⟩
  rintro _ a κ ht rfl
  rw [Tree.smul_node] at ht
  refine ⟨ht.node.1, fun b => ?_⟩
  have he := ht.node.2 (π⁻¹ • b)
  simpa only [inv_inv, smul_inv_smul] using he

omit [DecidableEq A] [Infinite A] in
private theorem action_inj {a b : (heapSig A).Act} (ha : a.kind ≠ .free) (hb : b.kind ≠ .free)
    (he : action τ a = action τ b) : a = b := by
  obtain ⟨k, u⟩ := a
  obtain ⟨j, v⟩ := b
  cases k <;> cases j <;> first
    | exact (ha rfl).elim
    | exact (hb rfl).elim
    | solve | cases (ActSig.Act.mk.inj he).1
    | have hp : u = v := (Prod.mk.inj (eq_of_heq (ActSig.Act.mk.inj he).2)).2
      rw [hp]
    | cases u; cases v; rfl

omit [DecidableEq A] [Infinite A] [Nominal A X] in
/-- Restrict the bisimulation of `Tree.mapSig_injective` to the injective fragment. -/
private theorem lower_inj {c d : Tree (heapSig A).R X} (hc : NoFree c) (hd : NoFree d)
    (he : lower τ c = lower τ d) : c = d := by
  refine Tree.eq_of_bisim (fun c d => NoFree c ∧ NoFree d ∧ lower τ c = lower τ d) ?_ ⟨hc, hd, he⟩
  rintro c d ⟨hc, hd, he⟩
  unfold lower at he
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [Tree.mapSig_bot] at he
    exact .inl (Tree.mapSig_eq_bot_iff.mp he.symm).symm
  · rw [Tree.mapSig_ret] at he
    exact .inl (Tree.mapSig_eq_ret_iff.mp he.symm).symm
  rcases Tree.cases d with rfl | ⟨x, rfl⟩ | ⟨b, κ', rfl⟩
  · rw [Tree.mapSig_bot] at he
    exact .inl (Tree.mapSig_eq_bot_iff.mp he)
  · rw [Tree.mapSig_ret] at he
    exact .inl (Tree.mapSig_eq_ret_iff.mp he)
  rw [Tree.mapSig_node, Tree.mapSig_node] at he
  obtain rfl := action_inj hc.node.1 hd.node.1 (Tree.node_act_inj he)
  refine .inr (.inr (.inr ⟨a, κ, κ', rfl, rfl, fun b => ⟨hc.node.2 b, hd.node.2 b, ?_⟩⟩))
  simpa only [lower, Equiv.apply_symm_apply] using congrFun (Tree.node_inj he) ((reply τ a).symm b)

theorem heap_triple_exact (τ : A) {c : Tree (heapSig A).R X} {P : Set (Heap A)}
    {Q : Set (X × Heap A)} (ha : Acts (fun a : (heapSig A).Act => a.kind ≠ .free) c)
    (tr : (heapMachine A).Triple c P Q) :
    (raW A (Val A)).Triple (lower τ c) (pre τ P) (post τ Q) := by
  by_cases hs : ∃ s : Finset A, Supports (↑s : Set A) (lower τ c)
  · obtain ⟨s, hs⟩ := hs
    have hc : Supports (↑(insert τ s) : Set A) c := by
      intro π hf
      apply lower_inj (τ := τ) (noFree_smul π ha) ha
      have he := hs π (fun a hn => hf a (Finset.mem_insert_of_mem hn))
      rwa [smul_lower, hf τ (Finset.mem_insert_self _ _)] at he
    have ht := transport_triple (τ := τ) (r := false) hc (ha.mono fun _ h e => (h e).elim) tr
    simpa only [represents_false, post] using ht
  rintro w ⟨h, hp, hw⟩ g z hj
  have hn : ∀ B t y, ¬ (raW A (Val A)).Step (lower τ c) z B t y := by
    intro B t y st
    obtain ⟨s, hs', -⟩ := st.avoids
    exact hs ⟨s, hs'⟩
  constructor
  · rintro ⟨t, y, b, κ', hr, he, hf⟩
    obtain ⟨rfl, rfl⟩ := (raW A (Val A)).reaches_eq_of_no_step hn hr
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [lower, Tree.mapSig_bot] at he
      exact Tree.bot_ne_node _ _ he
    · rw [lower, Tree.mapSig_ret] at he
      exact Tree.ret_ne_node _ _ _ he
    rw [lower, Tree.mapSig_node] at he
    obtain rfl := Tree.node_act_inj he
    have h0 : (heapMachine A).step a h ≠ none := fun e =>
      (tr h hp emp h (join_emp h)).1 ⟨_, _, a, κ, .refl _ _, rfl, e⟩
    have hm := matches_action (represents_false.mpr hw) (fun e => (ha.node.1 e).elim) h0
    exact (raW_localAct _).safe (sub_step_ne_none.mpr hm.1) hj hf
  · intro B x y hx
    generalize he : lower τ c = t at hx
    cases hx with
    | ret =>
      rw [he] at hs
      exact (hs ⟨supp x, fun π hf => by rw [Tree.smul_ret, supp_supports x π hf]⟩).elim
    | step st _ => exact (hn _ _ _ (he.symm ▸ st)).elim

end Silmaril.Proofs.SSA.RARawTriples
