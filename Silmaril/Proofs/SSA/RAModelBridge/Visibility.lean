module

public import Silmaril.Proofs.SSA.RAModelBridge.Projection

public section

/-! Ownership forces currency at the issuing thread, including inside critical sections. -/
namespace SSA.RAModelBridge.Proofs
open Nom SepAlg Pool
open scoped Pointwise ProdAlg
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
variable {s s' : Parts A X} {m m' : Memory A} {root t x : A} {D K B N : Finset A}
variable {g p e : Part A (Heap A) (Std.Fml A)} {c : (Std.thr A).Tr X}

theorem target_owned {a : (Sig A).Act} {h : Heap A}
    (hnf : (Std.model A).Mt.step a h ≠ none) (ht : target a = some x) : x ∈ h.dom := by
  obtain ⟨k, v⟩ := a
  cases k with
  | inr _ => cases ht
  | inl k =>
    cases k with
    | read =>
      change A at v
      obtain rfl : v = x := Option.some.inj ht
      obtain ⟨_, e⟩ := Std.read_ne_none (fun h0 => hnf ((Std.mt_step .read v h).trans h0))
      exact Heap.mem_dom_of_eq_some e
    | write =>
      obtain ⟨l, b⟩ : A × Val A := v
      obtain rfl : l = x := Option.some.inj ht
      exact Std.write_ne_none (fun h0 => hnf ((Std.mt_step .write (l, b) h).trans h0))
    | free =>
      change A at v
      obtain rfl : v = x := Option.some.inj ht
      exact Std.free_ne_none (fun h0 => hnf ((Std.mt_step .free v h).trans h0))
    | ch | alloc => cases ht

theorem certified_current {d : Config A X} (h : Certified root d) : Current root d.pool d.mem := by
  obtain ⟨_, s, g, D, hr, hv, _⟩ := h
  intro i k arg κ x hn hx _
  obtain ⟨arg', κ', p, hp, he, _⟩ := hr.corr.node hn (fun h => nomatch h)
  obtain rfl : arg = arg' := he.symm
  have safe := (hr.safe _ _ _ hp).unfold.base k arg κ' rfl emp p.1 (join_emp _)
  have see := hv (.thr (tid root i)) _ rfl
  rw [Cfg.part_thr_of hp] at see
  exact see x (target_owned safe.1 hx)

omit [Nominal A X]

private abbrev Tracks (m : Memory A) (f : Slot A → Part A (Heap A) (Std.Fml A)) :=
  ∀ i o, owner i = some o → Sees m o (f i).1

omit [Infinite A] in
private theorem tracks_update {f : Slot A → Part A (Heap A) (Std.Fml A)}
    {j : Slot A} (h : Tracks m f) (hp : ∀ o, owner j = some o → Sees m o p.1) :
    Tracks m (Function.update f j p) := by
  intro i o hi
  by_cases h' : i = j
  · subst i; rw [Function.update_self]; exact hp o hi
  · rw [Function.update_of_ne h']; exact h i o hi

omit [Infinite A] in
private theorem sees_emp (o : Owner A) : Sees m o emp :=
  fun _ h => (Finset.notMem_empty _ h).elim

private theorem sees_set (hv : Visible m s g) (hp : Sees m (.inl t) p.1) :
    Visible m (s.setThr t c p) g := by
  unfold Visible
  rw [Cfg.part_setThr]
  exact tracks_update hv (by rintro _ ⟨⟩; exact hp)

omit [Infinite A] [DecidableEq A] in
theorem initial_visible {w : Heap A} {o : Owner A} {h : Heap A} :
    Sees (Memory.initial w) o h := fun _ _ => le_rfl

private theorem view_increase (hv : Visible m s g) (o : Owner A) (U : RA.View A) :
    Visible (m.install o (m.view o ⊔ U)) s g := by
  intro i q hi x hx
  have h := hv i q hi x hx
  by_cases he : q = o
  · subst q
    simp only [Memory.install, Function.update_self, RA.View.sup_ts]
    exact h.trans (le_max_left _ _)
  · simpa [Memory.install, he] using h

-- Two different slots cannot contain the same heap cell.
private theorem slot_unique {z : Part A (Heap A) (Std.Fml A)} (hf : FitsAt (Std.thr A).sem s g z)
    {i j : Slot A} (hi : i ∈ s.slots) (hj : j ∈ s.slots)
    (hxi : x ∈ (s.part g i).1.dom) (hxj : x ∈ (s.part g j).1.dom) : i = j := by
  by_contra ne
  obtain ⟨_, _, _, h1, _, h2⟩ := BigJoin.take2 hi hj ne hf.prod
  exact Heap.not_mem_right h2.1 hxi (mem_dom_left h1.1 hxj)

private theorem active_slot {i : Slot A} {o : Owner A} (hi : owner i = some o)
    (hx : x ∈ (s.part g i).1.dom) : i ∈ s.slots := by
  cases i with
  | thr t =>
    rw [Cfg.thr_mem_slots]
    by_contra h
    rw [Cfg.part, FMap.not_mem_dom_iff.mp h] at hx
    exact Finset.notMem_empty _ hx
  | ent a =>
    rw [Cfg.ent_mem_slots]
    by_contra h
    rw [Cfg.part, FMap.not_mem_dom_iff.mp h] at hx
    exact Finset.notMem_empty _ hx
  | lock l =>
    rw [Cfg.lock_mem_slots]
    by_contra h
    rw [Cfg.part, FMap.not_mem_dom_iff.mp h] at hx
    exact Finset.notMem_empty _ hx
  | _ => cases hi

private theorem write_visible {z : Part A (Heap A) (Std.Fml A)} {v : Val A} {n : ℕ}
    (hf : FitsAt (Std.thr A).sem s g z) (hv : Visible m s g)
    (hx : x ∈ (s.part g (.thr t)).1.dom) (hn : m.clock.ts x < n) :
    Visible (m.write t x v n) s g := by
  intro i o hi y hy
  by_cases he : y = x
  · subst y
    obtain rfl := slot_unique hf (active_slot hi hy) (active_slot (i := .thr t) rfl hx) hy hx
    obtain rfl := Option.some.inj hi
    simp [Memory.write, max_eq_right hn.le]
  · have h := hv i o hi y hy
    by_cases ho : o = .inl t
    · subst o; simpa [Memory.write, RA.View.set_ts_ne _ _ he] using h
    · simpa [Memory.write, ho, RA.View.set_ts_ne _ _ he] using h

theorem access_visible {a : (Sig A).Act} {b : (Sig A).Ret a.kind} {τ : Tok A (Std.Fml A)}
    {h' : Heap A} {c' : (Std.thr A).Tr X} (hv : Visible m s g)
    (hf : FitsAt (Std.thr A).sem s g (m.heap, τ)) (hp : s.pool.val t = some (c, p))
    (hown : ∀ x, target a = some x → x ∈ p.1.dom)
    (hj : Join p.1 e.1 m.heap) (hj' : Join h' e.1 m'.heap) (ha : Access m t a B b m') :
    Visible m' (s.setThr t c' (h', p.2)) g := by
  have hdom : ∀ x ∈ h'.dom, x ∈ m.heap.dom → x ∈ p.1.dom := by
    intro x hx hx'
    rw [Heap.join_dom hj, Finset.mem_union] at hx'
    exact hx'.resolve_right (Heap.not_mem_right hj' hx)
  have done : Visible m' s g → (∀ x ∈ h'.dom, x ∉ m.heap.dom → m'.clock.ts x = 0) →
      Visible m' (s.setThr t c' (h', p.2)) g := by
    intro hv' hz
    refine sees_set hv' (fun x hx => ?_)
    by_cases he : x ∈ m.heap.dom
    · have h := hv' (.thr t) _ rfl
      rw [Cfg.part_thr_of hp] at h
      exact h x (hdom x hx he)
    · rw [hz x hx he]; exact Nat.zero_le _
  have sub : h'.dom ⊆ m'.heap.dom := fun _ hx => mem_dom_left hj' hx
  cases ha with
  | read => exact done (view_increase hv _ _) (fun _ hx h => (h (sub hx)).elim)
  | @write x n v hx hn he =>
    have hx' : x ∈ (s.part g (.thr t)).1.dom := by rw [Cfg.part_thr_of hp]; exact hown x rfl
    have hlt := lt_of_le_of_lt (hv (.thr t) _ rfl _ hx') hn
    refine done (write_visible hf hv hx' hlt) (fun y hy hn => ?_)
    simp only [Memory.write, ite_eq_left hlt, Heap.set_dom, Finset.insert_eq_of_mem hx] at sub
    exact (hn (sub hy)).elim
  | @alloc x v _ _ hz =>
    refine done hv (fun y hy hn => ?_)
    have h : y ∈ insert x m.heap.dom := sub hy
    obtain rfl := (Finset.mem_insert.mp h).resolve_right hn
    exact hz
  | free =>
    exact done hv (fun _ hx h => (h (Finset.mem_of_mem_erase (sub hx))).elim)
  | choice | logical =>
    unfold Memory.ghost
    split
    · rename_i he
      simp only [Memory.ghost, ite_eq_left he] at done sub
      exact done hv (fun _ hx h => (h (sub hx)).elim)
    · exact fun _ _ _ => initial_visible

-- At a split the two parts inherit the publishing view. At a merge the
-- receiving view dominates both parts of the join.
omit [Infinite A] in
private theorem split_seen {p q r : Heap A} {o : Owner A} (h : Sees m o r)
    (hj : Join p q r) : Sees m o p ∧ Sees m o q :=
  ⟨fun x hx => h x (mem_dom_left hj hx), fun x hx => h x (mem_dom_left (join_comm hj) hx)⟩

omit [Infinite A] in
private theorem merge_seen {p q r : Heap A} {o : Owner A}
    (h : Sees m (.inl t) p) (h' : Sees m o q) (hj : Join p q r) :
    Sees (m.collect t o) (.inl t) r := by
  intro x hx
  simp only [Memory.collect, Memory.install, Function.update_self, RA.View.sup_ts]
  rw [Heap.join_dom hj, Finset.mem_union] at hx
  exact hx.elim (fun h1 => (h x h1).trans (le_max_left _ _))
    (fun h2 => (h' x h2).trans (le_max_right _ _))

omit [Infinite A] in
private theorem publish_seen {h : Heap A} (o : Owner A) (hp : Sees m (.inl t) h) :
    Sees (m.publish t o) o h ∧ Sees (m.publish t o) (.inl t) h := by
  constructor
  · simpa [Sees, Memory.publish, Memory.install] using hp
  · by_cases he : Sum.inl t = o
    · subst o; simpa [Sees, Memory.publish, Memory.install] using hp
    · simpa [Sees, Memory.publish, Memory.install, he] using hp

private theorem publish_visible (hv : Visible m s g) {o : Owner A}
    (he : ∀ j, owner j = some o → (s.part g j).1 = emp) : Visible (m.publish t o) s g := by
  intro j q h
  by_cases e : q = o
  · rw [e, he j (e ▸ h)]; exact sees_emp _
  · simpa [Sees, Memory.publish, Memory.install, e] using hv j q h

private theorem lock_publish (hv : Visible m s g) {ℓ : A}
    (he : (s.part g (.lock ℓ)).1 = emp) : Visible (m.publish t (.inr ℓ)) s g := by
  apply publish_visible hv
  intro j h
  cases j <;> cases h
  exact he

private theorem thread_publish (hv : Visible m s g) {a : A}
    (ha : a ∉ s.pool.dom) (he : s.th.val a = none) : Visible (m.publish t (.inl a)) s g := by
  apply publish_visible hv
  intro j h
  cases j <;> cases h
  · rw [Cfg.part, FMap.not_mem_dom_iff.mp ha]; rfl
  · rw [Cfg.part, he]; rfl

omit [Infinite A] in
private theorem heap_token {p q : Heap A} (hj : Join p emp q) : q = p :=
  join_func hj (join_emp _)

private theorem actor_seen (hv : Visible m s g) (ht : s.pool.val t = some (c, p)) :
    Sees m (.inl t) p.1 := by
  have h := hv (.thr t) _ rfl
  rwa [Cfg.part_thr_of ht] at h

/-- Memory updates for non-data nodes in the annotated pool. -/
@[expose] def Sync (m : Memory A) (t : A) (B : Finset A)
    (a : (thrSigF A (Std.Fml A) (Sig A)).Act) (m' : Memory A) : Prop :=
  match a with
  | ⟨.inl _, _⟩ => False
  | ⟨.inr .fork, _⟩ => ∀ a ∈ B, m' = m.publish t (.inl a)
  | ⟨.inr .join, a⟩ => m' = m.collect t (.inl a)
  | ⟨.inr .newlock, _⟩ => ∀ ℓ ∈ B, m' = m.publish t (.inr ℓ)
  | ⟨.inr .acquire, ℓ⟩ | ⟨.inr .destroy, ℓ⟩ => m' = m.collect t (.inr ℓ)
  | ⟨.inr .release, ℓ⟩ => m' = m.publish t (.inr ℓ)
  | _ => m' = m

private theorem same_node {a b : (thrSigF A (Std.Fml A) (Sig A)).Act}
    {κ κ' p q} (h : s.pool.val t = some (Tree.node a κ, p))
    (h' : s.pool.val t = some (Tree.node b κ', q)) : a = b :=
  Tree.node_act_inj (congrArg Prod.fst (Option.some.inj (h.symm.trans h')))

theorem sync_visible {a : (thrSigF A (Std.Fml A) (Sig A)).Act} {κ}
    (hv : Visible m s g) (hs : Pool.Step (Std.model A).Mt (Std.thr A).sem s g t B N s')
    (hp : s.pool.val t = some (Tree.node a κ, p)) (hm : Sync m t B a m') :
    Visible m' s' g := by
  cases hs with
  | base ht _ _ _ _ => rw [same_node hp ht] at hm; exact hm.elim
  | ret ht => exact (Tree.ret_ne_node _ _ _ (congrArg Prod.fst (Option.some.inj (ht.symm.trans hp)))).elim
  | stop ht _ _ _ =>
    rw [same_node hp ht] at hm
    change m' = m at hm
    subst m'
    unfold Visible
    rw [Cfg.part_dropTok, Cfg.part_dropThr, Cfg.part_thIns]
    exact tracks_update (tracks_update (tracks_update hv (by rintro _ ⟨⟩; exact actor_seen hv ht))
      (fun o _ => sees_emp o)) (fun o _ => sees_emp o)
  | stopRest ht _ _ _ _ =>
    rw [same_node hp ht] at hm
    change m' = m at hm
    subst m'
    unfold Visible
    rw [Cfg.part_dropTok, Cfg.part_setRest, Cfg.part_dropThr]
    exact tracks_update (tracks_update (tracks_update hv (fun o _ => sees_emp o))
      (fun _ h => nomatch h)) (fun o _ => sees_emp o)
  | @fork P Q κ' p pc pp pp' z a' T' ht _ _ hj hap _ hact _ _ =>
    rw [same_node hp ht] at hm
    obtain rfl := hm a' (Finset.mem_singleton_self _)
    obtain ⟨he, hj', rfl⟩ := hact.fork_inv
    obtain ⟨vc, vp⟩ := split_seen (actor_seen hv ht) hj.1
    have h0 := thread_publish (t := t) hv hap he
    have h1 := (publish_seen (.inl a') vc).1
    have h2 : Sees (m.publish t (.inl a')) (.inl t) pp'.1 := by
      rw [heap_token hj'.1]; exact (publish_seen _ vp).2
    unfold Visible
    rw [Cfg.part_setTok, Cfg.part_setThr]
    refine tracks_update ?_ (fun _ h => nomatch h)
    refine tracks_update ?_ (by rintro _ ⟨⟩; exact h2)
    let u := s.setThr a' (κ' (Sum.inr PUnit.unit)) pc
    change Tracks _ ((u.withTbl (u.toTbl.thIns a' (Q, .running))).part g)
    rw [Cfg.part_thIns]
    unfold u
    rw [Cfg.part_setThr]
    exact tracks_update (tracks_update h0 (by rintro _ ⟨⟩; exact h1)) (fun o _ => sees_emp o)
  | @join a' κ' p pq p' T' ht hact =>
    rw [same_node hp ht] at hm
    change m' = m.collect t (.inl a') at hm
    subst m'
    obtain ⟨Q, p₀, hj, he, hj', rfl⟩ := hact.join_inv
    have hs := hv (.ent a') _ rfl
    rw [Cfg.part_ent_of he] at hs
    refine sees_set ?_ (merge_seen (split_seen (actor_seen hv ht) hj.1).1 hs hj'.1)
    unfold Visible
    rw [Cfg.part_thDel]
    exact tracks_update (view_increase hv _ _) (fun o _ => sees_emp o)
  | detach ht hact =>
    rw [same_node hp ht] at hm
    change m' = m at hm
    subst m'
    obtain ⟨_, _, hj, _, _, _, rfl⟩ := hact.detach_inv
    refine sees_set ?_ (split_seen (actor_seen hv ht) hj.1).1
    unfold Visible
    rw [Cfg.part_thDel]
    exact tracks_update hv (fun o _ => sees_emp o)
  | @newlock R κ' p r p' ℓ T' ht hact =>
    rw [same_node hp ht] at hm
    obtain rfl := hm ℓ (Finset.mem_singleton_self _)
    obtain ⟨p₀, _, he, _, hj, hj', rfl⟩ := hact.newlock_inv
    obtain ⟨vl, vp⟩ := split_seen (actor_seen hv ht) hj.1
    have h0 := lock_publish (t := t) (ℓ := ℓ) hv (by rw [Cfg.part, he]; rfl)
    refine sees_set ?_ (by rw [heap_token hj'.1]; exact (publish_seen _ vp).2)
    unfold Visible
    rw [Cfg.part_lkIns]
    exact tracks_update h0 (by rintro _ ⟨⟩; exact (publish_seen _ vl).1)
  | @acquire ℓ κ' p r p' T' ht hact =>
    rw [same_node hp ht] at hm
    change m' = m.collect t (.inr ℓ) at hm
    subst m'
    obtain ⟨cl, p₀, p₁, _, hj, he, hj₁, hj', rfl⟩ := hact.acquire_inv
    have vl := hv (.lock ℓ) _ rfl
    rw [Cfg.part_lock_of he] at vl
    have vp : Sees m (.inl t) p₁.1 := by
      rw [heap_token hj₁.1]; exact (split_seen (actor_seen hv ht) hj.1).1
    refine sees_set ?_ (merge_seen vp vl hj'.1)
    unfold Visible
    rw [Cfg.part_lkIns]
    exact tracks_update (view_increase hv _ _) (fun o _ => sees_emp o)
  | @release ℓ κ' p r p' T' ht hact =>
    rw [same_node hp ht] at hm
    change m' = m.publish t (.inr ℓ) at hm
    subst m'
    obtain ⟨cl, p₀, p₁, _, hj, he, _, hj₁, hj', rfl⟩ := hact.release_inv
    obtain ⟨vl, vp⟩ := split_seen (split_seen (actor_seen hv ht) hj.1).1 hj₁.1
    have h0 := lock_publish (t := t) (ℓ := ℓ) hv (by rw [Cfg.part_lock_of he]; rfl)
    refine sees_set ?_ (by rw [heap_token hj'.1]; exact (publish_seen _ vp).2)
    unfold Visible
    rw [Cfg.part_lkIns]
    exact tracks_update h0 (by rintro _ ⟨⟩; exact (publish_seen _ vl).1)
  | @destroy ℓ κ' p r p' T' ht hact =>
    rw [same_node hp ht] at hm
    change m' = m.collect t (.inr ℓ) at hm
    subst m'
    obtain ⟨R, p₀, hj, he, hj', rfl⟩ := hact.destroy_inv
    have vl := hv (.lock ℓ) _ rfl
    rw [Cfg.part_lock_of he] at vl
    refine sees_set ?_ (merge_seen (split_seen (actor_seen hv ht) hj.1).1 vl hj'.1)
    unfold Visible
    rw [Cfg.part_lkDel]
    exact tracks_update (view_increase hv _ _) (fun o _ => sees_emp o)

end
end SSA.RAModelBridge.Proofs
