module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Stopping.Forks.Defs

/-! Track the parent and its stopping workers through arbitrary pool
steps of Neel Krishnaswami's SSA-v2. See
[the notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md). -/

namespace SSA.LoopConversion.SilentTransfer.Proofs.Stopping

open Pool Nom SepAlg Designated.SC.Std
open scoped ProdAlg

variable {A X Y : Type} [DecidableEq A] [Infinite A]
  {c : (thr A).Tr X} {k : X → (thr A).Tr Y}
  {α : (thrSigF A (thr A).Fml (model A).sig).Act}
  {κ : (thrSigF A (thr A).Fml (model A).sig).R α → (thr A).Tr X}

private theorem sub (h : StoppingForks (Tree.node α κ)) (r) :
    StoppingForks (κ r) ∧ (Tree.IsChild ⟨α, r⟩ → BaseToStop (κ r)) := by
  obtain ⟨H, yes, closed⟩ := h
  obtain ⟨next, child⟩ := closed _ _ yes r
  exact ⟨⟨H, next, closed⟩, child⟩

public theorem ret (x : X) : StoppingForks (Tree.ret x : (thr A).Tr X) :=
  ⟨(Tree.ret x = ·), rfl, fun _ _ e => (Tree.ret_ne_node _ _ _ e).elim⟩

private theorem build (h : ∀ r, StoppingForks (κ r) ∧ (Tree.IsChild ⟨α, r⟩ → BaseToStop (κ r))) :
    StoppingForks (Tree.node α κ) := by
  refine ⟨fun d => StoppingForks d ∨ Tree.node α κ = d, .inr rfl, ?_⟩
  rintro a f (old | eq) r
  · exact ⟨.inl (sub old r).1, (sub old r).2⟩
  obtain rfl := Tree.node_act_inj eq
  obtain rfl := Tree.node_inj eq
  exact ⟨.inl (h r).1, (h r).2⟩

public theorem node (ne : α.kind ≠ .inr .fork) (next : ∀ r, StoppingForks (κ r)) :
    StoppingForks (Tree.node α κ) :=
  build fun r => ⟨next r, fun h => (ne h.1).elim⟩

private theorem worker_sub (w : BaseToStop c) (eq : c = Tree.node α κ) (r) : BaseToStop (κ r) := by
  cases w with
  | stop =>
    rw [Tree.stopT_eq] at eq
    obtain rfl := Tree.node_act_inj eq
    exact PEmpty.elim r
  | base next =>
    obtain rfl := Tree.node_act_inj eq
    obtain rfl := Tree.node_inj eq
    exact next r

public theorem fork {P Q : (thr A).Fml}
    {κ : (thrSigF A (thr A).Fml (model A).sig).R ⟨.inr .fork, (P, Q)⟩ → (thr A).Tr X}
    (child : BaseToStop (κ (.inr .unit))) (parent : ∀ a, StoppingForks (κ (.inl a))) :
    StoppingForks (Tree.node ⟨.inr .fork, (P, Q)⟩ κ) := by
  apply build
  rintro (i | ⟨⟩)
  · exact ⟨parent i, fun h => nomatch eq_of_heq h.2⟩
  exact ⟨⟨BaseToStop, child, fun _ _ w r => ⟨worker_sub w rfl r, fun _ => worker_sub w rfl r⟩⟩, fun _ => child⟩

private theorem worker_bind (w : BaseToStop c) : BaseToStop (Tree.bind c k) := by
  induction w with
  | stop => rw [Tree.stopT_bind]; exact .stop
  | base _ ih => rw [Tree.bind_node]; exact .base ih

public theorem bind (w : StoppingForks c) (next : ∀ x, StoppingForks (k x)) :
    StoppingForks (Tree.bind c k) := by
  refine ⟨fun d => StoppingForks d ∨ ∃ b, StoppingForks b ∧ Tree.bind b k = d, .inr ⟨c, w, rfl⟩, ?_⟩
  rintro a f (old | ⟨b, ok, eq⟩) r
  · exact ⟨.inl (sub old r).1, (sub old r).2⟩
  rcases Tree.cases b with rfl | ⟨x, rfl⟩ | ⟨i, g, rfl⟩
  · rw [Tree.bot_bind] at eq
    exact (Tree.bot_ne_node _ _ eq).elim
  · rw [Tree.ret_bind] at eq
    obtain ⟨more, child⟩ := sub (eq ▸ next x) r
    exact ⟨.inl more, child⟩
  rw [Tree.bind_node] at eq
  obtain rfl := Tree.node_act_inj eq
  obtain rfl := Tree.node_inj eq
  obtain ⟨more, child⟩ := sub ok r
  exact ⟨.inr ⟨_, more, rfl⟩, fun h => worker_bind (child h)⟩

private abbrev Jobs (A X : Type) [DecidableEq A] [Infinite A] :=
  FMap A ((thr A).Tr X × Part A (Heap A) (thr A).Fml)

private abbrev role (t i : A) (c : (thr A).Tr X) := (i = t ∧ StoppingForks c) ∨ BaseToStop c

private def Family (t : A) (L : Jobs A X) := ∀ i c p, L.val i = some (c, p) → role t i c

variable {s t : A} {L : Jobs A X} {σ σ' : Cfg A (model A).sig (Heap A) (thr A).Fml X}

private theorem role_sub (h : role t s (Tree.node α κ)) (r) :
    role t s (κ r) ∧ (Tree.IsChild ⟨α, r⟩ → BaseToStop (κ r)) := by
  rcases h with ⟨eq, ok⟩ | w
  · exact ⟨.inl ⟨eq, (sub ok r).1⟩, (sub ok r).2⟩
  exact ⟨.inr (worker_sub w rfl r), fun _ => worker_sub w rfl r⟩

private theorem Family.put (h : Family t L) {p} (ok : role t s c) : Family t (L.insert s (c, p)) := by
  intro i d w eq
  by_cases e : i = s
  · subst i
    rw [FMap.val_insert_self] at eq
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ok
  rw [FMap.val_insert_of_ne _ e] at eq
  exact h _ _ _ eq

private theorem step {g B N} (go : Step (model A).Mt (thr A).sem σ g s B N σ')
    (h : Family t σ.pool) : Family t σ'.pool := by
  have drop : Family t (σ.pool.erase s) := by
    intro i d w eq
    have ne := (Finset.mem_erase.mp (FMap.mem_dom_of_eq_some eq)).1
    rw [FMap.val_erase_of_ne _ ne] at eq
    exact h _ _ _ eq
  cases go with
  | ret | stop | stopRest => exact drop
  | base ht _ _ _ _ | join ht _ | newlock ht _ | detach ht _ | acquire ht _ | release ht _ | destroy ht _ =>
    exact h.put (role_sub (h _ _ _ ht) _).1
  | @fork P Q κ _ pc _ r _ i _ ht _ _ _ _ _ _ _ _ =>
    have br := role_sub (h _ _ _ ht)
    have child := (br (.inr .unit)).2 ⟨rfl, HEq.rfl⟩
    exact (h.put (s := i) (p := pc) (.inr child)).put (p := r) (br (.inl i)).1

private theorem reach {E : Pool.Env A (Heap A) (thr A).Fml X} {u v}
    (run : (sys (model A).Mt (thr A).sem E).Reach u v)
    (init : Family t u.2.1.pool) : Family t v.2.1.pool := by
  induction run with
  | refl => exact init
  | tail _ tr ih =>
    rcases tr with go | ⟨_, go⟩
    · cases go with
      | mk _ st _ => exact step st ih
    · cases go with
      | mk _ _ mv _ _ => cases mv <;> exact ih

variable [Nominal A X] [Nominal A Y]

public theorem batches {s : Finset A} {P : Set (X × Part A (Heap A) (thr A).Fml)}
    {c : X → (thr A).Tr (Y ⊕ X)} (ok : ∀ x, StoppingForks (c x)) : StoppingBatches s P c := by
  have all (n : ℕ) (x : X) : StoppingForks (Tree.rounds c n x) := by
    induction n generalizing x with
    | zero => exact ret _
    | succ n ih =>
      apply bind (ok x)
      rintro (y | z)
      · exact ret _
      · exact ih z
  intro E _ D T i x p o q _ _ _ fit n
  refine ⟨n, le_rfl, ?_⟩
  intro V ρ r y w path out
  have init : Family i (FMap.single i (Tree.rounds c n x, p)) := by
    intro j d b hit
    have eq := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some hit)
    subst j
    rw [FMap.val_single_self] at hit
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hit)
    exact .inl ⟨rfl, all n x⟩
  have h := reach path init
  obtain ⟨_, final⟩ := fits_reach path (fits_one_iff.mp fit)
  intro j d b hit
  rcases h j d b hit with ⟨eq, _⟩ | child
  · exact (Finset.disjoint_left.mp final.out (eq ▸ FMap.mem_dom_of_eq_some hit) (FMap.mem_dom_of_eq_some out)).elim
  exact child

end SSA.LoopConversion.SilentTransfer.Proofs.Stopping
