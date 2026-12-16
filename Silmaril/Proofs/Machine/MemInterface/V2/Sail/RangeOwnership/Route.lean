module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Slots

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs
open _root_.SSA Nom SepAlg Pool RAModelBridge
open Silmaril.X86.MemoryModel.Tso MixedScheduler RaceUB
open scoped Pointwise ProdAlg

variable {X : Type} [Nominal Nat X] {s s' : Parts Nat X} {g : Piece} {o : Rights}
  {root : Nat} {q q' : Site X} {w w' : Heap Nat} {D B : Finset Nat} {m m' : Mem}

/-! As in RAModelBridge's visibility proof, invert the pinned table action.
Here the split and merge laws route each address independently. -/

variable {t : Nat} {p : Piece}

/-- Where a given byte may arrive along one protocol edge. -/
private def Moves (o : Rights) (t : Nat) (op : Sync Nat) (x : Nat) (v : Channel Nat) :=
  o x = v ∨ op.edge t = (o x, v)

@[expose] def Matches (B : Finset Nat) (a : (thrSigF Nat (Std.Fml Nat) (Sig Nat)).Act)
    (op : Sync Nat) : Prop :=
  match a with
  | ⟨.inr .fork, _⟩ => ∀ c ∈ B, op = .spawn c
  | ⟨.inr .join, c⟩ => op = .join c
  | ⟨.inr .acquire, k⟩ => op = .acquire k
  | ⟨.inr .release, k⟩ => op = .release k
  | _ => False

omit [Nominal Nat X] in
private theorem same {a b : (thrSigF Nat (Std.Fml Nat) (Sig Nat)).Act}
    {κ κ' p q} (h : s.pool.val t = some (SSA.Tree.node a κ, p))
    (h' : s.pool.val t = some (SSA.Tree.node b κ', q)) : a = b :=
  SSA.Tree.node_act_inj (congrArg Prod.fst (Option.some.inj (h.symm.trans h')))

private theorem heap_token {p q : Heap Nat} (hj : Join p emp q) : q = p :=
  join_func hj (join_emp _)

omit [Nominal Nat X] in
theorem stopped {c : (Std.thr Nat).Tr X} {Q : Std.Fml Nat}
    (acc : Accounts s g o) (ht : s.pool.val t = some (c, p)) :
    Accounts (((s.withTbl (s.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t) g o := by
  unfold Accounts
  rw [Cfg.part_dropTok, Cfg.part_dropThr, Cfg.part_thIns]
  exact update (update (update (P := fun x u => o x = u) acc
    (by rintro _ ⟨⟩; exact actor acc ht)) (by intro _ _ _ h; exact (Finset.notMem_empty _ h).elim))
    (by intro _ h; cases h)

omit [Nominal Nat X] in
theorem route {a : (thrSigF Nat (Std.Fml Nat) (Sig Nat)).Act} {κ N z op}
    (acc : Accounts s g o) (hs : Pool.Step (Std.model Nat).Mt (Std.thr Nat).sem s g t B N s')
    (hp : s.pool.val t = some (SSA.Tree.node a κ, p)) (hm : Matches B a op)
    (fit : FitsAt (Std.thr Nat).sem s' g z) :
    ∃ o', Accounts s' g o' ∧ Transfer o (.sync t op) o' := by
  refine select (P := Moves o t op) fit ?_ (fun x => ⟨o x, .inl rfl⟩)
  have old : Marks (Moves o t op) (s.part g) := fun i u hi x hx => .inl (acc i u hi x hx)
  cases hs with
  | base ht _ _ _ _ | stop ht _ _ _ | stopRest ht _ _ _ _ | detach ht _ | newlock ht _ | destroy ht _ =>
    rw [same hp ht] at hm
    exact hm.elim
  | ret ht =>
    exact (SSA.Tree.ret_ne_node _ _ _ (congrArg Prod.fst (Option.some.inj (ht.symm.trans hp)))).elim
  | @fork P Q κ' p pc pp pp' z c T' ht _ _ hj _ _ hact _ _ =>
    rw [same hp ht] at hm
    obtain rfl := hm c (Finset.mem_singleton_self _)
    obtain ⟨_, hj', rfl⟩ := hact.fork_inv
    rw [Cfg.part_setTok, Cfg.part_setThr]
    refine update (update ?_ ?_) (fun _ h => nomatch h)
    · let u := s.setThr c (κ' (Sum.inr PUnit.unit)) pc
      change Marks _ ((u.withTbl (u.toTbl.thIns c (Q, .running))).part g)
      rw [Cfg.part_thIns]
      unfold u
      rw [Cfg.part_setThr]
      refine update (update old ?_) (fun _ _ _ h => (Finset.notMem_empty _ h).elim)
      rintro _ ⟨⟩ x hx
      exact .inr (by rw [actor acc ht x (mem_dom_left hj.1 hx)]; rfl)
    · rintro _ ⟨⟩ x hx
      rw [heap_token hj'.1] at hx
      exact .inl (actor acc ht x (mem_dom_left (join_comm hj.1) hx))
  | @join c κ' p pq p' T' ht hact =>
    rw [same hp ht] at hm
    change op = .join c at hm
    subst op
    obtain ⟨Q, p₀, hj, he, hj', rfl⟩ := hact.join_inv
    have child := acc (.ent c) _ rfl
    rw [Cfg.part_ent_of he] at child
    rw [Cfg.part_setThr, Cfg.part_thDel]
    refine update (update old (fun _ _ _ h => (Finset.notMem_empty _ h).elim)) ?_
    rintro _ ⟨⟩ x hx
    rw [Heap.join_dom hj'.1, Finset.mem_union] at hx
    rcases hx with mine | theirs
    · exact .inl (actor acc ht _ (mem_dom_left hj.1 mine))
    · exact .inr (by rw [child x theirs]; rfl)
  | @acquire k κ' p r p' T' ht hact =>
    rw [same hp ht] at hm
    change op = .acquire k at hm
    subst op
    obtain ⟨cl, p₀, p₁, _, hj, he, hj₁, hj', rfl⟩ := hact.acquire_inv
    have lock := acc (.lock k) _ rfl
    rw [Cfg.part_lock_of he] at lock
    rw [Cfg.part_setThr, Cfg.part_lkIns]
    refine update (update old (fun _ _ _ h => (Finset.notMem_empty _ h).elim)) ?_
    rintro _ ⟨⟩ x hx
    rw [Heap.join_dom hj'.1, heap_token hj₁.1, Finset.mem_union] at hx
    rcases hx with mine | theirs
    · exact .inl (actor acc ht _ (mem_dom_left hj.1 mine))
    · exact .inr (by rw [lock x theirs]; rfl)
  | @release k κ' p r p' T' ht hact =>
    rw [same hp ht] at hm
    change op = .release k at hm
    subst op
    obtain ⟨cl, p₀, p₁, _, hj, _, _, hj₁, hj', rfl⟩ := hact.release_inv
    rw [Cfg.part_setThr, Cfg.part_lkIns]
    refine update (update old ?_) ?_
    · rintro _ ⟨⟩ x hx
      exact .inr (by rw [actor acc ht x (mem_dom_left hj.1 (mem_dom_left hj₁.1 hx))]; rfl)
    · rintro _ ⟨⟩ x hx
      rw [heap_token hj'.1] at hx
      exact .inl (actor acc ht _ (mem_dom_left hj.1 (mem_dom_left (join_comm hj₁.1) hx)))

end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs
