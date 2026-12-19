module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Store

/-! Consume a pending write in both signatures. Preserve the exact
allocator result, the publication, and the residual store prefixes. -/

@[expose] public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Proofs

open _root_.SSA (Thr St Val)
open _root_.SSA.RAV (Views wr)
open LifetimeOwnership (Event Cell Cut Offer Calls Ledger)
open Silmaril.X86.MemoryModel.Tso (Execution Byte Mem)
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X]

section
def advance (q : Cut X) (t : Nat) (r : Program Legacy X) : Cut X :=
  { q with site := ⟨q.site.pool.setTree (.inl t) r, q.site.known⟩ }

variable {w : Store} {q o : Cut X} {r : Program Legacy X}

private theorem store_issue {p p' : SSA.RAModelBridge.Scheduler Nat X} (nz : w.worker ≠ 0)
    (node : p.tree (.inl w.worker) = some (legacyStore w.cell.addr w.byte r))
    (act : SchedulerRA.Issue 0 p (.store w.worker w.cell.addr [w.byte]) p') :
    p' = p.setTree (.inl w.worker) r := by
  rcases w with ⟨i, ⟨a, g⟩, b⟩
  cases act with
  | @write j _ _ f here =>
    cases j with
    | inr _ => exact (nz rfl).elim
    | inl z =>
      obtain ⟨_, rfl⟩ := SSA.Tree.node_mk_inj (Option.some.inj (here.symm.trans node))
      rfl

theorem offered (nz : w.worker ≠ 0) (active : q.world.status w.worker = .active)
    (fits : ∃ x : BitVec 64, x.toNat = w.cell.addr) (live : q.ledger.admits w.event)
    (node : q.site.pool.tree (.inl w.worker) = some (legacyStore w.cell.addr w.byte r)) :
    Offer 0 q w.event o ↔ o = advance q w.worker r := by
  constructor
  · rcases o with ⟨q', world, ledger⟩
    rintro ⟨act, hw, _, hl⟩
    have eq : world = q.world := hw.2.2
    subst world
    have metadata : ledger = q.ledger := hl
    subst ledger
    cases act with
    | write h =>
      cases h with
      | mem issue =>
        rw [store_issue nz node issue]
        rfl
  · rintro rfl
    exact ⟨.write (.mem (.write (b := w.byte) node)), ⟨active, fits, rfl⟩, live, rfl⟩

variable {I : Type}

variable {f : Workers I} {ds ys : Streams I} {u u' : SailState X} {v v' : RAVState X}
    {i : I} {d : Byte} {bs : List Byte}

theorem raw_of_seen {p : I × Byte} {κ : PUnit → Code X} (node : Pending v.1 (f.put p) κ)
    (go : Seen (config v.1 v.2) (f.id p.1) (config v'.1 v'.2)) : RawStep f v p v' :=
  ⟨go, seen_payload node go⟩

theorem heads (ok : Ready f ds u v) (head : ds i = d :: bs) :
    ∃ x y, u.1.site.pool.tree (.inl (f.id i)) =
        some (legacyStore (f.cell i).addr d (bs.foldr (legacyStore (f.cell i).addr) x)) ∧
      Pending v.1 (f.put (i, d)) (fun _ => bs.foldr (ravStore (f.cell i).addr) y) := by
  obtain ⟨x, h⟩ := ok.sail i
  obtain ⟨y, g⟩ := ok.rav i
  rw [head] at h g
  refine ⟨x, y, h, ?_⟩
  unfold Pending Workers.put
  rw [show slot (f.id i) = .inl _ from ite_eq_right (f.pos i)]
  exact g

theorem both (ok : Ready f ds u v) (head : ds i = d :: bs) :
    (∃ o, CheckedStep f u (i, d) o) ∧
      ∀ k : Time, (v.2.view (f.id i)).ts (f.cell i).addr < k.val →
        ∃ z, RawStep f v (i, d) z ∧ z.2 = v.2.stamp (f.id i) (f.cell i).addr d k := by
  obtain ⟨x, y, a, b⟩ := heads ok head
  constructor
  · obtain ⟨m, e⟩ := ok.backing
    have live : u.1.ledger.admits (f.put (i, d)).event := ok.live i
    have offer := (offered (w := f.put (i, d)) (f.pos i) (ok.active i) (ok.fits i) live a).2 rfl
    let n := Silmaril.X86.MemoryModel.Tso.writeMem m (f.cell i).addr [d]
    refine ⟨(_, u.1.ledger.heap n), offer, ?_⟩
    rw [e]
    exact (LifetimeOwnership.calls_iff live).2 ⟨n, .store .., rfl⟩
  · intro k gt
    obtain ⟨_, _, h⟩ := ok.currency i
    refine ⟨(v.1.setTree (slot (f.id i)) (bs.foldr (ravStore (f.cell i).addr) y), _), ?_, rfl⟩
    exact raw_of_seen b ((clock_iff b h).2 ⟨k, gt, rfl⟩)

end

variable {I : Type}
variable {f : Workers I} {ds ys : Streams I} {u u' : SailState X} {v v' : RAVState X}
    {p : I × Byte} {i : I} {d : Byte} {bs : List Byte}

theorem resume {S : SSA.ActSig} [∀ k, SSA.Nom.Nominal Nat (S.Arg k)]
    [∀ k, SSA.Nom.Nominal Nat (S.Ret k)] {σ : St Nat S X} {i : Thr Nat}
    {a : (SSA.thrSig Nat S).Act} {κ : (SSA.thrSig Nat S).R a → Program S X}
    (node : σ.tree i = some (SSA.Tree.node a κ)) (y : (SSA.thrSig Nat S).R a) :
    (σ.setTree i (κ y)).tree i = some (κ y) :=
  St.tree_setTree_self (St.mem_threads.2 ⟨_, node⟩)
    ⟨_, SSA.Tree.supports_node_sub (St.supports_tree (SSA.Nom.supp_supports _) node) y⟩

private theorem heap_unique {h k l : Alloc.Heap} {w : Store}
    (act : Calls h w.event k) (go : Execution Calls h [w.event] l) : l = k := by
  cases go with
  | cons ask endp =>
    cases endp
    exact congrArg Prod.snd (ask.symm.trans act)

theorem zip_step [DecidableEq I] (ok : Ready f ds u v) (next : Consume ds p ys)
    (old : CheckedStep f u p u') (raw : RawStep f v p v') :
    Paired f (u, v) p (u', v') ∧ Ready f ys u' v' := by
  obtain ⟨i, d⟩ := p
  obtain ⟨bs, head, rfl⟩ := next
  obtain ⟨o, h⟩ := u'
  obtain ⟨τ, z⟩ := v'
  obtain ⟨x, y, a, b⟩ := heads ok head
  obtain ⟨m, e⟩ := ok.backing
  obtain ⟨g, before, hold⟩ := ok.currency i
  obtain ⟨offer, act⟩ := old
  have live : u.1.ledger.admits (f.put (i, d)).event := ok.live i
  have out := (offered (w := f.put (i, d)) (f.pos i) (ok.active i) (ok.fits i) live a).1 offer
  obtain ⟨k, gt, eq⟩ := (clock_iff b hold).1 raw.1
  have ctrl : τ = v.1.setTree (slot (f.id i)) (bs.foldr (ravStore (f.cell i).addr) y) :=
    congrArg (fun q => q.1.1) eq
  have store : z = v.2.stamp (f.id i) (f.cell i).addr d k := congrArg (fun q => Data.mk q.1.2 q.2) eq
  have ans : Reply v.2 (f.put (i, d)).event z := (write_iff hold).2 ⟨k, gt, store⟩
  have req : Request v.1 (f.put (i, d)).event τ := ctrl.symm ▸ Request.write b
  obtain ⟨n, path⟩ := couple (e ▸ ok.agree) (.cons offer (.nil _))
    ⟨.cons req (.nil _), .cons ans (.nil _)⟩
  rw [← e] at path
  have endp : o.ledger.heap n = h := heap_unique act path.forget.2.1
  rw [endp] at path
  change o = advance _ _ _ at out
  subst o
  have id : slot (f.id i) = .inl (f.id i) := ite_eq_right (f.pos i)
  refine ⟨path, ⟨⟨n, endp.symm⟩, path.forget.2.2.2, ok.live, ok.fits, ok.active, ?_, ?_, ?_⟩⟩
  · intro j
    by_cases same : j = i
    · subst j; exact ⟨_, d, after_write hold ans⟩
    · obtain ⟨_, _, h⟩ := ok.currency j
      rw [store]
      exact ⟨_, _, preserve (w := f.put (i, d)) h (f.workers.ne same) (f.cells.ne same) k⟩
  · intro j
    by_cases same : j = i
    · subst j; rw [Function.update_self]
      exact ⟨x, resume a .unit⟩
    · rw [Function.update_of_ne same]
      obtain ⟨r, pr⟩ := ok.sail j
      exact ⟨r, (St.tree_setTree_of_ne (Sum.inl_injective.ne (f.workers.ne same)) _).trans pr⟩
  · intro j
    rw [ctrl]
    by_cases same : j = i
    · subst j; rw [Function.update_self, ← id]
      exact ⟨y, resume b .unit⟩
    · rw [Function.update_of_ne same, id]
      obtain ⟨r, pr⟩ := ok.rav j
      exact ⟨r, (St.tree_setTree_of_ne (Sum.inl_injective.ne (f.workers.ne same)) _).trans pr⟩

theorem unzip_step (h : Paired f (u, v) p (u', v')) :
    CheckedStep f u p u' ∧ RawStep f v p v' := by
  obtain ⟨q, hp⟩ := u
  obtain ⟨o, h'⟩ := u'
  obtain ⟨σ, s⟩ := v
  obtain ⟨τ, z⟩ := v'
  cases h with
  | cons _ offer act req ans finish =>
    cases finish
    cases req with
    | write node =>
      exact ⟨⟨offer, act⟩, raw_of_seen node ((seen_iff (w := f.put p) node).2 ⟨_, ans, rfl⟩)⟩

/-- Pair a step at any permitted timestamp. -/
theorem at_clock [DecidableEq I] (ok : Ready f ds u v) (head : ds i = d :: bs) (k : Time) :
    (∃ u' v', Paired f (u, v) (i, d) (u', v') ∧
      (v'.2.view (f.id i)).ts (f.cell i).addr = k.val) ↔
        (v.2.view (f.id i)).ts (f.cell i).addr < k.val := by
  constructor
  · rintro ⟨q, t, go, now⟩
    obtain ⟨_, _, _, node⟩ := heads ok head
    obtain ⟨_, _, seen⟩ := ok.currency i
    obtain ⟨time, gt, eq⟩ := (clock_iff node seen).1 (unzip_step go).2.1
    have u : t.2 = v.2.stamp (f.id i) (f.cell i).addr d time :=
      congrArg (fun p => Data.mk p.1.2 p.2) eq
    rw [u] at now
    dsimp only [Data.stamp, Data.view] at now
    rw [Views.view_setView_self] at now
    simp at now
    exact now ▸ gt
  · intro gt
    obtain ⟨⟨q, old⟩, raw⟩ := both ok head
    obtain ⟨t, go, eq⟩ := raw k gt
    refine ⟨q, t, (zip_step ok ⟨bs, head, rfl⟩ old go).1, ?_⟩
    rw [eq]
    dsimp only [Data.stamp, Data.view]
    rw [Views.view_setView_self]
    simp

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Proofs
