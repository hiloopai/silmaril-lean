module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.RelayTrees
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Reflection

/-! A joined pool is exactly the singleton running the continuation.
Its support need not contain any of the previous child IDs. -/

public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Proofs
open _root_.SSA (ActSig St Val Thr)
open _root_.SSA.Nom
open Silmaril.X86.MemoryModel.Tso (Byte Execution)
open LifetimeOwnership
open SchedulerRA (value)

section Pool
variable {S : ActSig} [∀ k, Nominal Nat (S.Arg k)] [∀ k, Nominal Nat (S.Ret k)]
private abbrev State (S : ActSig) [∀ k, Nominal Nat (S.Arg k)] [∀ k, Nominal Nat (S.Ret k)] :=
  St Nat S (Val Nat)
variable {q : St Nat S (Val Nat)} {t : Thr Nat} {k : (SSA.thrSig Nat S).Act}
    {κ : (SSA.thrSig Nat S).R k → T S} {r w : T S} {a j : Nat} {D : Finset Nat}

private theorem support_init (h : Supports (↑D : Set Nat) r) : supp (St.init r : State S) ⊆ D := by
  have here := St.tree_init_main ⟨_, h⟩
  refine supp_subset (St.supports_of ?_ ?_ (Finset.empty_subset _) (Finset.empty_subset _))
  · rw [St.tree_main] at here
    rw [Option.some.inj here]; exact h
  · intro _ _ e; cases e

private theorem cont (node : q.tree t = some (SSA.Tree.node (R := (SSA.thrSig Nat S).R) k κ))
    (y : (SSA.thrSig Nat S).R k) : SSA.HasSupp (𝔸 := Nat) (S := S) (X := Val Nat) (κ y) := by
  exact ⟨_, SSA.Tree.supports_node_sub (St.supports_tree (supp_supports _) node) y⟩

private theorem resume (node : q.tree t = some (SSA.Tree.node (R := (SSA.thrSig Nat S).R) k κ))
    (y : (SSA.thrSig Nat S).R k) : (q.setTree t (κ y)).tree t = some (κ y) :=
  St.tree_setTree_self (St.mem_threads.2 ⟨_, node⟩) (cont node y)

private theorem supports_next (h : Supports (↑({a} : Finset Nat) : Set Nat) (fork r w)) :
    Supports (↑({a} : Finset Nat) : Set Nat) r := by
  -- Probe the fork continuation with the already supported address.
  -- This bounds the tail support without retaining a joined ID.
  have id : Supports (↑({a} : Finset Nat) : Set Nat) (Sum.inl a : Thr Nat) :=
    fun π hp => congrArg Sum.inl (hp a (by simp))
  have p : Supports (↑({a} : Finset Nat) : Set Nat) (wait r a) :=
    SSA.Tree.supports_sub_of_supports h (Finset.Subset.refl _) id
  exact SSA.Tree.supports_sub_of_supports (r := PUnit.unit) p (Finset.Subset.refl _) (fun _ _ => rfl)

private def launched (r w : T S) (j : Nat) : State S := (St.init (wait r j)).addThr j w
private def written (r w : T S) (j : Nat) : State S := (launched r w j).setTree (.inl j) stop

private theorem launched_nodes (h : Supports (↑D : Set Nat) (fork r w)) (i : Nat) :
    (launched r w i).tree Thr.main = some (wait r i) ∧ (launched r w i).tree (.inl i) = some w := by
  have n := St.tree_init_main ⟨_, h⟩
  exact ⟨(St.tree_addThr_of_ne (show Thr.main ≠ .inl i from fun e => nomatch e) _).trans (resume n (.inl i)),
    St.tree_addThr_self _ i (cont n (.inr .unit))⟩

private theorem after_store (parent : (launched r w j).tree Thr.main = some (wait r j))
    (ended : (written r w j).tree (.inl j) = some stop) :
    (written r w j).tree Thr.main = some (wait r j) ∧ (written r w j).JoinReady j :=
  ⟨(St.tree_setTree_of_ne (show Thr.main ≠ .inl j from fun e => nomatch e) _).trans parent,
    St.joinReady_iff.mpr ⟨(St.mode_setTree ..).trans (St.mode_addThr_self ..), _, ended, .inr ⟨_, rfl⟩⟩⟩

private theorem launched_dom (r w : T S) (j : Nat) : (launched r w j).thr.dom = {j} := by
  rw [launched, St.thr_dom_addThr]; rfl

private theorem joined (r w : T S) (j : Nat) :
    ((written r w j).setTree Thr.main r).dropThr j = St.init r := by
  let z := ((written r w j).setTree Thr.main r).dropThr j
  have empty : z.thr.dom = ∅ := by
    simp [z, written, St.thr_dom_dropThr, St.thr_dom_setTree, launched_dom]
  have child : z.thr = SSA.FMap.empty := SSA.FMap.ext_val (funext fun _ =>
    SSA.FMap.val_eq_none (by simp [empty]))
  have lock : z.lk = SSA.FMap.empty := by
    unfold z written launched
    rw [St.lk_dropThr, St.lk_setTree, St.lk_setTree, St.lk_addThr]
    rfl
  exact Prod.ext rfl (Prod.ext child lock)

private theorem done (x : Val Nat) (h : (St.init (.ret x) : State S).tree Thr.main = some (.ret x)) :
    (St.init (.ret x) : State S).Done x := by
  refine St.done_iff.2 ⟨h, ?_⟩
  intro t p hp
  cases t with
  | inl _ => cases hp
  | inr u => cases u; exact .inl ⟨_, Option.some.inj (hp.symm.trans h)⟩
end Pool

variable {c : Cell} {b v : Byte} {ps : List Job} {V : View} {g : History}

namespace Current
open RAVLifetime.Proofs (Serial alone waiting ready_main)

private theorem loop (ps : List Job) (ids : Available (initial V g) c ps)
    (sup : Supports (↑({c.addr} : Finset Nat) : Set Nat) (run (ps.map Prod.snd) c.addr)) :
    ∃ τ, Execution Serial (St.init (run (ps.map Prod.snd) c.addr)) (suffix c v ps) τ ∧ τ.Done (value v) := by
  induction ps with
  | nil =>
    let q := St.init (run [] c.addr)
    let y := St.init (retire c.addr (value v))
    let z : RAVLifetime.Pool (Val Nat) := St.init (.ret (value v))
    have here : q.tree Thr.main = some (run [] c.addr) := St.tree_init_main ⟨_, sup⟩
    have rd : Request q (.read 0 c v) y := .read (t := 0) (b := v) here
    have got : y.tree Thr.main = some (retire c.addr (value v)) := resume here (value v)
    have del : Request y (.free 0 c) z := .free (t := 0) got
    have result : z.tree Thr.main = some (.ret (value v)) := resume got .unit
    have endp : Request z (.sync 0 .finish) z := .finish (t := 0) result (.inl ⟨_, rfl⟩)
    exact ⟨_, .cons ⟨rd, alone rfl⟩ (.cons ⟨del, alone rfl⟩ (.cons ⟨endp, trivial⟩ (.nil _))),
      done _ result⟩
  | cons p ps ih =>
    obtain ⟨j, d⟩ := p
    let r := run (ps.map Prod.snd) c.addr
    let w := write c.addr d
    let q := St.init (fork r w)
    let u := launched r w j
    let z := written r w j
    change Supports (↑({c.addr} : Finset Nat) : Set Nat) (fork r w) at sup
    obtain ⟨nz, ne, _⟩ := ids (j, d) (by simp)
    have sid : slot j = .inl j := ite_eq_right nz
    have n : q.tree Thr.main = some (fork r w) := St.tree_init_main ⟨_, sup⟩
    have forked : Request q (.sync 0 (.spawn j)) u :=
      .fork (t := 0) n nz (fun hx => ne (Finset.mem_singleton.mp (support_init sup hx)))
    obtain ⟨parent, child⟩ := launched_nodes sup j
    have node : u.tree (slot j) = some w := by rw [sid]; exact child
    have put : Request u (.write j c d) z := by
      have h := Request.write (t := j) (c := c) (b := d) node
      rw [sid] at h
      exact h
    have stopped : z.tree (.inl j) = some stop := resume child .unit
    obtain ⟨pending, ready⟩ := after_store parent stopped
    have ack : Request z (.sync j .finish) z := .finish (sid.symm ▸ stopped) (.inr ⟨_, rfl⟩)
    have join : Request z (.sync 0 (.join j)) (St.init r) := by
      rw [← joined r w j]
      exact .join (t := 0) pending ready
    have waits : u.JoinWait j := St.joinWait_iff.2
      ⟨St.mode_addThr_self .., _, child,
        SSA.not_ended_base (S := RAVLifetime.Sig) .write (c.addr, value d) (fun _ => stop)⟩
    have only := waiting (launched_dom r w j) nz waits parent
    have last := ready_main ((St.thr_dom_setTree ..).trans (launched_dom r w j)) ready
    obtain ⟨τ, tail, ret⟩ := ih (fun p hp => ids p (List.mem_cons_of_mem _ hp)) (supports_next sup)
    exact ⟨τ, .cons ⟨forked, alone rfl⟩ (.cons ⟨put, only⟩
      (.cons ⟨ack, trivial⟩ (.cons ⟨join, last⟩ tail))), ret⟩

/-- No distinctness premise: RAV tests the support of the current pool. -/
theorem script (ids : Available (initial V g) c ps) (b v : Byte) :
    ∃ τ, Execution Serial (target b (ps.map Prod.snd)) (relay c b v ps) τ ∧ τ.Done (value v) := by
  let ds := ps.map Prod.snd
  have h := SSA.Designated.ETm.supports_den₀ (T := SSA.Designated.SC.Std.thr Nat)
    (program b ds).erased PUnit.unit
  erw [SSA.supp_unit] at h
  have n := (St.tree_init_main ⟨_, h⟩).trans (congrArg some (start b ds))
  have root : Request (target b ds) (.alloc 0 c b) (St.init (run ds c.addr)) :=
    .alloc (t := 0) (b := b) n (fun hx => Finset.notMem_empty _ (support_init h hx))
  rw [start] at h
  have sup : Supports (↑({c.addr} : Finset Nat) : Set Nat) (run ds c.addr) :=
    SSA.Tree.supports_sub_of_supports (r := c.addr) h (Finset.empty_subset _) (fun _ hp => hp c.addr (by simp))
  obtain ⟨τ, tail, ret⟩ := loop (v := v) ps ids sup
  exact ⟨τ, .cons ⟨root, alone rfl⟩ tail, ret⟩
end Current

namespace Old
open RaceUB
open Protocol (World)
open MixedScheduler (Ready)

private def atMain (r : T OldSig) (D : Finset Nat) (w : World Nat) (l : Ledger) : Cut (Val Nat) :=
  ⟨⟨St.init r, D⟩, w, l⟩

private theorem loop (ps : List Job) (D : Finset Nat) (w : World Nat) (l : Ledger)
    (hm : w.status 0 = .active) (fits : ∃ x : BitVec 64, x.toNat = c.addr)
    (live : l.admits (.free 0 c)) (nd : (ps.map Prod.fst).Nodup)
    (ids : ∀ p ∈ ps, p.1 ∉ D ∧ w.status p.1 = .fresh ∧ p.1 ≠ c.addr)
    (sup : Supports (↑({c.addr} : Finset Nat) : Set Nat) (run (ps.map Prod.snd) c.addr)) :
    ∃ z, Execution (Offer 0) (atMain (run (ps.map Prod.snd) c.addr) D w l) (suffix c v ps) z ∧
      z.ledger = l.next (.free 0 c) ∧ z.site.pool.Done (value v) := by
  induction ps generalizing D w with
  | nil =>
    let q := atMain (run [] c.addr) D w l
    let y := atMain (retire c.addr (value v)) D w l
    let z := atMain (.ret (value v)) D w (l.next (.free 0 c))
    let f := { z with world := { w with status := Function.update w.status 0 .finished } }
    have here : q.site.pool.tree Thr.main = some (run [] c.addr) := St.tree_init_main ⟨_, sup⟩
    have rd : Offer 0 q (.read 0 c v) y :=
      ⟨.read (.mem (.read (b := v) here)), ⟨hm, fits, rfl⟩, live, rfl⟩
    have got : y.site.pool.tree Thr.main = some (retire c.addr (value v)) := resume here (value v)
    have del : Offer 0 y (.free 0 c) z := ⟨.free got, ⟨hm, fits, rfl⟩, live, rfl⟩
    have result : z.site.pool.tree Thr.main = some (.ret (value v)) := resume got .unit
    have endp : Offer 0 z (.sync 0 .finish) f :=
      ⟨.sync (.finish result (.inl ⟨_, rfl⟩)),
        by dsimp only [z, f, atMain, Ready, Event.action, Protocol.next]; simp [hm],
        trivial, rfl⟩
    exact ⟨f, .cons rd (.cons del (.cons endp (.nil _))), rfl, done _ result⟩
  | cons p ps ih =>
    obtain ⟨j, d⟩ := p
    let r := run (ps.map Prod.snd) c.addr
    let worker := write c.addr d
    let set (x : Protocol.Status) := { w with status := Function.update w.status j x }
    let q := atMain (fork r worker) D w l
    let u : Cut (Val Nat) := ⟨⟨launched r worker j, D ∪ {j}⟩, set .active, l⟩
    let y : Cut (Val Nat) := ⟨⟨written r worker j, D ∪ {j}⟩, set .active, l⟩
    let z := { y with world := set .finished }
    let next := atMain r (D ∪ {j}) (set .joined) l
    change Supports (↑({c.addr} : Finset Nat) : Set Nat) (fork r worker) at sup
    obtain ⟨unused, hj, ne⟩ := ids (j, d) (by simp)
    change w.status j = .fresh at hj
    have nz : 0 ≠ j := by rintro rfl; rw [hm] at hj; cases hj
    have n : q.site.pool.tree Thr.main = some (fork r worker) := St.tree_init_main ⟨_, sup⟩
    have fresh : j ∉ supp q.site.pool := fun hx => ne (Finset.mem_singleton.mp (support_init sup hx))
    have spawn : Offer 0 q (.sync 0 (.spawn j)) u := ⟨.sync (.fork n fresh unused),
      by dsimp only [q, u, set, atMain, Ready, Event.action, Protocol.next]; simp [hm, hj], trivial, rfl⟩
    obtain ⟨parent, child⟩ := launched_nodes sup j
    have put : Offer 0 u (.write j c d) y :=
      ⟨.write (.mem (.write (b := d) child)),
        ⟨by change (set .active).status j = _; simp [set], fits, rfl⟩, live, rfl⟩
    have stopped : y.site.pool.tree (.inl j) = some stop := resume child .unit
    obtain ⟨pending, ready⟩ := after_store parent stopped
    have ack : Offer 0 y (.sync j .finish) z := ⟨.sync (.finish stopped (.inr ⟨_, rfl⟩)),
      by dsimp only [y, z, set, Ready, Event.action, Protocol.next]; simp, trivial, rfl⟩
    have join : Offer 0 z (.sync 0 (.join j)) next := by
      have enable : Ready z.world (.sync 0 (.join j)) next.world := by
        dsimp only [z, next, atMain, Ready, Protocol.next, set]
        simp [hm, nz]
      refine ⟨?_, enable, trivial, rfl⟩
      change Issue 0 z.site _ ⟨St.init r, D ∪ {j}⟩
      rw [← joined r worker j]
      exact .sync (.join (q := z.site) (i := Thr.main) (a := j) pending ready)
    have left := List.nodup_cons.1 nd
    have rest (x : Job) (hx : x ∈ ps) :
        x.1 ∉ D ∪ {j} ∧ (set .joined).status x.1 = .fresh ∧ x.1 ≠ c.addr := by
      obtain ⟨out, status, diff⟩ := ids x (List.mem_cons_of_mem _ hx)
      have neq : x.1 ≠ j := fun e => left.1 (List.mem_map.2 ⟨x, hx, e⟩)
      simp [out, neq, set, status, diff]
    obtain ⟨f, tail, tab, ret⟩ := ih _ _ (by simp [set, nz, hm]) left.2 rest (supports_next sup)
    exact ⟨f, .cons spawn (.cons put (.cons ack (.cons join tail))), tab, ret⟩

theorem script {h : Alloc.Heap} {a : Nat} (ok : Handoff.Compatible (SSA.RAV.erase g) h a)
    (ns : Reserve (initial V g) ⟨a, h.table.next⟩ ps) (b v : Byte) :
    ∃ z, Execution (Offer 0) (entry b (ps.map Prod.snd) g h) (relay ⟨a, h.table.next⟩ b v ps) z ∧
      z.ledger.table = (Handoff.result h).table ∧ z.site.pool.Done (value v) := by
  let ds := ps.map Prod.snd
  let c : Cell := ⟨a, h.table.next⟩
  let q := entry b ds g h
  let l := q.ledger.next (.alloc 0 c b)
  let D := q.site.known ∪ {a}
  let u := atMain (run ds a) D q.world l
  have fits : ∃ x : BitVec 64, x.toNat = a := ⟨BitVec.ofNat 64 a, Nat.mod_eq_of_lt ok.room.1.2.2.2⟩
  have hs := SSA.Tree.forget_supports (SSA.Ref.CTm.supports_den (Legacy.program b ds) PUnit.unit)
  erw [SSA.Std.supp_punit] at hs
  have n := (St.tree_init_main ⟨_, hs⟩).trans (congrArg some (start b ds))
  have unknown : a ∉ q.site.known := by
    change a ∉ insert 0 (supp (SSA.RAV.erase g))
    simp [ok.fresh, ok.room.1.1.ne']
  have root : Offer 0 q (.alloc 0 c b) u := ⟨.alloc (i := Thr.main) (b := b) n unknown
    (fun hx => Finset.notMem_empty _ (support_init hs hx)), ⟨rfl, fits, rfl⟩,
    ⟨by simp [q, entry], rfl, ok.room⟩, rfl⟩
  rw [start] at hs
  have sup : Supports (↑({a} : Finset Nat) : Set Nat) (run ds a) :=
    SSA.Tree.supports_sub_of_supports (r := a) hs (Finset.empty_subset _) (fun _ hp => hp a (by simp))
  have ids (x : Job) (hx : x ∈ ps) : x.1 ∉ D ∧ q.world.status x.1 = .fresh ∧ x.1 ≠ a := by
    obtain ⟨nz, ne, _, out⟩ := ns.workers x hx
    change x.1 ≠ a at ne
    have f : x.1 ∉ supp (SSA.RAV.erase g) := fun e => out (SSA.RAV.supp_erase_subset _ e)
    change x.1 ∉ insert 0 (supp (SSA.RAV.erase g)) ∪ {a} ∧ MixedScheduler.parent.status x.1 = .fresh ∧ _
    dsimp only [MixedScheduler.parent, Protocol.initial]; simp [nz, ne, f]
  have live : l.admits (.free 0 c) := by
    dsimp only [l, q, entry, Ledger.admits, Ledger.next, Alloc.Table.lookup, Cell.ticket, Alloc.Block.ref]
    simp
  obtain ⟨f, tail, tab, ret⟩ := loop (v := v) ps D q.world l rfl fits live ns.distinct ids sup
  refine ⟨f, .cons root tail, ?_, ret⟩
  have keep : h.table.live.filter (fun x => x.generation != c.gen) = h.table.live := by
    apply List.filter_eq_self.2
    intro x hx
    simpa [c] using (ok.valid.1 x hx).2.ne
  rw [tab]
  dsimp only [Ledger.next, l, q, entry, Cell.block, Handoff.result]; simp [keep]
end Old

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Proofs
