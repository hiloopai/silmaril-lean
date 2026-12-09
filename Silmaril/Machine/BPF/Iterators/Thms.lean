module

public import Silmaril.Machine.BPF.Iterators.Defs
public import Silmaril.Machine.BPF.Loops.Thms
import Silmaril.Proofs.Machine.BPF.Iterators.Contracts

/-! Snapshot and logical callback contracts for Linux v6.18. -/

public section

namespace Silmaril.Machine.BPF.Iterators

open Loops
variable {α σ : Type}

/-! ## Lifetime and first-NULL progress -/

theorem error_empty (f : Family) (rc : Int) :
    let it := Snapshot.error (α := α) f rc
    it.pull it.start = none ∧ it.destroy (.active it.start) = some ((.none, none), .free) :=
  ⟨rfl, rfl⟩

theorem destroy_slot (it : Snapshot α) (slot : Slot (Position α)) :
    (it.destroy slot).map Prod.snd = slot.destroy := by
  cases slot <;> rfl

theorem destroy_once (it : Snapshot α) (slot : Slot (Position α)) :
    (it.destroy slot).bind (fun r => it.destroy r.2) = none := by
  cases slot <;> rfl

theorem drained_lease (it : Snapshot α) :
    it.destroy .drained = some ((it.lease, none), .free) := rfl

theorem direct_restart (it : Snapshot α) (q : Position α)
    (restart : it.family.restarts = true) (last : q.rest.pull = none) :
    it.next q = (none, it.start) := by
  simp [Snapshot.next, restart, last]

theorem next_held (it : Snapshot α) (q : Position α) :
    let (x, pos) := it.next q
    it.held pos = x.bind (fun v => (it.hold v).map fun h => (h, v)) :=
  Proofs.Machine.BPF.Iterators.next_held it q

theorem pull_decreases (it : Snapshot α) :
    Decreases it.pull (fun q => q.rest.size) :=
  Proofs.Machine.BPF.Iterators.pull_decreases it

theorem changing_decreases (it : Snapshot α) (update : α → Cursor α → Cursor α)
    (bound : ∀ x rest, (update x rest).size ≤ rest.size) :
    Decreases (it.changing update) (fun q => q.rest.size) :=
  Proofs.Machine.BPF.Iterators.changing_decreases it update bound

/-- A one-element suffix replenished after every yield never drains. -/
theorem replenished (it : Snapshot α) (x : α) (cur : Option α) (fuel seen : Nat) (s : σ) :
    drive (it.changing (fun y _ => .items [y])) (fun _ t => (.more, t))
      fuel seen (.active ⟨.items [x], cur⟩) s = none := by
  induction fuel generalizing seen cur with
  | zero => rfl
  | succ _ ih => exact ih (some x) (seen + 1)

theorem drive_snapshot (it : Snapshot α) (f : Body α σ)
    (fuel seen : Nat) (q : Position α) (s : σ) (enough : q.rest.size < fuel) :
    drive it.pull f fuel seen (.active q) s = some (walk f q.rest.view seen s, .free) :=
  Proofs.Machine.BPF.Iterators.drive_snapshot it f fuel seen q s enough

theorem snapshot_scope (it : Snapshot α) (cfg : Config) (ctx : Context)
    (enabled : it.family.enabled cfg = true) (allowed : it.family.contextOK ctx = true)
    (f : Body α σ) (s : σ) :
    (it.init cfg ctx .free).bind (fun result =>
      drive it.pull f (it.created.cursor.size + 1) 0 result.2 s) =
        some (bpfForEach it.created f s, .free) :=
  Proofs.Machine.BPF.Iterators.snapshot_scope it cfg ctx enabled allowed f s

/-! ## Traversal and resource selection -/

theorem forest_perm (tree : Forest α) : tree.pre.Perm tree.post :=
  Proofs.Machine.BPF.Iterators.forest_perm tree

theorem css_orders (root : Css α) :
    (cssNew root 2).created.cursor.view.Perm (cssNew root 3).created.cursor.view := by
  simpa [cssNew, Cursor.view] using forest_perm (.node root.value root.children .nil)

theorem css_procs (cs : CssSet α) (m : Member α) :
    m ∈ cs.members true ↔ m.leader = true ∧
      (m ∈ cs.tasks ∨ m ∈ cs.migrating ∨ (m ∈ cs.dying ∧ m.liveThreads = true)) := by
  simp [CssSet.members]
  grind

theorem taskVma_mem (m : Mmap) (vs : List Vma) (addr : UInt64) (v : Vma) :
    v ∈ (taskVmaNew m vs addr).created.cursor.view ↔
      m.allocated = true ∧ m.hasMm = true ∧ m.busy = false ∧ v ∈ vs ∧ addr < v.limit :=
  Proofs.Machine.BPF.Iterators.taskVma_mem m vs addr v

theorem findVma_hit (present : Bool) (m : Mmap) (vs : List Vma) (addr flags : UInt64)
    (cb : Vma → σ → σ) (s : σ) (h : (findVma present m vs addr flags cb s).rc = 0) :
    ∃ v ∈ vs, v.start ≤ addr ∧ addr < v.limit ∧
      (findVma present m vs addr flags cb s).state = cb v s :=
  Proofs.Machine.BPF.Iterators.findVma_hit present m vs addr flags cb s h

theorem dsq_mem (q : Dsq α) (rev : Bool) (e : Queued α) :
    e ∈ q.eligible rev ↔ e ∈ q.entries ∧ (q.cutoff - e.seq).toNat < 2^31 := by
  cases rev <;> simp [Dsq.eligible, visible]

theorem dsq_insert_invisible (seq : UInt32) (left right : List (Queued α))
    (e : Queued α) (rev : Bool) (h : visible seq e.seq = false) :
    (Dsq.mk seq (left ++ e :: right)).eligible rev =
      (Dsq.mk seq (left ++ right)).eligible rev := by
  cases rev <;> simp [Dsq.eligible, h]

theorem cache_roundtrip (refs : Int) : cachePut (cacheGet refs) = some refs := by
  unfold cacheGet cachePut
  split <;> split <;> simp_all <;> omega

theorem bits_agree (words : Array UInt64) :
    (Iterators.bitsNew words true true true 0).created = Loops.bitsNew words :=
  Proofs.Machine.BPF.Iterators.bits_agree words

theorem dmabuf_mem (buffers : List α) (canGet : α → Bool) (x : α) :
    x ∈ (dmabufNew buffers canGet).created.cursor.view ↔ x ∈ buffers ∧ canGet x = true := by
  simp [dmabufNew, Cursor.view]

/-! ## Iterator program callbacks -/

theorem dmabuf_no_trailer (live : α → Bool) (p : Program α σ) (id seq : UInt64) (s : σ) :
    Target.dmabuf.tick live p ⟨id, seq, [], false⟩ s =
      ⟨⟨id, seq, [], true⟩, 0, [], s⟩ := rfl

theorem target_progress (t : Target) (live : α → Bool) (p : Program α σ)
    (q : Session α) (s : σ) (active : q.finished = false) :
    let r := t.tick live p q s
    r.session.id = q.id ∧
      ((r.rc = 0 ∧ r.session.remaining < q.remaining) ∨
       (r.rc = -11 ∧ r.session = q ∧ r.output = [] ∧ t ≠ .cgroup)) :=
  Proofs.Machine.BPF.Iterators.target_progress t live p q s active

theorem target_finish (t : Target) (live : α → Bool) (p : Program α σ)
    (accept : t ≠ .cgroup → ∀ id seq x s, (p id seq (some x) s).1 = .accept)
    (k : Nat) (q : Session α) (s : σ) (enough : q.remaining ≤ k) :
    (t.attempts live p k q s).1.finished = true :=
  Proofs.Machine.BPF.Iterators.target_finish t live p accept k q s enough

theorem target_agrees (t : Target) (ordinary : t ≠ .cgroup) (trailer : t ≠ .dmabuf)
    (p : Program α σ) (q : Session α) (s : σ) :
    t.tick (fun _ => true) p q s = Loops.tick p q s :=
  Proofs.Machine.BPF.Iterators.target_agrees t ordinary trailer p q s

theorem cgroup_stop (live : α → Bool) (p : Program α σ) (id seq : UInt64)
    (x : α) (xs : List α) (s : σ) (alive : live x = true)
    (stop : (p id seq (some x) s).1 = .retry) :
    Target.cgroup.tick live p ⟨id, seq, x :: xs, false⟩ s =
      ⟨⟨id, seq, [], false⟩, 0, (p id seq (some x) s).2.1, (p id seq (some x) s).2.2⟩ := by
  simp [Target.tick, alive, stop]

end Silmaril.Machine.BPF.Iterators
