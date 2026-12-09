module

public import Silmaril.Machine.BPF.Iterators.Thms

/-! Computed observations on small synthetic topologies. -/

@[expose] public section

namespace Silmaril.Machine.BPF.Iterators.Tests

variable {α : Type}

def values (it : Snapshot α) : List α := it.created.cursor.view

def cleanupAfterOne (it : Snapshot α) : Option (Lease × Option (Hold × α)) :=
  (it.destroy (.active (it.next it.start).2)).map Prod.fst

def threeCalls (it : Snapshot α) : List (Option α) :=
  let (x, q) := it.next it.start
  let (y, r) := it.next q
  [x, y, (it.next r).1]

theorem gates :
    !Family.css.enabled {} ∧ Family.cssTask.enabled { cgroups := true } ∧
    Family.scxDsq.contextOK ⟨.lsm, true, false, false⟩ ∧
    !Family.scxDsq.enabled {} ∧ !Family.dmabuf.enabled {} ∧
    !Family.kmemCache.contextOK ⟨.traceIter, true, true, false⟩ ∧
    !Family.task.contextOK ⟨.traceIter, false, true, true⟩ ∧
    Family.cssTask.contextOK ⟨.lsm, true, false, false⟩ ∧
    !Family.cssTask.contextOK ⟨.tracing, true, false, false⟩ := by decide

theorem failed_slot :
    let it := cssNew ⟨1, .nil, []⟩ 0
    let ctx : Context := ⟨.traceIter, true, false, false⟩
    let call := it.init { cgroups := true } ctx .free
    (it.init {} ctx .free).isNone ∧ call.map Prod.fst = some (-22) ∧
    (call.bind fun r => r.2.next it.pull).map Prod.fst = some none ∧
    (call.bind fun r => it.destroy r.2).map Prod.fst = some (.none, none) := by decide

theorem inherited :
    values (numNew (-1) 2) = [-1, 0, 1] ∧
    values (taskNew ⟨0, [1]⟩ [⟨4, [5]⟩] none 1) = [0, 1, 4, 5] ∧
    values (bitsNew #[8] true false false 0) = [3] := by decide

theorem bits_errors :
    (bitsConfigured { bpfEvents := false } 8 #[1] true true 0).created.rc = -14 ∧
    (bitsNew #[1] false true true 0).created.rc = -22 ∧
    (bitsNew #[1] true false false (-34)).created.rc = -14 ∧
    (bitsNew #[0, 0] true false false 0).created.rc = -7 ∧
    (bitsNew #[0, 0] true true false (-14)).created.rc = -12 ∧
    (bitsNew #[0, 0] true true true (-34)).created.rc = -34 ∧
    (bitsNew #[0, 0] true true true 0).lease = .bitStorage := by decide

def vmas : List Vma := [⟨2, 6⟩, ⟨10, 12⟩]

theorem vma_gap :
    values (taskVmaNew {} vmas 3) = vmas ∧
    values (taskVmaNew {} vmas 6) = [⟨10, 12⟩] ∧
    findVma true {} vmas 6 0 (fun _ n => n + 1) 3 = ⟨-2, 3⟩ ∧
    findVma true {} vmas 10 0 (fun _ n => n + 1) 3 = ⟨0, 4⟩ := by decide

theorem mmap_errors :
    (taskVmaNew { allocated := false, hasMm := false } vmas 0).created.rc = -12 ∧
    (taskVmaNew { hasMm := false, tryLock := false } vmas 0).created.rc = -2 ∧
    (taskVmaNew { irqsDisabled := true, preemptRT := true } vmas 0).created.rc = -16 ∧
    (taskVmaNew { irqsDisabled := true, workBusy := true } vmas 0).lease = .none ∧
    cleanupAfterOne (taskVmaNew { irqsDisabled := true } vmas 12) =
      some (.vma true, none) := by decide

def root : Css Nat := ⟨1, .node 2 (.node 3 .nil .nil) (.node 4 .nil .nil), [0]⟩

theorem css_walks :
    (cssNew root 1).created.rc = -22 ∧
    values (cssNew root 2) = [1, 2, 3, 4] ∧
    values (cssNew root 3) = [3, 2, 4, 1] ∧ values (cssNew root 4) = [1, 0] ∧
    threeCalls (cssNew ⟨1, .nil, []⟩ 4) = [some 1, none, some 1] := by decide

def domains : List (Domain Nat) :=
  [⟨⟨[⟨1, true, true⟩, ⟨2, false, true⟩], [⟨3, true, true⟩],
       [⟨4, true, false⟩, ⟨5, true, true⟩]⟩, [⟨[⟨6, true, true⟩], [], []⟩]⟩]

theorem css_tasks :
    values (cssTaskNew domains 0 true) = [1, 2, 3] ∧
    values (cssTaskNew domains 1 true) = [1, 3, 5] ∧
    values (cssTaskNew domains 3 true) = [1, 3, 5, 6] ∧
    (cssTaskNew domains 2 false).created.rc = -22 ∧
    (cssTaskNew domains 0 false).created.rc = -12 ∧
    cleanupAfterOne (cssTaskNew domains 3 true) = some (.cssTaskState, some (.taskRef, 1)) :=
  by decide

def lookup (id : UInt64) : Option (Dsq Nat) :=
  if id = 8 then some ⟨0, [⟨1, 0xffffffff⟩, ⟨2, 1⟩, ⟨3, 0⟩, ⟨4, 0x80000000⟩]⟩ else none

theorem dsq_wrap :
    values (scxDsqNew true lookup 8 0) = [1, 3] ∧
    values (scxDsqNew true lookup 8 65536) = [3, 1] ∧
    cleanupAfterOne (scxDsqNew true lookup 8 65536) = some (.none, some (.dsqCursor, 3)) ∧
    (scxDsqNew false lookup 0 1).created.rc = -19 ∧
    (scxDsqNew true lookup 0 1).created.rc = -22 ∧
    (scxDsqNew true lookup 0 0).created.rc = -2 := by decide

def buffers := dmabufNew [1, 2, 3] (· == 2)

theorem buffer_pin :
    cleanupAfterOne buffers = some (.none, some (.dmaRef, 2)) ∧
    threeCalls buffers = [some 2, none, some 2] ∧
    buffers.held (buffers.next (buffers.next buffers.start).2).2 = none := by decide

theorem cache_pins :
    threeCalls (kmemCacheNew [⟨1, -1⟩]) = [some ⟨1, -1⟩, none, none] ∧
    cleanupAfterOne (kmemCacheNew [⟨1, -1⟩]) = some (.none, none) ∧
    cleanupAfterOne (kmemCacheNew [⟨2, 3⟩]) = some (.none, some (.cacheRef, ⟨2, 3⟩)) ∧
    cachePut 1 = none ∧ cachePut 2 = some 1 := by decide

theorem selftest_only :
    !Family.testmodSeq.enabled {} ∧ values (testmodSeqNew (-4) 2) = [-4, -4] ∧
    (testmodSeqNew 0 (-1)).created.rc = -22 := by decide

theorem mutation :
    let it := cssNew root 4
    let run := fun update => (Loops.drive (it.changing update)
      (fun _ n => (.more, n + 1)) 4 0 (.active it.start) 0).map fun r => r.1.visits
    run (fun _ _ => .items []) = some 1 ∧ run (fun x _ => .items [x]) = none := by decide

def targets : List Target :=
  [.task, .taskFile, .taskVma, .cgroup, .dmabuf, .kmemCache, .ksym, .bpfMap, .bpfMapElem,
   .bpfProg, .bpfLink, .sockmap, .bpfSkStorageMap, .tcp, .udp, .unix, .netlink, .ipv6Route]

theorem target_gates :
    targets.filter Target.resched = [.task, .taskFile, .taskVma, .cgroup, .dmabuf, .kmemCache, .ksym] ∧
    !(Target.ipv6Route.enabled { net := true, procFs := true, inet := true }) ∧
    targets.all (fun t => t.enabled { net := true, procFs := true, inet := true, unix := true
                                      ipv6Builtin := true, kallsyms := true, cgroups := true
                                      dmaSharedBuffer := true }) := by decide

theorem attach :
    Target.task.attachRc true true = 0 ∧ Target.tcp.attachRc true true = -22 ∧
    Target.dmabuf.attachRc false true = -2 ∧
    taskSelect 1 0 4 (fun _ => .ok 6) = .error (-22) ∧
    taskSelect 0 0 4 (fun _ => .ok 6) = .ok (.tgid 6) ∧
    cgroupSelect 1 0 0 (fun _ _ => .ok root) = .ok [1] ∧
    cgroupSelect 4 1 2 (fun _ _ => .ok root) = .error (-22) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem map_widths :
    mapAccessRc .bpfMapElem 5 4 9 2 4 32 = 0 ∧
    mapAccessRc .bpfMapElem 5 4 9 2 4 33 = -13 ∧
    mapAccessRc .sockmap 18 4 8 1 5 0 = -13 ∧
    mapAccessRc .bpfSkStorageMap 24 4 8 1 0 8 = 0 := by decide

def probe : Loops.Program Nat Nat := fun _ seq _ n => (.retry, [seq.toUInt8], n + 1)
def session := Loops.Session.start 8 [1, 2]
def trailer : Loops.Session Nat := ⟨8, 0, [], false⟩

theorem stop_or_retry :
    Target.task.tick (fun _ => true) probe session 0 = ⟨session, -11, [], 1⟩ ∧
    Target.cgroup.tick (fun _ => true) probe session 0 = ⟨trailer, 0, [0], 1⟩ ∧
    Target.cgroup.tick (fun _ => true) probe trailer 1 = ⟨⟨8, 0, [], true⟩, 0, [0], 2⟩ ∧
    Target.dmabuf.tick (fun _ => true) probe trailer 1 = ⟨⟨8, 0, [], true⟩, 0, [], 1⟩ :=
  by decide

theorem skip_numbering :
    Target.udp.tick (· == 2) probe session 0 = ⟨⟨8, 0, [2], false⟩, 0, [], 0⟩ ∧
    Target.cgroup.tick (· == 2) probe session 0 = ⟨⟨8, 1, [2], false⟩, 0, [], 0⟩ ∧
    (Target.tcp.start 8 ([] : List Nat)).seqNum = 0xffffffffffffffff := by decide

theorem read_boundary :
    Target.task.boundedTick (fun _ => true) probe 1 trailer 0 = ⟨trailer, -7, [], 1⟩ ∧
    Target.cgroup.resume session = .error (-95) ∧
    Target.dmabuf.resume session = .ok trailer := ⟨rfl, rfl, rfl⟩

end Silmaril.Machine.BPF.Iterators.Tests
