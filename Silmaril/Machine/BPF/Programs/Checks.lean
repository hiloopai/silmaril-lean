module

import Silmaril.Machine.BPF.Programs.Thms

/-! Closed Linux v6.18 vectors. All assertions are kernel-checked. -/

namespace Silmaril.Machine.BPF.Programs

example : ProgType.ofId? 32 = some .netfilter ∧ ProgType.ofId? 33 = none := by decide
example : AttachType.ofId? 0 = some .cgroupInetIngress ∧
    AttachType.ofId? 57 = some .traceUprobeSession ∧ AttachType.ofId? 58 = none := by decide
set_option maxRecDepth 4096 in
example : helperName? 47 = some "get_socket_uid" ∧ helperName? 185 = some "get_func_arg_cnt" ∧
    helperName? 211 = some "cgrp_storage_delete" ∧ helperName? 212 = none := by decide

/-- One explicit result per program number in UAPI order. -/
private def exits : List (Option Verdict) :=
  [none, some (.capture 1), some (.record true), some (.classId 1), some .reclassify,
   some (.record true), some .drop, some (.record true), some (.vote true), some (.vote true),
   some .invalidDrop, some .invalidDrop, some .invalidDrop, some (.vote true),
   some (.frameLength 1), some (.vote true), some .pass, some .ignored, some (.vote true),
   some .invalidDrop, some .ignored, some .pass, some .failed, some (.vote true), some .ignored,
   some (.vote true), none, some (.targetValue 1), some (.targetValue 1), none, some .pass,
   some (.syscallValue 1), some .pass]

example : ProgType.all.map (fun p => p.exampleHook?.bind (·.exit? 1)) = exits := by decide

example : socketLength? 60 14 0 = none ∧ socketLength? 60 14 1 = some 14 ∧
    socketLength? 60 14 72 = some 60 ∧ socketLength? 60 0 0x100000020 = some 32 := by decide
example : Hook.socketIndex.exit? 0 = some (.socketIndex 0) := by decide
example : Hook.classifier.exit? 0xffffffff = some .useDefault ∧
    Hook.directAction.exit? 0xffffffff = some .next ∧
    Hook.schedAction.exit? 0xffffffff = some .useDefault := by decide
example : (Hook.attach .tcxIngress).exit? 9 = some .next ∧
    (Hook.attach .netkitPeer).exit? 9 = some .invalidDrop := by decide
example : Hook.lwtIn.exit? 128 = some .reroute ∧ Hook.lwtOut.exit? 128 = some .pass ∧
    Hook.lwtXmit.exit? 7 = some .redirect ∧ Hook.seg6Local.exit? 128 = some .invalidDrop ∧
    (Hook.attach .flowDissector).exit? 129 = some .fallback := by decide
example : (Hook.attach .xdpDevmap).exit? 4 = some .invalidDrop ∧
    (Hook.attach .xdpCpumap).exit? 4 = some .redirect ∧
    (Hook.attach .xdp).exit? 3 = some .transmit := by decide
example : (Hook.attach .cgroupInetIngress).exit? 3 = none ∧
    (Hook.attach .cgroupInetEgress).exit? 2 = some (.egress false true) ∧
    (Hook.attach .cgroupInet6Bind).exit? 3 = some (.bind true true) ∧
    (Hook.attach .cgroupUnixRecvmsg).exit? 0 = none := by decide
example : (Hook.attach .skSkbStreamParser).exit? 0 = some .needMore ∧
    (Hook.attach .skSkbStreamParser).exit? 0xffffffea = some (.errorCode (-22)) ∧
    (Hook.attach .skSkbStreamVerdict).exit? 0 = some .drop := by decide
example : (Hook.attach .lsmMac).exit? 0xffffffff = some (.errorCode (-1)) ∧
    (Hook.attach .lsmMac).exit? 0xfffff000 = none ∧
    (Hook.attach .lsmCgroup).exit? 0 = some (.vote false) ∧
    Hook.lsmCgroupVoid.exit? 0 = none ∧ Hook.lsmBool.exit? 0 = some (.boolean false) := by decide
example : (Hook.attach .traceKprobeSession).exit? 0 = some (.session true) ∧
    (Hook.attach .traceIter).exit? 1 = some .retry ∧
    (Hook.attach .modifyReturn).exit? 0 = some .proceed ∧
    (Hook.attach .modifyReturn).exit? 5 = some (.overrideValue 5) ∧
    Hook.tracepoint.exit? 2 = some (.record false) ∧
    (Hook.attach .perfEvent).exit? 2 = some (.record true) := by decide

example : (Hook.attach .cgroupInetIngress).exit? 0x100000001 = none ∧
    (Hook.attach .traceFentry).exit? 0x100000000 = none := by decide

private def permits (hook : Hook) (e : Event) : Bool :=
  Profile.permits { hook } e

example : permits (.attach .xdpDevmap) (.read 20 4 (.scalar 4)) = true ∧
    permits (.attach .xdp) (.read 20 4 (.scalar 4)) = false ∧
    permits (.attach .xdp) (.read 0 4 (.scalar 4)) = false ∧
    permits (.attach .xdp) (.read 0 8 (.ref 4)) = false := by decide
example : permits .directAction (.write 8 4 (.scalar 2)) = true ∧
    permits .socketFilter (.write 8 4 (.scalar 2)) = false ∧
    permits .socketFilter (.read 76 4 (.ref 0)) = false ∧
    permits .directAction (.write 8 4 (.scalar 0x100000000)) = false := by decide
example : permits (.attach .cgroupGetsockopt) (.write 36 4 (.scalar 0)) = true ∧
    permits (.attach .cgroupSetsockopt) (.write 36 4 (.scalar 0)) = false ∧
    permits (.attach .cgroupInet4Connect) (.write 4 4 (.scalar 5)) = true ∧
    permits (.attach .cgroupInet6Connect) (.write 4 4 (.scalar 5)) = false := by decide
example : permits .rawWritable (.read 0 8 (.ref 3)) = true ∧
    permits .rawWritable (.write 0 8 (.ref 3)) = false ∧
    field? [.rw "unaligned" 3] 3 4 = none := by decide

private def dynamic : Profile :=
  { hook := .attach .traceFentry, gplCompatible := true, sleepable := true, jitKfunc := true,
    resolve := fun c => if c = .kfunc 7 23 then some { maySleep := true } else none }

example : dynamic.allows (.kfunc 7 23) = true ∧ dynamic.allows (.kfunc 8 23) = false ∧
    dynamic.allows (.helper 23) = false ∧
    { dynamic with sleepable := false }.allows (.kfunc 7 23) = false ∧
    { dynamic with gplCompatible := false }.allows (.kfunc 7 23) = false ∧
    { dynamic with jitKfunc := false }.allows (.kfunc 7 23) = false := by decide
example : { SocketFilter.profile with resolve := onlyHelper 44 }.allows (.helper 44) = false ∧
    { Xdp.profile with resolve := onlyHelper 0 }.allows (.helper 0) = false ∧
    { Xdp.profile with resolve := onlyHelper 212 }.allows (.helper 212) = false := by decide

private def xdpRun (events : List Event) (word : UInt64) : Option (Option UInt32 × Verdict) :=
  (invoke? Xdp.profile Xdp.handle (Xdp.initial 64 8 0) events word).map
    fun (s, v) => (s.host, v)

example : xdpRun [.read 12 4 (.scalar 8), .call (.helper 23) [.scalar 9, .scalar 0] (.scalar 4)]
    4 = some (some 9, .redirect) := by decide
example : xdpRun [.call (.helper 23) [.scalar 9, .scalar 1] (.scalar 0)] 0 =
    some (none, .aborted) := by decide
example : xdpRun [.read 12 4 (.scalar 9)] 2 = none ∧
    xdpRun [.write 12 4 (.scalar 9)] 2 = none ∧
    xdpRun [.call (.helper 23) [.scalar 9, .scalar 1] (.scalar 4)] 4 = none := by decide

private def socketRun :=
  invoke? SocketFilter.profile SocketFilter.handle (SocketFilter.initial 72 1000)
    [.read 0 4 (.scalar 72), .call (.helper 47) [] (.scalar 1000),
     .write 48 4 (.scalar 1000), .read 48 4 (.scalar 1000)] 32

example : socketRun.map (fun (s, v) => (s.ctx 48, v)) =
    some (some (.scalar 1000), .capture 32) := by decide

example : (invoke? Fentry.profile Fentry.handle (Fentry.initial 42)
    [.read 0 8 (.scalar 42), .call (.helper 185) [] (.scalar 1)] 0).map Prod.snd =
    some .ignored := by decide

end Silmaril.Machine.BPF.Programs
