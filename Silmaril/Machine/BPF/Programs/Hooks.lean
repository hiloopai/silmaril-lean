module

public import Silmaril.Machine.BPF.Programs.Inventory

/-! Single-invocation Linux hook profiles, independent of code and execution engines. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Programs

/-- A named UAPI attach kind or a calling convention that needs more information. -/
inductive Hook where
  | attach (kind : AttachType)
  | socketFilter | socketIndex | probe | tracepoint | rawTracepoint | rawWritable
  | classifier | directAction | schedAction | lwtIn | lwtOut | lwtXmit | seg6Local
  | lsmBool | lsmVoid | lsmCgroupVoid | freplace | syscall
  deriving DecidableEq, Repr

/-- Link kinds for perf-backed probes overlap. Absence here is distinct from UAPI number 0. -/
def Hook.attachType? : Hook → Option AttachType
  | .attach k => some k
  | .probe | .tracepoint => some .perfEvent
  | .lsmBool | .lsmVoid => some .lsmMac
  | .lsmCgroupVoid => some .lsmCgroup
  | _ => none

inductive Context where
  | skb | xdpMd | sock | sockAddr | sockOps | skMsgMd | cgroupDev | sysctl | sockopt
  | reuseportMd | skLookup | lircSample | nfCtx | ptRegs | eventRecord | perfEventData
  | rawArgs | writableRawArgs | btfArgs | iterRecord | replacementArgs | userBuffer
  deriving DecidableEq, Repr

inductive ReturnRule where
  | snaplen | socketIndex | eventArray | perfSample | ignored | zero | sessionEntry
  | classifier | directAction | schedAction | tcx | netkit
  | xdp | devmap | cpumap | lwtIn | lwtOut | lwtXmit | seg6Local | flow
  | vote | mustPass | egress | bind | streamLength | skVerdict | nfVerdict
  | modifyReturn | iterator | errno | boolean | target | syscall
  deriving DecidableEq, Repr

structure Contract where
  progType : ProgType
  context : Context
  returns : ReturnRule
  deriving DecidableEq, Repr

/-- Canonical profile for each attach kind. The LSM MAC default is an errno hook. -/
def AttachType.contract : AttachType → Contract
  | .cgroupInetIngress => ⟨.cgroupSkb, .skb, .vote⟩
  | .cgroupInetEgress => ⟨.cgroupSkb, .skb, .egress⟩
  | .cgroupInetSockCreate | .cgroupInet4PostBind | .cgroupInet6PostBind
  | .cgroupInetSockRelease => ⟨.cgroupSock, .sock, .vote⟩
  | .cgroupSockOps => ⟨.sockOps, .sockOps, .vote⟩
  | .skSkbStreamParser => ⟨.skSkb, .skb, .streamLength⟩
  | .skSkbStreamVerdict | .skSkbVerdict => ⟨.skSkb, .skb, .skVerdict⟩
  | .cgroupDevice => ⟨.cgroupDevice, .cgroupDev, .vote⟩
  | .skMsgVerdict => ⟨.skMsg, .skMsgMd, .skVerdict⟩
  | .cgroupInet4Bind | .cgroupInet6Bind => ⟨.cgroupSockAddr, .sockAddr, .bind⟩
  | .cgroupInet4Connect | .cgroupInet6Connect | .cgroupUnixConnect
  | .cgroupUdp4Sendmsg | .cgroupUdp6Sendmsg | .cgroupUnixSendmsg =>
      ⟨.cgroupSockAddr, .sockAddr, .vote⟩
  | .cgroupUdp4Recvmsg | .cgroupUdp6Recvmsg | .cgroupUnixRecvmsg
  | .cgroupInet4Getpeername | .cgroupInet6Getpeername | .cgroupUnixGetpeername
  | .cgroupInet4Getsockname | .cgroupInet6Getsockname | .cgroupUnixGetsockname =>
      ⟨.cgroupSockAddr, .sockAddr, .mustPass⟩
  | .lircMode2 => ⟨.lircMode2, .lircSample, .ignored⟩
  | .flowDissector => ⟨.flowDissector, .skb, .flow⟩
  | .cgroupSysctl => ⟨.cgroupSysctl, .sysctl, .vote⟩
  | .cgroupGetsockopt | .cgroupSetsockopt => ⟨.cgroupSockopt, .sockopt, .vote⟩
  | .traceRawTp => ⟨.tracing, .btfArgs, .ignored⟩
  | .traceFentry | .traceFexit => ⟨.tracing, .btfArgs, .zero⟩
  | .modifyReturn => ⟨.tracing, .btfArgs, .modifyReturn⟩
  | .traceIter => ⟨.tracing, .iterRecord, .iterator⟩
  | .lsmMac => ⟨.lsm, .btfArgs, .errno⟩
  | .lsmCgroup => ⟨.lsm, .btfArgs, .vote⟩
  | .xdp => ⟨.xdp, .xdpMd, .xdp⟩
  | .xdpDevmap => ⟨.xdp, .xdpMd, .devmap⟩
  | .xdpCpumap => ⟨.xdp, .xdpMd, .cpumap⟩
  | .skLookup => ⟨.skLookup, .skLookup, .skVerdict⟩
  | .skReuseportSelect | .skReuseportSelectOrMigrate => ⟨.skReuseport, .reuseportMd, .skVerdict⟩
  | .perfEvent => ⟨.perfEvent, .perfEventData, .perfSample⟩
  | .traceKprobeMulti | .traceUprobeMulti => ⟨.kprobe, .ptRegs, .ignored⟩
  | .traceKprobeSession | .traceUprobeSession => ⟨.kprobe, .ptRegs, .sessionEntry⟩
  | .structOps => ⟨.structOps, .btfArgs, .target⟩
  | .netfilter => ⟨.netfilter, .nfCtx, .nfVerdict⟩
  | .tcxIngress | .tcxEgress => ⟨.schedCls, .skb, .tcx⟩
  | .netkitPrimary | .netkitPeer => ⟨.schedCls, .skb, .netkit⟩

def Hook.contract : Hook → Contract
  | .attach k => k.contract
  | .socketFilter => ⟨.socketFilter, .skb, .snaplen⟩
  | .socketIndex => ⟨.socketFilter, .skb, .socketIndex⟩
  | .probe => ⟨.kprobe, .ptRegs, .eventArray⟩
  | .tracepoint => ⟨.tracepoint, .eventRecord, .eventArray⟩
  | .rawTracepoint => ⟨.rawTracepoint, .rawArgs, .ignored⟩
  | .rawWritable => ⟨.rawTracepointWritable, .writableRawArgs, .ignored⟩
  | .classifier => ⟨.schedCls, .skb, .classifier⟩
  | .directAction => ⟨.schedCls, .skb, .directAction⟩
  | .schedAction => ⟨.schedAct, .skb, .schedAction⟩
  | .lwtIn => ⟨.lwtIn, .skb, .lwtIn⟩
  | .lwtOut => ⟨.lwtOut, .skb, .lwtOut⟩
  | .lwtXmit => ⟨.lwtXmit, .skb, .lwtXmit⟩
  | .seg6Local => ⟨.lwtSeg6Local, .skb, .seg6Local⟩
  | .lsmBool => ⟨.lsm, .btfArgs, .boolean⟩
  | .lsmVoid => ⟨.lsm, .btfArgs, .ignored⟩
  | .lsmCgroupVoid => ⟨.lsm, .btfArgs, .mustPass⟩
  | .freplace => ⟨.ext, .replacementArgs, .target⟩
  | .syscall => ⟨.syscall, .userBuffer, .syscall⟩

/-- One witness for each program type that has an invocation. -/
def ProgType.exampleHook? : ProgType → Option Hook
  | .unspec => none
  | .socketFilter => some .socketFilter
  | .kprobe => some .probe
  | .schedCls => some .classifier
  | .schedAct => some .schedAction
  | .tracepoint => some .tracepoint
  | .xdp => some (.attach .xdp)
  | .perfEvent => some (.attach .perfEvent)
  | .cgroupSkb => some (.attach .cgroupInetIngress)
  | .cgroupSock => some (.attach .cgroupInetSockCreate)
  | .lwtIn => some .lwtIn
  | .lwtOut => some .lwtOut
  | .lwtXmit => some .lwtXmit
  | .sockOps => some (.attach .cgroupSockOps)
  | .skSkb => some (.attach .skSkbStreamParser)
  | .cgroupDevice => some (.attach .cgroupDevice)
  | .skMsg => some (.attach .skMsgVerdict)
  | .rawTracepoint => some .rawTracepoint
  | .cgroupSockAddr => some (.attach .cgroupInet4Connect)
  | .lwtSeg6Local => some .seg6Local
  | .lircMode2 => some (.attach .lircMode2)
  | .skReuseport => some (.attach .skReuseportSelect)
  | .flowDissector => some (.attach .flowDissector)
  | .cgroupSysctl => some (.attach .cgroupSysctl)
  | .rawTracepointWritable => some .rawWritable
  | .cgroupSockopt => some (.attach .cgroupSetsockopt)
  | .tracing => some (.attach .traceFentry)
  | .structOps => some (.attach .structOps)
  | .ext => some .freplace
  | .lsm => some (.attach .lsmMac)
  | .skLookup => some (.attach .skLookup)
  | .syscall => some .syscall
  | .netfilter => some (.attach .netfilter)

end Silmaril.Machine.BPF.Programs
