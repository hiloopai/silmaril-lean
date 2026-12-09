# Linux BPF programs

This model describes one invocation of a program at a selected Linux v6.18 hook. It
checks a finite transcript of context accesses and host calls and interprets the
exit word. The program, execution engine and caller can be developed independently.
[RFC 9669](https://www.rfc-editor.org/rfc/rfc9669.html) specifies the instruction
set. Linux supplies the hook, context and helper conventions used here.

Import [Programs.Defs](../../../Silmaril/Machine/BPF/Programs/Defs.lean) for executable
definitions and [Programs.Thms](../../../Silmaril/Machine/BPF/Programs/Thms.lean)
for proofs. Names below are in `Silmaril.Machine.BPF.Programs`. Only Lean core is
required. With the root project's pinned dependencies installed, run

```sh
lake build --wfail +Silmaril.Machine.BPF.Programs.Checks
lake env leanchecker --fresh Silmaril.Machine.BPF.Programs.Checks
```

## Choosing a hook

[Inventory](../../../Silmaril/Machine/BPF/Programs/Inventory.lean) gives both directions
of the program and attach codecs. Unknown numbers decode to `none`. Program 0
is `UNSPEC`. Attach 0 is **ingress**, even though Linux also uses zero in some
load requests that have no expected attach kind. `Hook.attachType?` describes a
named attach or link kind and is separate from the load attributes. For example,
perf-backed probes and tracepoints can share a link kind with perf events.
For struct-ops the expected attach field at load time can be a member index.
A caller must select a hook that matches its program type, target and mode.

[Hooks](../../../Silmaril/Machine/BPF/Programs/Hooks.lean) assigns a program,
context and return rule to all 58 named attach kinds and additional calling
conventions. `has_hook` proves coverage of precisely the 32 non-sentinel program
types. `exampleHook?` selects one witness, without asserting availability on a
particular kernel.

| UAPI program IDs | Program-visible context | Local return observation |
|---|---|---|
| 1 socket filter | `__sk_buff` | Reject or cap captured length, or reuseport socket index |
| 2 kprobe, 5 tracepoint, 7 perf event | x86-64 registers, event record or perf data | Event-array low bit, perf overflow nonzero, ignored multi-probe result or session entry decision |
| 3 scheduler classifier, 4 scheduler action | `__sk_buff` | Class ID, direct action, configured default, TCX or netkit action |
| 6 XDP | `xdp_md` | Ordinary, devmap and cpumap action sets |
| 8 cgroup SKB, 9 cgroup sock, 13 sock ops | `__sk_buff`, `bpf_sock`, `bpf_sock_ops` | Local vote, egress congestion bit, separate socket-ops reply field |
| 10, 11, 12, 19 LWT | `__sk_buff` | In, out, transmit and SEG6 local differ on reroute and redirect |
| 14 SK_SKB, 16 SK_MSG | `__sk_buff` or `sk_msg_md` | Signed parser length, need more data or error, otherwise SK verdict |
| 15 cgroup device, 18 socket address, 23 sysctl, 25 socket option | Device, address, sysctl or option record | Vote, bind flag, mandatory pass for receive/name hooks |
| 17, 24 raw tracepoint | Raw argument slots | Ignored result, with a buffer reference at slot zero for the writable variant |
| 20 LIRC mode 2 | 32-bit sample | Ignored result |
| 21 SK_REUSEPORT, 30 SK_LOOKUP | Reuseport or lookup record | SK verdict, with any socket selection left to the host |
| 22 flow dissector | `__sk_buff` with flow-keys reference | Success, failure or standard dissector fallback |
| 26 tracing | BTF or iterator record | Fentry/fexit zero, raw TP ignored, modify-return override, iterator retry |
| 27 struct ops, 28 EXT | Target signature | Scalar word for interpretation by the target |
| 29 LSM | BTF arguments | MAC errno, boolean or void, cgroup vote or mandatory pass for void |
| 31 syscall, 32 netfilter | Caller buffer or `bpf_nf_ctx` | Low 32-bit result or drop/accept |

[ReturnRule.eval](../../../Silmaril/Machine/BPF/Programs/Returns.lean) observes
the low 32 bits for packet actions, classification and signed errno. Small
bounded votes, SK/NF verdicts, sessions, iterators and zero-only rules use
canonical full-word inputs. Modify-return and target values retain all 64 bits.
`none` means outside the profile. A defined invalid-action drop is distinct
from `none`. `socketLength?` models successful trimming subject to the caller's
minimum and the available length.

These are individual contributions. A vote need not determine the caller's
ultimate result. In particular, release and notification hooks may ignore it.
Prior LSM results, cgroup return overrides, multi-program aggregation, session
return callbacks, delivery, and effects such as SK redirection or setsockopt
consumption after a change to `optlen` are outside this observation. Struct-ops
pointer/void returns and the replaced function's behavioral contract require a
target-specific model.

## Environment and proof boundary

* [Hook.fields](../../../Silmaril/Machine/BPF/Programs/Context.lean) selects
  whole fields at byte offsets in the program-visible ABI. Only aligned accesses
  of the listed widths are admitted. Four-byte XDP pointer fields yield symbolic
  references. Only devmap has the egress field. Socket filters can write control
  words but lack direct packet references. Get/set socket options and IPv4/IPv6
  hooks have separate access rules. The writable raw tracepoint exposes a buffer
  through a read-only slot. Access to the referent is outside the field model.
* Static layouts are subsets for a non-offloaded x86-64 host. The adapter supplies
  a valid, non-overlapping `Profile.schema` for event-, signature- or caller-specific
  records and translated field values. Omitted fields fail lookup. Register and
  dynamic tracing slots are read-only in this profile. Narrow and overlapping
  accesses, byte order conversion, reference lifetimes, packet memory and kernel
  layout conversion are outside the model.
* [Profile](../../../Silmaril/Machine/BPF/Programs/Environment.lean) assumes an
  enabled hook. `helperName?` covers IDs 0–211, including reserved zero.
  Permission defaults to denied. `resolve` supplies the selected hook's allowlist
  and GPL/sleep requirements. `supports` adds bounds and selected family checks
  for XDP, socket operations, LIRC, reuseport and syscall helpers. EXT relies on
  the inherited target configuration. A kfunc uses an object/version token and
  nonzero BTF type ID and requires GPL compatibility and JIT support. Object
  identity, BTF registration, capabilities, configurations, signatures and
  remaining restrictions are host assumptions. Names alone never grant access.
* A `Handler` receives a callee, arguments and state with implicit context. It
  returns a result and updated state or declines the call. `invoke?` checks
  each event and the final word. An engine adapter must independently establish
  that its instructions produced those events and that word.
* `invoke_iff` relates executable replay to `Invocation` with the concrete
  effect relation. `invoke_context` forgets host state and allows arbitrary
  context changes at permitted calls. `invoke_permissions` forgets state
  entirely. Both preserve the transcript and verdict. These projections apply to
  every hook and are one-way. `simulate` lifts a user-supplied forward simulation
  to runs. `weaken` preserves invocations when permissions grow at a fixed hook.
  `frame` proves a read-only offset unchanged if permitted calls preserve it.

[Instances](../../../Silmaril/Machine/BPF/Programs/Instances.lean) includes a
linear XDP packet with a pending redirect index (helper 23), a full socket with
translated UID (47), and a one-argument fentry trampoline (185).
`xdp_redirect`, `xdp_frame`, `socket_length_preserved` and `socket_bounds`
cover effects and invariants. [Checks](../../../Silmaril/Machine/BPF/Programs/Checks.lean)
includes positive and negative transcripts. No kernel execution, loader, verifier,
ISA interpreter or correspondence proof with Linux C is included.

## Sources

Linux v6.18 is commit `7d0a66e4bb9081d75c82ec4957c50034cb0ea449`.
SHA-256 of [include/uapi/linux/bpf.h](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h) is
`49628b45af2056037022909e72d8a09487f0e1cf0c8d0e51c3e0de89ae62aa03`.
The [program-type guide](https://docs.ebpf.io/linux/program-type/) provides
background. Version-specific conventions follow the pinned sources below.

* [Program/context registration](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/bpf_types.h),
  [libbpf section conventions](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/tools/lib/bpf/libbpf.c),
  [return ranges and call constraints](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c),
  [syscall context and helpers](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/syscall.c).
* [Network access rules, socket trimming and XDP helpers](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/core/filter.c),
  [devmap](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/devmap.c), [cpumap](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/cpumap.c),
  [socket indices](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/core/sock_reuseport.c), [socket verdicts](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/core/skmsg.c),
  [stream parser](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/strparser/strparser.c), [flow dissection](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/core/flow_dissector.c).
* [TC classifier](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/sched/cls_bpf.c), [TC action](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/sched/act_bpf.c),
  [TC codes](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/pkt_cls.h), [netkit](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/drivers/net/netkit.c),
  [LWT](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/core/lwt_bpf.c), [SEG6](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/ipv6/seg6_local.c),
  [netfilter context](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/net/netfilter/nf_bpf_link.h) and [access](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/netfilter/nf_bpf_link.c).
* [Cgroups](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/cgroup.c), [LSM](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/bpf_lsm.c),
  [errno bound](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/err.h), [LIRC](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/drivers/media/rc/bpf-lirc.c).
* [Tracing](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/trace/bpf_trace.c), [program arrays](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/bpf.h),
  [perf events](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/events/core.c), [register layout](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/arch/x86/include/uapi/asm/ptrace.h),
  [perf context](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf_perf_event.h), [iterators](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/bpf_iter.c).
