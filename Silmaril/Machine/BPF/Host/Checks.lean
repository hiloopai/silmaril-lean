module

import Silmaril.Machine.BPF.Host.Thms

/-! Wire programs and failure vectors. No external host is used. -/

namespace Silmaril.Machine.BPF.Host
open Programs
variable {α : Type}

/-- LDXW R1, [R1+12], MOV64 R2, 0, CALL 23, EXIT. -/
private def redirect : List ISA.Byte :=
  [0x61, 0x11, 12, 0, 0, 0, 0, 0,
   0xb7, 0x02, 0, 0, 0, 0, 0, 0,
   0x85, 0, 0, 0, 23, 0, 0, 0,
   0x95, 0, 0, 0, 0, 0, 0, 0]

private def redirectResult :=
  (runBytes xdp redirect 4 (Xdp.initial 64 7 0)).toOption.map
    (fun r => (r.host.host, r.events, r.word, r.verdict))

example : redirectResult = some (some 7, [.read 12 4 (.scalar 7),
    .call (.helper 23) [.scalar 7, .scalar 0] (.scalar 4)], 4, .redirect) := by
  decide +kernel

private def wire (a : Adapter α) (code : Code) (host : State α) :=
  runBytes a (ISA.Extended.toBytes .little code) code.length host

private def uidFilter : Code :=
  [.core (.alu .w64 .mov 6 (.reg 1)), .helper 47, .core (.store .w 6 48 (.reg 0)),
   .core (.load .w 0 6 48), .core .exit]

example : (wire socketFilter uidFilter (SocketFilter.initial 72 31)).toOption.map
    (fun r => (r.events, r.host.ctx 48, r.verdict)) =
    some ([.call (.helper 47) [] (.scalar 31), .write 48 4 (.scalar 31), .read 48 4 (.scalar 31)],
      some (.scalar 31), .capture 31) := by decide +kernel

private def entry : Code :=
  [.core (.load .dw 6 1 0), .helper 185, .core (.alu .w64 .sub 0 (.imm 1)), .core .exit]

example : (wire fentry entry (Fentry.initial 42)).toOption.map
    (fun r => (r.vm.regs 6, r.events, r.verdict)) =
    some (some 42, [.read 0 8 (.scalar 42), .call (.helper 185) [] (.scalar 1)], .ignored) := by
  decide +kernel

/-- A synthetic BTF function in object 80. It reads the latest VM store and
sets a field that the VM subsequently reloads. No kernel identity is assumed. -/
private def kcall : Adapter UInt32 :=
  { profile := { SocketFilter.profile with
      gplCompatible := true, jitKfunc := true
      resolve := fun c => if c = .kfunc 80 23 then some {} else none }
    objectAt := fun i => if i = 2 then some 80 else none
    signature := fun _ => some ⟨true, 0⟩
    handle := fun _ _ s => do
      let .scalar n ← s.ctx 48 | none
      return (.scalar n, { s with ctx := s.ctx.put 48 (.scalar (n + 1)) }) }

private def kcode (index : ISA.Off) : Code :=
  [.core (.alu .w64 .mov 6 (.reg 1)), .core (.store .w 1 48 (.imm 18)),
   .core (.store .w 10 (-4) (.imm 3)), .kfunc ⟨23, index⟩,
   .core (.load .w 2 10 (-4)), .core (.load .w 0 6 48),
   .core (.alu .w64 .add 0 (.reg 2)), .core .exit]

example : (wire kcall (kcode 2) (SocketFilter.initial 72 31)).toOption.map
    (fun r => (r.events, r.verdict)) =
    some ([.write 48 4 (.scalar 18), .call (.kfunc 80 23) [] (.scalar 18),
      .read 48 4 (.scalar 19)], .capture 22) := by decide +kernel

private def failure : Except Error (Result α) → Option Error
  | .ok _ => none
  | .error err => some err

private def kfail (a : Adapter UInt32) (index : ISA.Off) :=
  failure (wire a (kcode index) (SocketFilter.initial 72 31))

example : kfail kcall 0 = some (.vm (.rejected .external)) ∧
    kfail kcall (-1) = some .encoding ∧
    kfail { kcall with profile := { kcall.profile with jitKfunc := false } } 2 =
      some (.vm (.rejected .external)) := by decide +kernel

example : failure (runBytes xdp redirect 3 (Xdp.initial 64 7 0)) = some .fuel ∧
    failure (runBytes xdp (redirect ++ [0]) 4 (Xdp.initial 64 7 0)) = some .encoding := by
  decide +kernel

private def deny (code : Code) := failure (wire xdp code (Xdp.initial 64 7 0))

example : deny [.core (.store .w 1 12 (.imm 9))] = some (.vm (.ub .unwritable)) ∧
    deny [.core (.load .h 0 1 12)] = some .observation ∧
    deny [.core (.load .dw 0 1 0)] = some .observation ∧
    deny [.core (.load .w 0 1 20)] = some (.vm (.ub .unreadable)) ∧
    deny [.core (.load .w 6 1 0), .core (.load .w 0 6 0)] =
      some (.vm (.ub .unreadable)) := by decide +kernel

example : deny [.helper 47] = some (.vm (.rejected .external)) ∧
    deny [.helper 23] = some (.vm (.rejected .external)) ∧
    deny [.core (.alu .w64 .mov 0 (.imm 2)), .core .exit, .core (.loadAbs .w 0)] =
      some .encoding := by decide +kernel

example : failure (wire fentry [.helper 185, .core .exit] (Fentry.initial 42)) = some .verdict ∧
    failure (wire fentry [.core (.alu .w64 .mov 1 (.imm 0)), .helper 185] (Fentry.initial 42)) =
      some (.vm (.rejected .external)) := by decide +kernel

/-- Compare XDP's symbolic packet boundaries and branch on length. -/
private def checkLength : Code :=
  [.core (.load .w 2 1 0), .core (.load .w 3 1 4), .core (.alu .w64 .sub 3 (.reg 2)),
   .core (.alu .w64 .mov 0 (.imm 1)), .core (.jump .w64 .lt 3 (.imm 14) 1),
   .core (.alu .w64 .mov 0 (.imm 2)), .core .exit]

example : (wire xdp checkLength (Xdp.initial 13 7 0)).toOption.map Result.verdict = some .drop ∧
    (wire xdp checkLength (Xdp.initial 14 7 0)).toOption.map Result.verdict = some .pass := by
  decide +kernel

example : kfail { kcall with objectAt := fun _ => some 81 } 2 = some (.vm (.rejected .external)) ∧
    kfail { kcall with signature := fun _ => none } 2 = some (.vm (.rejected .external)) ∧
    kfail { kcall with handle := fun _ _ s => some (.ref 1, s) } 2 =
      some (.vm (.rejected .external)) := by decide +kernel

private def overwritten : Code :=
  [.core (.store .w 1 48 (.imm (-1))), .core (.load .w 0 1 48), .core .exit]

example : (wire socketFilter overwritten (SocketFilter.initial 64 1)).toOption.map
    (fun r => (r.host.ctx 48, r.word)) = some (some (.scalar 0xffffffff), 0xffffffff) := by
  decide +kernel

private def overlap : Adapter Unit :=
  { fentry with profile := { fentry.profile with schema := [.ro "a" 0 .u64, .ro "b" 4] } }

example : failure (wire overlap entry (Fentry.initial 42)) = some .layout ∧
    failure (runBytes xdp redirect 4 (Xdp.initial 0x80000000 7 0)) = some .layout := by
  decide +kernel

/-- Read one initialized field and return an in-profile word at every hook.
Dynamic layouts use a sample slot. The test checks the emitted value, not
just the ability to decode the program. -/
private def readsField (hook : Hook) : Bool :=
  let p : Profile := { hook, schema := [.ro "slot" 8 .u64] }
  match (layout p).head? with
  | none => false
  | some f =>
      let v := if f.kind.accepts (.scalar 9) then Value.scalar 9 else .ref 9
      let a : Adapter Unit := { profile := p, handle := fun _ _ _ => none }
      let s : State Unit := ⟨fun o => if o = f.offset then some v else none, ()⟩
      let size := if f.kind.width = 8 then ISA.Size.dw else .w
      let ret : ISA.Imm := if hook.contract.returns = .mustPass then 1 else 0
      let code := [.core (.load size 2 1 (.ofNat 16 f.offset)),
                   .core (.alu .w64 .mov 0 (.imm ret)), .core .exit]
      (wire a code s).toOption.any (fun r => r.events == [.read f.offset f.kind.width v])

example (h : Hook) : readsField h = true := by
  cases h with
  | attach k => cases k <;> decide +kernel
  | _ => decide +kernel

end Silmaril.Machine.BPF.Host
