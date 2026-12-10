module

import Silmaril.X86.ABI.SysV.Contract.Thms
meta import Silmaril.X86.ABI.SysV.Contract.Defs

/-! Exercise both indexed clients through ABI.Contract, including invalid
ranges, aliasing, unspecified targets and indirect storage. -/

namespace Silmaril.X86.ABI.SysV.Contract.Examples

def policy : Policy := { unaliased := fun _ _ => True }

example (addr : Nat) : policy.writes addr := True.intro
def ctx : Context := ⟨0x1000, 0x2000, 1016, none⟩

def regs (fp : Locations) := fp.registers.known.map (fun r => (r.reg, r.bits.base, r.bits.size))
def mem (fp : Locations) := fp.memory.known.map (fun b => (b.base, b.size))

def mixed : Ty := .struct [.double, .int]
def pair : mixed.Value := (BitVec.ofNat 64 0x4000000000000000, BitVec.ofNat 32 37, ())
def ptr : Ty.pointer.Value := BitVec.ofNat 64 0xdead

def f : Fixed := ⟨{ named := [.pointer, .vector 16], result := some mixed }, rfl⟩
def fargs : Arguments f.val := ⟨(ptr, BitVec.ofNat 128 123, ()), ()⟩
def fresult : ReturnValue f.val := ⟨pair⟩

def input (field : Field f.val) (role : Role) :=
  (fixed policy).inputs f ctx fargs ⟨field, .read, role⟩

def output (field : Field f.val) (role : Role) :=
  (fixed policy).outputs f ctx fargs fresult ⟨field, .write, role⟩

def pointerField : Field f.val := .named ⟨0, by decide⟩
def vectorField : Field f.val := .named ⟨1, by decide⟩

#guard regs (input pointerField .address) == [(.gp .rdi, 0, 64)]
#guard (input pointerField .address).memory == .empty
#guard (input pointerField .pointee).memory == .unknown
#guard (output pointerField .pointee).memory == .unknown
#guard (output pointerField .address) == .empty
#guard (input .al .value) == .empty
#guard mem (input .link .address) == [(1016, 8)]
#guard regs (output .instructionPointer .address) == [(.rip, 0, 64)]
#guard regs (input vectorField .value) == [(.vector 0, 0, 64), (.vector 0, 64, 64)]
#guard regs (output .result .value) == [(.vector 0, 0, 64), (.gp .rax, 0, 64)]
#guard (RegRange.mk? width (.vector 0) 127 1).bind
  (input vectorField .value).overlapsReg == some true
#guard (RegRange.mk? width (.vector 0) 128 1).bind
  (input vectorField .value).overlapsReg == some false
#guard (ByteRange.mk? 0xdead 1).bind (input pointerField .pointee).overlapsMem == none

-- Hidden RDI and five named pointers exhaust the bank. The last pointer
-- spills. The subsequent mixed spill leaves XMM0 free for a double.
def big := Ty.struct [.pointer, .pointer, .pointer]
def v : Variadic := ⟨{ named := List.replicate 6 .pointer, result := some big
                       mode := .variadic [mixed, .double] }, rfl⟩
def vargs : Arguments v.val :=
  ⟨(ptr, ptr, ptr, ptr, ptr, ptr, ()), (pair, BitVec.ofNat 64 0, ())⟩
def vresult : ReturnValue v.val := ⟨(ptr, ptr, ptr, ())⟩
def query (phase : Phase) (field : Field v.val) (role : Role)
    (storage : Option Nat := some 512) : Locations :=
  (variadic policy).locations v { ctx with storage } vargs vresult phase
    ⟨field, direction phase, role⟩

#guard mem (query .before (.named ⟨5, by decide⟩) .address) == [(1024, 8)]
#guard mem (query .before (.extra ⟨0, by decide⟩) .value) == [(1032, 16)]
#guard regs (query .before (.extra ⟨1, by decide⟩) .value) == [(.vector 0, 0, 64)]
#guard regs (query .before .al .value) == [(.gp .rax, 0, 8)]
#guard regs (query .before .sret .address) == [(.gp .rdi, 0, 64)]
#guard regs (query .after .sret .address) == [(.gp .rax, 0, 64)]
#guard mem (query .after .sret .pointee) == [(512, 24)]
#guard query .after .sret .pointee == query .after .result .value
#guard (query .after .result .value none).memory == .unknown
#guard (query .after .sret .pointee (some (2^64 - 1))).memory == .unknown
#guard (query .after .sret .pointee none).registers == .empty
#guard (query .after .sret .address none).registers.complete
#guard (variadic policy).inputs v ctx vargs ⟨Field.al, .write, .value⟩ == .empty

-- The result buffer itself is known, but the pointers stored in it
-- have no ABI-specified targets.
#guard (query .after .result .pointee).memory == .unknown
#guard (query .after .sret .pointee).memory.complete

def wrapped := Ty.struct [.pointer]
def nested := Ty.struct [.array (.union [.int, wrapped]) 2]
def nestedSig : Signature :=
  { named := [wrapped], mode := .variadic [nested], result := some nested }
def nestedQuery (phase : Phase) (field : Field nestedSig) (role : Role) :=
  locations nestedSig ctx phase ⟨field, direction phase, role⟩

#guard regs (nestedQuery .before (.named ⟨0, by decide⟩) .value) == [(.gp .rdi, 0, 64)]
#guard (nestedQuery .before (.named ⟨0, by decide⟩) .pointee).memory == .unknown
#guard (nestedQuery .before (.extra ⟨0, by decide⟩) .pointee).memory == .unknown
#guard (nestedQuery .after (.extra ⟨0, by decide⟩) .pointee).registers == .empty
#guard (nestedQuery .after .result .pointee).memory == .unknown
#guard target (.struct [.array (.union [.int, .double]) 2]) == .empty

example : (nestedQuery .before (.named ⟨0, by decide⟩) .pointee).memory = .unknown := by
  decide +kernel

example (b : ByteRange) : (target nested).overlapsMem b = none :=
  target_overlap_unknown nested (by decide) b

def h : VaHandle [mixed] := ⟨{}, some ⟨8, 48, 1024, 4096⟩⟩
#guard mem (vaLocations h) == [(4144, 8), (4104, 8)]
#guard (vaLocations (vaEnd h)).memory == .unknown
#guard (slice ⟨0, 10, .register (.x87 1)⟩).registers.complete
#guard (slice ⟨0, 10, .register (.x87 8)⟩).registers == .unknown
#guard (slice ⟨0, 8, .register (.vector 0 60)⟩).registers == .unknown
#guard (slice ⟨0, 2, .memory (2^64 - 1)⟩).memory == .unknown

example (s : Variadic) (initial final : State) (k : Context)
    (args : Arguments s.val) (value : ReturnValue s.val)
    (ok : (variadic policy).Holds s initial k args final value) :
    readReturn s.val (k.call initial) final (resultTags _ value.value) = some value :=
  (holds_reads Subtype.val policy s initial final k args value ok).2

example : (slice ⟨0, 1, .register (.gp .rax)⟩).registers.complete = true := by decide

end Silmaril.X86.ABI.SysV.Contract.Examples
