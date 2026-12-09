module

public import Silmaril.Machine.BPF.Translation.Thms

/-! Kernel-checked source verdicts and target exits. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Translation.Tests

def both (p : List ISA.Classic.Insn) (packet : Array ISA.Byte) (o : ISA.Endian := .little) :
    Classic.Outcome × Option Extended.Stop :=
  let e := flat packet
  let t := entry e { shared := () }
  let compiled : Option (List ISA.Extended.NoExternal) := compile p
  (Classic.eval p.toArray e, compiled.bind fun q =>
    (Extended.run { host := o, aligned := true } q Extended.noCalls (budget p.length) t).reason?)

def verdict (v : ISA.Imm) : Classic.Outcome × Option Extended.Stop :=
  (.halt (.ret v), some (.exit (v.setWidth 64)))

def drop (r : Classic.DropReason) : Classic.Outcome × Option Extended.Stop :=
  (.halt (.drop r), some (.exit 0))

/-- A two-byte protocol tag followed by a payload. The comparison jumps
over a two-slot constant return. LEN survives the legacy load. -/
def tagged : List ISA.Classic.Insn :=
  [.loadAbs .h 0, .jump .eq (.k 0x86dd) 1 0, .retK 0, .loadLen .a, .retA]

theorem protocol_tag :
    both tagged #[0x86,0xdd,7] = verdict 3 ∧
    both tagged #[0xdd,0x86] = verdict 0 ∧
    both tagged #[0x86] = drop .packet := by decide +kernel

/-- A must survive MSH. Both ends of the scratch region are live. -/
def indexed : List ISA.Classic.Insn :=
  [.loadImm .a 0xf0000000, .loadMsh 0, .store .a 15, .store .x 0, .loadImm .x 0,
   .loadMem .x 0, .loadInd .w 1, .loadMem .x 15, .alu .xor .x, .retA]

def data : Array ISA.Byte := #[0x41,0,0,0,0,0x12,0x34,0x56,0x78]

theorem indexed_word :
    both indexed data = verdict 0xe2345678 ∧
    both indexed data .big = verdict 0xe2345678 ∧
    both indexed #[0x41] = drop .packet ∧ both indexed #[] = drop .packet := by decide +kernel

theorem wrapped_offsets :
    both [.loadImm .x 0xffffffff, .loadInd .b 1, .retA] #[42] = verdict 42 ∧
    both [.loadImm .x 0xfff00000, .loadInd .b 0, .retA] #[42] = drop .packet := by decide +kernel

def division (op : ISA.Classic.Alu) : List ISA.Classic.Insn :=
  [.loadLen .x, .loadImm .a 7, .alu op .x, .alu .add (.k 1), .retA]

theorem divisor :
    both (division .div) #[] = drop .zeroDivisor ∧
    both (division .mod) #[] = drop .zeroDivisor ∧
    both (division .div) #[0,0] = verdict 4 ∧
    both (division .mod) #[0,0] = verdict 2 := by decide +kernel

theorem initialization_and_shifts :
    both [.alu .add .x, .retA] #[] = verdict 0 ∧
    both [.loadImm .a 33, .tax, .loadImm .a 0x80000001, .alu .lsh .x, .neg, .retA] #[] =
      verdict 0xfffffffe := by decide +kernel

/-- JA skips the six-slot MSH, then the false arm skips a guarded division. -/
theorem relocated :
    both [.ja 1, .loadMsh 1, .jump .ge (.k 0x80000000) 0 1, .alu .div .x, .retK 0xffffffff]
      #[] = verdict 0xffffffff := by decide +kernel

/-- Independent little-endian sock_filter and big-endian bpf_insn slots.
The true arm skips the JA and both slots of RET K. -/
def taggedLE : List ISA.Byte := [
  0x28,0,0,0,0,0,0,0,
  0x15,0,1,0,0xdd,0x86,0,0,
  0x06,0,0,0,0,0,0,0,
  0x80,0,0,0,0,0,0,0,
  0x16,0,0,0,0,0,0,0]

def taggedBE : List ISA.Byte := [
  0xbc,0x91,0,0,0,0,0,0,
  0xb4,0x00,0,0,0,0,0,0,
  0xb4,0x70,0,0,0,0,0,0,
  0x28,0x00,0,0,0,0,0,0,
  0x16,0x00,0,3,0,0,0x86,0xdd,
  0x05,0x00,0,0,0,0,0,0,
  0xb4,0x00,0,0,0,0,0,0,
  0x95,0x00,0,0,0,0,0,0,
  0xbc,0x09,0,0,0,0,0,0,
  0x95,0x00,0,0,0,0,0,0]

theorem protocol_bytes :
    ISA.Classic.fromBytes .little taggedLE = some tagged ∧
    compileBytes .little .big taggedLE = some taggedBE ∧
    ISA.Extended.fromBytes .big .linux618 (features tagged) taggedBE = some (emit tagged) ∧
    ISA.Extended.fromBytes .big .linux618 .disabled taggedBE = none := by decide +kernel

theorem wire_verdict :
    Classic.checkBytes .little taggedLE = some tagged.toArray ∧
    (Extended.runBytes { host := .big } .linux618 (features tagged) taggedBE Extended.noCalls
      (budget tagged.length) (entry (flat #[0x86,0xdd,7]) { shared := () })).reason? =
        some (.exit 3) := by decide +kernel

/-- STX M[15], LD M[15], RET A. Check signed FP displacement and
register nibble order in little-endian target code. -/
theorem scratch_bytes :
    compileBytes .big .little
      [0,0x03,0,0,0,0,0,15, 0,0x60,0,0,0,0,0,15, 0,0x16,0,0,0,0,0,0] =
      some [0xbc,0x19,0,0,0,0,0,0, 0xb4,0,0,0,0,0,0,0, 0xb4,7,0,0,0,0,0,0,
            0x63,0x7a,0xc0,0xff,0,0,0,0, 0x61,0xa0,0xc0,0xff,0,0,0,0,
            0x95,0,0,0,0,0,0,0] := by decide +kernel

theorem strict_bytes :
    compileBytes .little .little [6,0,0,0,1,0,0] = none ∧
    compileBytes .little .little [6,0,1,0,1,0,0,0] = none := by decide +kernel

theorem rejected :
    accepts [] = false ∧ accepts [.tax] = false ∧
    accepts [.ja 0xffffffff, .retA] = false ∧
    accepts [.alu .div (.k 0), .retA] = false ∧
    accepts [.alu .mod (.k 0), .retA] = false ∧
    accepts [.alu .lsh (.k 32), .retA] = false ∧
    accepts [.store .a 16, .retA] = false ∧
    accepts [.jump .eq .x 1 0, .store .a 0, .loadMem .x 0, .retA] = false ∧
    accepts [.loadAbs .w 0xfffff000, .retA] = false ∧
    accepts [.loadMsh 0xfff00000, .retA] = false := by decide +kernel

end Silmaril.Machine.BPF.Translation.Tests
