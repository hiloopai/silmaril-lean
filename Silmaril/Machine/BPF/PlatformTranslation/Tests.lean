module

public import Silmaril.Machine.BPF.PlatformTranslation.Thms

/-! Kernel-reduced classic, symbolic and relocated bytecode executions. -/

@[expose] public section
namespace Silmaril.Machine.BPF.PlatformTranslation.Tests

def both (p : List ISA.Classic.Insn) (e : Classic.Env) : Classic.Outcome × Option Extended.Stop :=
  (Classic.eval p.toArray e, (compile p).bind fun q =>
    (Extended.run { host := .big, aligned := true } q (host e) (budget p.length)
      (Translation.entry e { shared := () })).reason?)

def verdict (v : ISA.Imm) : Classic.Outcome × Option Extended.Stop :=
  (.halt (.ret v), some (.exit (v.setWidth 64)))

def packetDrop : Classic.Outcome × Option Extended.Stop := (.halt (.drop .packet), some (.exit 0))

def headers : Classic.Env :=
  { packet := #[0x12,0x34,0xab,0xcd], headroom := #[0x81,0x89],
    networkOffset := -1, macOffset := some (-2) }

/-- MAC-relative word straddles headroom and packet. IND wraps into the
network-relative window. Negative MSH reads an actual header byte. -/
theorem headers_and_wrap :
    both [.loadAbs .w 0xffe00000, .retA] headers = verdict 0x81891234 ∧
    both [.loadImm .x 0xffffffff, .loadInd .h 0xfff00001, .retA] headers = verdict 0x8912 ∧
    both [.loadImm .a 6, .loadMsh 0xfff00000, .alu .add .x, .retA] headers = verdict 42 ∧
    both [.loadAbs .w 0xffe00000, .retK 1] { headers with macOffset := none } = packetDrop ∧
    both [.loadMsh 4, .retK 1] headers = packetDrop := by decide +kernel

def fields : Classic.Env :=
  { protocol := 0x86dd, packetType := 5, device := some ⟨37, 0x1234⟩,
    nlattr := fun a x => a + x, nlattrNest := fun a x => a * x, mark := 0xffffffff,
    queue := 4, rxhash := 0x80000001, cpu := fun pc => .ofNat 32 (100 + pc),
    vlanTag := 0xabc, vlanPresent := true, payloadOffset := 9,
    random := fun pc => .ofNat 32 (200 + pc), vlanTPID := 0x8100 }

def field (k : ISA.Imm) : List ISA.Classic.Insn :=
  [.loadImm .a 9, .loadImm .x 3, .loadAbs .w (0xfffff000 + k), .retA]

/-- All sixteen selectors, in UAPI order. -/
theorem selectors :
    ((List.range 16).map (fun i => both (field (.ofNat 32 (4 * i))) fields)) =
      ([0x86dd,5,37,12,27,0xffffffff,4,0x1234,0x80000001,102,10,0xabc,1,9,202,0x8100]
        : List ISA.Imm).map verdict := by decide +kernel

/-- Missing device terminates with incoming A even if RET K follows. -/
theorem absent_device :
    both [.loadImm .a 0x80000001, .loadAbs .b 0xfffff008, .retK 41] {} = verdict 0x80000001 ∧
    both [.loadImm .a 17, .loadAbs .h 0xfffff01c, .retK 42] {} = verdict 17 := by decide +kernel

/-- The same offset bits select a field only for ABS. -/
theorem modes :
    both [.loadInd .b 0xfffff000, .retA] fields = packetDrop ∧
    both [.loadMsh 0xfffff000, .txa, .retA] { fields with
      networkOffset := -0xff000, packet := #[0x41] } = verdict 4 := by decide +kernel

/-- A taken branch skips eight slots. CPU and random see source indices
two and four. M[15] survives the second call. -/
def observations : List ISA.Classic.Insn :=
  [.jump .eq .x 1 0, .loadMsh 0, .loadAbs .w 0xfffff024, .store .a 15,
   .loadAbs .w 0xfffff038, .loadMem .x 15, .alu .add .x, .retA]

theorem original_pc : both observations fields = verdict 306 := by decide +kernel

/-- Big-endian input with unused fields set. Little-endian output uses
the arbitrary byte pattern 44 33 22 11 as a relocation fixture only. -/
def src : List ISA.Byte := [0,0x20,9,8,0xff,0xff,0xf0,0, 0,0x16,0,0,0,0,0,1]

def dst : List ISA.Byte := [
  0xbc,0x19,0,0,0,0,0,0,
  0xb4,0,0,0,0,0,0,0,
  0xb4,7,0,0,0,0,0,0,
  0xb4,1,0,0,0,0xf0,0xff,0xff,
  0xb4,2,0,0,5,0,0,0,
  0xbc,3,0,0,0,0,0,0,
  0xbc,0x74,0,0,0,0,0,0,
  0xb4,5,0,0,0,0,0,0,
  0x85,0,0,0,0x44,0x33,0x22,0x11,
  0x95,0,0,0,0,0,0,0]

theorem wire :
    ISA.Classic.fromBytes .big src = none ∧
    compileBytes .big .little 0x11223344 src = some dst ∧
    ISA.Extended.fromBytes .little .linux618 .disabled dst = none ∧
    (Extended.runBytes {} .linux618 features dst (install 0x11223344 fields Extended.noCalls)
      (budget 2) (Translation.entry fields { shared := () })).reason? =
        some (.exit 0x86dd) := by decide +kernel

theorem unbound :
    (Extended.runBytes {} .linux618 features dst Extended.noCalls
      (budget 2) (Translation.entry fields { shared := () })).reason? =
        some (.fault (.rejected .external)) := by decide +kernel

theorem rejected :
    compileBytes .big .little 0x11223344 (src.drop 1) = none ∧
    compile [.loadAbs .w 0xfffff040, .retA] = none ∧
    compile [.loadMem .a 0, .retA] = none ∧
    compile [.ja 1, .retA] = none := by decide +kernel

end Silmaril.Machine.BPF.PlatformTranslation.Tests
