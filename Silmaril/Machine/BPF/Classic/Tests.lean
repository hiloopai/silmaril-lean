module

public import Silmaril.Machine.BPF.Classic.Thms

/-! Closed kernel computations for the classic interpreter and verifier. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Classic.Tests

/-- The two paths reaching the load must both write slot 15. -/
def diamond (writeBoth : Bool) : Program :=
  #[.loadLen .x, .jump .eq .x 0 2, .store .a 15, .ja 1,
    if writeBoth then .store .x 15 else .txa, .loadMem .a 15, .retA]

theorem both_paths :
    verify (diamond true) = true ∧
    eval (diamond true) {} = .halt (.ret 0) ∧
    eval (diamond true) { packet := #[7] } = .halt (.ret 1) := by decide +kernel

theorem missing_write :
    verify (diamond false) = false ∧
    eval (diamond false) { packet := #[7] } = .ub .uninitialized := by decide +kernel

/-- Dead instructions still undergo operand checks. Linux also propagates
scratch initialization across RET, but resets its fallthrough mask at JA. -/
theorem dead_code :
    verify #[.retK 0, .loadMem .x 0, .retA] = false ∧
    verify #[.ja 1, .loadMem .x 0, .retA] = true ∧
    verify #[.ja 1, .store .x 16, .retA] = false := by decide +kernel

theorem control_rejected :
    verify #[] = false ∧ verify #[.neg] = false ∧
    verify #[.ja 0xffffffff, .retA] = false ∧
    verify #[.jump .eq (.k 0) 0 1, .retA] = false ∧
    eval #[.ja 0xffffffff, .retA] {} = .ub .badPC := by decide +kernel

theorem bad_immediates :
    verify #[.alu .div (.k 0), .retA] = false ∧
    verify #[.alu .mod (.k 0), .retA] = false ∧
    verify #[.alu .lsh (.k 32), .retA] = false ∧
    verify #[.alu .rsh (.k 32), .retA] = false ∧
    eval #[.alu .div (.k 0), .retA] {} = .ub .operand := by decide +kernel

theorem zero_x :
    verify #[.alu .div .x, .retK 9] = true ∧
    eval #[.alu .div .x, .retK 9] {} = .halt (.drop .zeroDivisor) ∧
    eval #[.alu .mod .x, .retK 9] {} = .halt (.drop .zeroDivisor) := by decide +kernel

def arithmetic : Program :=
  #[.loadImm .a 0xffffffff, .alu .add (.k 2), .neg, .alu .sub (.k 1),
    .alu .mul (.k 2), .loadImm .x 33, .alu .rsh .x, .alu .lsh .x,
    .alu .and (.k 15), .alu .or (.k 1), .alu .xor (.k 3), .tax,
    .loadImm .a 53, .alu .mod .x, .alu .div (.k 2), .retA]

-- X becomes 14. The final result is (53 % 14) / 2.
theorem arithmetic_result :
    verify arithmetic = true ∧ eval arithmetic {} = .halt (.ret 5) := by decide +kernel

def unsigned : Program :=
  #[.loadImm .a 0x80000000, .jump .gt (.k 1) 0 3,
    .jump .ge (.k 0x80000000) 0 2, .jump .set (.k 0x80000000) 0 1, .retA, .retK 0]

theorem unsigned_result :
    verify unsigned = true ∧ eval unsigned {} = .halt (.ret 0x80000000) := by decide +kernel

def headers : Env :=
  { packet := #[0x12, 0x34, 0x56, 0x78], headroom := #[0xab], macOffset := some (-1) }

theorem packet_edges :
    eval #[.loadAbs .w 0xfff00000, .retA] headers = .halt (.ret 0x12345678) ∧
    eval #[.loadAbs .h 0xffe00000, .retA] headers = .halt (.ret 0xab12) ∧
    eval #[.loadImm .x 1, .loadInd .w 0xffffffff, .retA] headers = .halt (.ret 0x12345678) ∧
    eval #[.loadAbs .w 1, .retK 1] headers = .halt (.drop .packet) ∧
    eval #[.loadAbs .b 0xffe00000, .retK 1] {} = .halt (.drop .packet) := by decide +kernel

theorem msh_preserves_a :
    eval #[.loadImm .a 7, .loadMsh 0, .alu .add .x, .retA] headers =
      .halt (.ret 15) := by decide +kernel

theorem ancillary_edges :
    verify #[.loadAbs .h 0xfffff001, .retA] = false ∧
    eval #[.loadAbs .b 0xfffff014, .retA] { mark := 0x12345678 } = .halt (.ret 0x12345678) ∧
    eval #[.loadImm .a 7, .loadAbs .w 0xfffff008, .retK 1] {} = .halt (.ret 7) ∧
    eval #[.loadImm .a 5, .loadImm .x 3, .loadAbs .h 0xfffff028, .retA] {} = .halt (.ret 6) ∧
    eval #[.loadInd .b 0xfffff014, .retA] { mark := 7 } = .halt (.drop .packet) := by
  decide +kernel

/-- Use distinct values to check the selector order, helper arguments and PC. -/
def metadata : Env :=
  { protocol := 0x86dd, packetType := 3, device := some ⟨7, 8⟩,
    nlattr := fun a x => a + x, nlattrNest := fun a x => a - x,
    mark := 9, queue := 10, rxhash := 11, cpu := fun pc => BitVec.ofNat 32 pc,
    vlanTag := 12, vlanPresent := true, payloadOffset := 13,
    random := fun pc => BitVec.ofNat 32 (pc + 12), vlanTPID := 0x8100 }

def fieldProgram (n : Nat) : Program :=
  #[.loadImm .a 22, .loadImm .x 3, .loadAbs .b (0xfffff000 + BitVec.ofNat 32 (4 * n)), .retA]

theorem all_selectors :
    (List.range 16).all (fun n => verify (fieldProgram n)) = true ∧
    (List.range 16).map (fun n => eval (fieldProgram n) metadata) =
      [0x86dd, 3, 7, 25, 19, 9, 10, 8, 11, 2, 21, 12, 1, 13, 14, 0x8100].map
        (fun (v : Word) => Outcome.halt (.ret v)) := by decide +kernel

/-- Little-endian sock_filter records. Select EtherType IPv4 and the
first transport halfword 443, using the IPv4 header length. This vector
exercises addressing only. It does not validate the packet as IPv4 or TCP. -/
def frameFilter : List ISA.Byte :=
  [0x28, 0, 0, 0, 12, 0, 0, 0,        -- LDH [12]
   0x15, 0, 0, 4, 0, 8, 0, 0,         -- JEQ 0x0800
   0xb1, 0, 0, 0, 14, 0, 0, 0,        -- LDX MSH [14]
   0x48, 0, 0, 0, 14, 0, 0, 0,        -- LDH [X + 14]
   0x15, 0, 0, 1, 0xbb, 1, 0, 0,      -- JEQ 443
   0x06, 0, 0, 0, 96, 0, 0, 0,        -- RET 96
   0x06, 0, 0, 0, 0, 0, 0, 0]         -- RET 0

def frame (payload : List ISA.Byte) : Env :=
  { packet := (List.replicate 12 0 ++ [8, 0, 0x45] ++ List.replicate 19 0 ++ payload).toArray }

def checked (order : ISA.Endian) (bs : List ISA.Byte) (e : Env) : Option Outcome :=
  (checkBytes order bs).map (fun p => eval p e)

theorem bytecode_accept :
    checked .little frameFilter (frame [1, 0xbb]) = some (.halt (.ret 96)) := by decide +kernel

theorem bytecode_reject :
    checked .little frameFilter (frame [0, 80]) = some (.halt (.ret 0)) := by decide +kernel

theorem bytecode_short :
    checked .little frameFilter (frame [1]) = some (.halt (.drop .packet)) := by decide +kernel

/-- In a big-endian RET K, nonzero JT and JF are unused. -/
def looseReturn : List ISA.Byte := [0, 6, 1, 2, 0x80, 0, 0, 1]

theorem bytecode_host_order :
    ISA.Classic.fromBytes .big looseReturn = none ∧
    checked .big looseReturn {} = some (.halt (.ret 0x80000001)) ∧
    checked .little looseReturn {} = none := by decide +kernel

theorem malformed_bytecode :
    checked .little [6, 0, 0, 0, 7, 0, 0] {} = none ∧
    checked .little [6, 1, 0, 0, 7, 0, 0, 0] {} = none ∧
    checked .little [0x60, 0, 0, 0, 0, 0, 0, 0, 0x16, 0, 0, 0, 0, 0, 0, 0] {} = none := by
  decide +kernel

end Silmaril.Machine.BPF.Classic.Tests
