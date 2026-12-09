module

public import Silmaril.Machine.BPF.Tail.Thms

/-! Pure, kernel-reduced vectors. Map handles and context addresses are synthetic. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Tail.Tests
open ISA.Extended (Concrete KfuncId)

def owner (e : Engine) : Owner :=
  { hook := .socketFilter, expectedAttach := 0, engine := e }

def spec : Maps.Spec := ⟨.progArray, 4, 4, 2, 0⟩

def array (e : Engine) (decl := spec) : Option (ProgArray 2) :=
  ProgArray.ofSpec? decl (owner e) fun i => if i.val = 0 then some 1 else none

theorem declarations : (array .interpreter).isSome ∧
    (array .interpreter { spec with kind := .array }).isNone ∧
    (array .interpreter { spec with keySize := 8 }).isNone ∧
    (array .interpreter { spec with valueSize := 8 }).isNone ∧
    (array .interpreter { spec with maxEntries := 0 }).isNone ∧
    (array .interpreter { spec with flags := 1 }).isNone := by decide +kernel

theorem wire : ISA.Extended.fromBytes .little .linux618 .all [0x85, 0, 0, 0, 12, 0, 0, 0] =
    some [.helper helperId] := by decide +kernel

def platform (src dst : List Concrete) (e := Engine.interpreter) : Platform 2 Nat where
  image i :=
    { owner := owner e, code := if i = 0 then src else dst,
      config := { mapFd := fun fd => if fd = 7 then some 99 else none } }
  arrays h := if h = 99 then array e else none
  ctx := 1000
  admit _ _ := true

def world : Extended.World Nat where
  shared := 4
  packet := [42]
  memory := fun i => if i = 1000 then .rw 0 else .unmapped

def mov (r : ISA.Reg) (v : ISA.Imm) : Concrete := .core (.alu .w64 .mov r (.imm v))

def attempt (index : Extended.Word) : List Concrete :=
  [.core (.wide 2 (.mapFd 7)), .core (.wide 3 (.literal index)), .helper 12]

def ret (x : ISA.Imm) : List Concrete := [mov 0 x, .core .exit]

def source (index : Extended.Word) : List Concrete :=
  [mov 6 7, .core (.store .b 10 (-1) (.imm 8)), .core (.store .b 1 0 (.imm 9))] ++
  attempt index ++ [.core (.load .b 0 10 (-1)), .core (.alu .w64 .add 0 (.reg 6)), .core .exit]

def check (p : Platform 2 Nat) (fuel := 12) :=
  invoke p Extended.noCalls fuel 0 world

-- The high half of R3 is ignored. The destination sees the context write.
def hit := platform (source 0x100000000) [.core (.load .b 0 1 0), .core .exit]

theorem transfer : (check hit).1 = ⟨1, 1, 1⟩ ∧ (check hit).2.reason? = some (.exit 9) ∧
    (check hit 6).2.reason? = none ∧ (check hit 6).2.state.pc = 0 ∧
    (check hit 6).2.state.regs 6 = none ∧
    (check hit 6).2.state.world.memory (Extended.frameBase 0 + 511) = .uninit ∧
    (check hit 6).2.state.world.packet = [42] ∧ (check hit 6).2.state.world.shared = 4 := by
  decide +kernel

-- A miss retains the stack and R6. Empty and out-of-range slots differ in cost.
def miss (i : Extended.Word) (e := Engine.interpreter) := platform (source i) (ret 2) e

theorem miss_cost : (check (miss 1)).1 = ⟨0, 1, 0⟩ ∧ (check (miss 1)).2.reason? = some (.exit 15) ∧
    (check (miss 1 .x86Indirect)).1 = ⟨0, 0, 0⟩ ∧
    (check (miss 2)).1 = ⟨0, 0, 0⟩ ∧ (check (miss 2)).2.reason? = some (.exit 15) := by
  decide +kernel

theorem void_result : (check (platform ([mov 0 1] ++ attempt 1 ++ [.core .exit]) [])).2.reason? =
    some (.fault (.ub (.uninitializedReg 0))) := by decide +kernel

-- With one count left, the empty slot determines whether the retry can transfer.
def retry (e : Engine) :=
  let src := [.core (.alu .w64 .mov 6 (.reg 1))] ++ attempt 1 ++
    [.core (.alu .w64 .mov 1 (.reg 6))] ++ attempt 0 ++ ret 1
  let p := platform src (ret 2) e
  run p Extended.noCalls 10 ⟨0, 32, 32⟩ (Extended.initial world p.ctx)

theorem last_count : (retry .interpreter).1 = ⟨0, 33, 32⟩ ∧
    (retry .interpreter).2.reason? = some (.exit 1) ∧
    (retry .x86Indirect).1 = ⟨1, 33, 33⟩ ∧
    (retry .x86Indirect).2.reason? = some (.exit 2) := by decide +kernel

-- A transfer from 0 to 1 followed by self-transfers reaches the exact bound.
def cycle := platform (attempt 0 ++ ret 1) (attempt 0 ++ ret 2)

set_option maxRecDepth 8192 in
theorem bound_attained : (check cycle 104).1 = ⟨1, 33, 33⟩ ∧
    (check cycle 104).2.reason? = some (.exit 2) := by decide +kernel

def rejected (p : Platform 2 Nat) : Bool :=
  (check p).2.reason? == some (.fault (.rejected .external))

theorem restrictions : rejected { hit with admit := fun _ _ => false } ∧
    rejected { hit with arrays := fun _ => none } ∧
    rejected { hit with arrays := fun _ => array .x86Indirect } ∧
    rejected { hit with image := fun i =>
      { hit.image i with owner := { owner .interpreter with expectedAttach := i.val.toUInt32 } } } ∧
    rejected (platform (mov 1 0 :: attempt 0) []) ∧
    rejected (platform (.core (.localCall 0) :: attempt 0) []) := by decide +kernel

theorem missing_map_reg : (check (platform [.helper 12] [])).2.reason? =
    some (.fault (.ub (.uninitializedReg 2))) := by decide +kernel

-- The destination uses its own relocations. A kfunc numbered 12 remains external.
def otherCalls : Platform 2 Nat :=
  let p := platform (attempt 0) [.core (.wide 1 (.mapFd 7)), .kfunc ⟨12, 0⟩, .core .exit]
  { p with image := fun i => if i = 0 then p.image i else
      { p.image i with config := { mapFd := fun _ => some 10 } } }

def driver : Extended.Driver ISA.Imm KfuncId Nat := fun time req =>
  .returned ((req.args 0).getD 0 + BitVec.ofNat 64 time) req.world

theorem kfunc_time : (invoke otherCalls driver 6 0 world).2.reason? = some (.exit 14) := by decide +kernel

end Silmaril.Machine.BPF.Tail.Tests
