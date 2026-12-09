module

public import Silmaril.Machine.BPF.CallSafety.Defs
public import Silmaril.Machine.BPF.MapBridge.Defs

/-! A single fixed map, with a key supplied as the entry context. -/

@[expose] public section
namespace Silmaril.Machine.BPF.CallSafety
open Extended ISA ISA.Extended

def lookupSig (m : Maps.State) : Signature :=
  ⟨[(0, .exact MapBridge.handle), (1, .region m.spec.keySize.toNat)], .nullable m.width⟩

/-- The only binding is Linux helper 1, bpf_map_lookup_elem. -/
def lookupPolicy (m : Maps.State) : Policy Imm KfuncId :=
  ⟨.region m.spec.keySize.toNat, fun id => if id = .inl 1 then some (lookupSig m) else none⟩

/-- Check the CPU, map family and byte lengths of stored values. A missing lane
is a miss in MapBridge. This condition does not validate map creation. -/
def lookupReady (m : Maps.State) (cpu : Nat) : Bool :=
  decide (cpu < m.cpus) && (m.spec.isHash || m.spec.isArray) &&
    m.table.all fun row => row.2.all fun v => v.length == m.width

def lookupEnv (m : Maps.State) (cpu : Nat) : Environment Imm KfuncId Maps.State :=
  fun req reply => req.world.shared = m ∧ reply = MapBridge.oracle cpu req

/-- The synthetic handle is already bound. On a hit read a word, on a miss return zero. -/
def lookupWord : Program Imm KfuncId :=
  [.core (.alu .w64 .mov 2 (.reg 1)), .core (.wide 1 (.literal MapBridge.handle)),
   .helper 1, .core (.jump .w64 .eq 0 (.imm 0) 1), .core (.load .w 0 0 0), .core .exit]

end Silmaril.Machine.BPF.CallSafety
