module

public import Silmaril.X86.ABI.Bridge.Thms
public import Silmaril.X86.ABI.Bridge.SysV.Defs
public import Silmaril.X86.ABI.SysV.Contract.Thms
public import Silmaril.X86.Registers.ABI.Thms
import Silmaril.Proofs.X86.ABI.Bridge.SysV.Laws

/-! The System V masked representation on a typed register selection and a memory reader. -/

public section
namespace Silmaril.X86.ABI.SysV.Bridge

open Silmaril.Machine.SystemV.Abi (Location)
open Silmaril.Machine.ArchFragment (SimplyRepresented)
open SysV.Contract (adapter width valueAt dataRole slices registerSlice)

theorem pool_features : pool.subset Registers.RegisterSet.features := by
  intro r h
  cases r <;> first | rfl | contradiction

/-- Each successfully converted slice has the same numeric value as the
native FFI reader, including vector slices at nonzero byte offsets. -/
theorem read_slice (st : Contract.State) (loc : Location) (off count : Nat)
    (b : RegRange width) (ok : registerSlice loc count = some b)
    (fp : Footprint width) (hb : b ∈ fp.registers.known) :
    readState st ⟨off, count, .register loc⟩ = some ((bank.observe fp st).get b hb).toNat :=
  Silmaril.Proofs.X86.ABI.Bridge.SysV.read_slice st loc off count b ok

theorem storage_read (st : Contract.State) (t : Ty) (rs : List Range)
    (hc : (slices rs).registers.complete = true) (r : Range) (hr : r ∈ rs) :
    (storage t rs st).read r = readState st r :=
  Silmaril.Proofs.X86.ABI.Bridge.SysV.storage_read st t rs hc r hr

/-- Exact correspondence to the native representation, including masks and spills. -/
theorem related_iff (st : Contract.State) (t : Ty) (rs : List Range)
    (hc : (slices rs).registers.complete = true) (v : t.Value) :
    SimplyRepresented.Rel v (storage t rs st) ↔ Encodes t v (gather (readState st) rs) := by
  change Encodes t v (gather _ rs) ↔ _
  rw [gather_congr _ _ rs (storage_read st t rs hc)]

theorem outputStorage_read (st : Contract.State) (t : Ty) (rs : List Range)
    (hc : (slices rs).registers.complete = true) (r : Range) (hr : r ∈ rs) :
    (outputStorage t rs st).read r = observeOutput st r := by
  obtain ⟨off, size, src⟩ := r
  cases src <;> first | rfl | exact storage_read st t rs hc _ hr

theorem output_related_iff (st : Contract.State) (t : Ty) (rs : List Range)
    (hc : (slices rs).registers.complete = true) (v : t.Value) :
    SimplyRepresented.Rel v (outputStorage t rs st) ↔ Encodes t v (gather (observeOutput st) rs) := by
  change Encodes t v (gather _ rs) ↔ _
  rw [gather_congr _ _ rs (outputStorage_read st t rs hc)]

theorem al_location (s : Signature) (k : Contract.Context) (p : Plan)
    (hp : k.plan s = .ok p) (hv : p.variadic = true) :
    (Contract.locations s k .before ⟨.al, .read, .value⟩).registers = .exact [alRange] := by
  simp only [Contract.locations, Contract.direction, ne_eq, not_true_eq_false, ↓reduceIte,
    hp, Contract.fieldLocations, hv, and_self]
  rfl

theorem al_read (st : Contract.State) (fp : Footprint width) (h : alRange ∈ fp.registers.known) :
    (bank.observe fp st).get alRange h = Registers.read .core st.machine.core ⟨.al, rfl⟩ := by
  change (st.machine.core.read .rax).extractLsb' 0 8 = (st.machine.core.read .rax).setWidth 8
  simp [← BitVec.setWidth_ushiftRight_eq_extractLsb]

theorem al_entry {s : Signature} {x : Arguments s} {call : Silmaril.Machine.SystemV.Abi.Ffi.Call}
    {unaliased : Nat → Nat → Prop} {p : Plan} (h : Entry s x call unaliased p)
    (fp : Footprint width) (ha : alRange ∈ fp.registers.known) :
    p.allowsAL ((bank.observe fp call.initial).get alRange ha).toNat := by
  rw [al_read]
  exact h.al

variable {I : Type} (sig : I → Signature) (policy : Contract.Policy) (i : I)
  (st : Contract.State) (k : Contract.Context) (args : Arguments (sig i))

/-- These three laws apply to both the fixed and variadic adapters. -/
theorem named_related (ok : (adapter sig policy).pre i st k args)
    (j : Fin (sig i).named.length) :
    let t := (sig i).named.get j
    let fp := (adapter sig policy).inputs i k args ⟨.named j, .read, dataRole t⟩
    fp.registers.complete = true →
      ∃ rs, fp = slices rs ∧ SimplyRepresented.Rel (valueAt _ args.named j) (storage t rs st) := by
  intro t fp hc
  obtain ⟨rs, he, hv⟩ := Contract.named_encodes sig policy i st k args ok j
  exact ⟨rs, he, (related_iff st t rs (he ▸ hc) _).mpr hv⟩

theorem extra_related (ok : (adapter sig policy).pre i st k args)
    (j : Fin (sig i).mode.extras.length) :
    let t := (sig i).mode.extras.get j
    let fp := (adapter sig policy).inputs i k args ⟨.extra j, .read, dataRole t⟩
    fp.registers.complete = true →
      ∃ rs, fp = slices rs ∧ SimplyRepresented.Rel (valueAt _ args.extras j) (storage t rs st) := by
  intro t fp hc
  obtain ⟨rs, he, hv⟩ := Contract.extra_encodes sig policy i st k args ok j
  exact ⟨rs, he, (related_iff st t rs (he ▸ hc) _).mpr hv⟩

theorem result_related (final : Contract.State) (v : ReturnValue (sig i))
    (ok : (adapter sig policy).post i st k args final v)
    (t : Ty) (eq : (sig i).result = some t) :
    let fp := (adapter sig policy).outputs i k args v ⟨.result, .write, dataRole t⟩
    fp.registers.complete = true →
      ∃ rs, fp = slices rs ∧
        SimplyRepresented.Rel (Ty := t.Value) (cast (congrArg ResultType eq) v.value) (outputStorage t rs final) := by
  intro fp hc
  obtain ⟨rs, he, hv⟩ := Contract.result_encodes sig policy i st final k args v ok t eq
  exact ⟨rs, he, (output_related_iff final t rs (he ▸ hc) _).mpr hv⟩

/-- This equality comes from the return predicate, independently of the queries. -/
theorem saved_view (final : Contract.State) (v : ReturnValue (sig i))
    (ok : (adapter sig policy).post i st k args final v) :
    Registers.savedView sysv64 final.machine.core = Registers.savedView sysv64 st.machine.core := by
  obtain ⟨_, _, _, ret, _⟩ := ok
  exact (Registers.preserved_iff _ _ _).mp ret.calleeSaved

end Silmaril.X86.ABI.SysV.Bridge
