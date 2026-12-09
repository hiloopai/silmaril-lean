module

public import Silmaril.Machine.BPF.Maps.Defs
import Silmaril.Proofs.Machine.BPF.Maps.Declarations
import Silmaril.Proofs.Machine.BPF.Maps.ABI
import Silmaril.Proofs.Machine.BPF.Maps.Model

public section

namespace Silmaril.Machine.BPF.Maps

theorem kind_roundtrip (t : MapType) : MapType.ofCode t.code = some t :=
  Silmaril.Proofs.Machine.BPF.Maps.kind_roundtrip t

theorem sized_create (s : Spec) (resolve : Btf.Structs) (ht : s.kind ≠ .unspec) :
    (Btf.parse resolve (Btf.sizedMembers s)).map (fun d => d.outer.create 0 0) =
      some ({ fields := s.fields } : Create) :=
  Silmaril.Proofs.Machine.BPF.Maps.sized_create s resolve ht

theorem typed_parse (s : Spec) (k v : UInt32) (resolve : Btf.Structs)
    (ht : s.kind ≠ .unspec) (hk : k ≠ 0) (hv : v ≠ 0) :
    Btf.parse resolve (Btf.typedMembers s k v) =
      some { outer := { spec := s, keyId := k, valueId := v } } :=
  Silmaril.Proofs.Machine.BPF.Maps.typed_parse s k v resolve ht hk hv

/-- The two declaration paths produce the same initial-state result, including
shape errors. BTF metadata in the payload is outside this observation. -/
theorem common_initial (s : Spec) (k v fd : UInt32) (cpus : Nat) (resolve : Btf.Structs)
    (ht : s.kind ≠ .unspec) (hk : k ≠ 0) (hv : v ≠ 0) :
    (Btf.parse resolve (Btf.typedMembers s k v)).map
      (fun d => (d.outer.create fd 0).initial cpus) = some (s.initial cpus) ∧
    ({ fields := s.fields } : Create).initial cpus = s.initial cpus :=
  Silmaril.Proofs.Machine.BPF.Maps.common_initial s k v fd cpus resolve ht hk hv

theorem unsigned_little (n x : Nat) (h : x < 256 ^ n) : unsigned (little n x) = x :=
  Silmaril.Proofs.Machine.BPF.Maps.unsigned_little n x h

theorem legacy_roundtrip (d : Legacy) : Legacy.decode d.encode = some d :=
  Silmaril.Proofs.Machine.BPF.Maps.legacy_roundtrip d

theorem attr_length (a : Attr) : a.encode.length = a.extent :=
  Silmaril.Proofs.Machine.BPF.Maps.attr_length a

theorem union_length (a : Attr) : a.unionBytes.length = 168 :=
  Silmaril.Proofs.Machine.BPF.Maps.union_length a

/-- Any zero extension up to the full C union size is accepted. -/
theorem attr_padded_roundtrip (a : Attr) (n : Nat) (h : a.extent + n ≤ 168) :
    Attr.decode a.cmd (a.encode ++ List.replicate n 0) = some a :=
  Silmaril.Proofs.Machine.BPF.Maps.attr_padded_roundtrip a n h

theorem attr_roundtrip (a : Attr) : Attr.decode a.cmd a.encode = some a :=
  Silmaril.Proofs.Machine.BPF.Maps.attr_roundtrip a

theorem stride_bounds (n : Nat) : n ≤ stride n ∧ stride n < n + 8 ∧ stride n % 8 = 0 :=
  Silmaril.Proofs.Machine.BPF.Maps.stride_bounds n

theorem slots_roundtrip (n : Nat) (vs : Slots) (h : ∀ v ∈ vs, v.length = n) :
    (pack n vs).length = stride n * vs.length ∧ unpack n vs.length (pack n vs) = vs :=
  Silmaril.Proofs.Machine.BPF.Maps.slots_roundtrip n vs h

theorem put_unique {α : Type} (xs : Table α) (k : Bytes) (v : α)
    (h : (xs.map Prod.fst).Nodup) : ((Table.put xs k v).map Prod.fst).Nodup :=
  Silmaril.Proofs.Machine.BPF.Maps.put_unique xs k v h

/-- Successful keyed updates refine functional override. All errors propagate. -/
theorem put_refines (m : State) (k : Bytes) (vs : Slots) (f : UInt64) :
    (m.put k vs f).map State.view =
      (m.checkPut k vs f).map (fun _ q => if q = k then some vs else m.view q) :=
  Silmaril.Proofs.Machine.BPF.Maps.put_refines m k vs f

theorem delete_refines (m m' : State) (k : Bytes) (h : m.delete k = .ok m') :
    m'.view = fun q => if q = k then none else m.view q :=
  Silmaril.Proofs.Machine.BPF.Maps.delete_refines m m' k h

theorem hash_refines (m : State) (k : Bytes) (vs : Slots) (f : UInt64)
    (hash : m.spec.isHash) (key : k.length = m.spec.keySize.toNat)
    (lanes : vs.length = m.lanes) (sizes : ∀ v ∈ vs, v.length = m.width) :
    (m.put k vs f).map State.view =
      (hashCheck (m.view k).isSome m.table.length m.capacity f).map
        (fun _ q => if q = k then some vs else m.view q) :=
  Silmaril.Proofs.Machine.BPF.Maps.hash_refines m k vs f hash key lanes sizes

theorem array_refines (m : State) (k : Bytes) (vs : Slots) (f : UInt64)
    (arr : m.spec.isArray) (key : k.length = m.spec.keySize.toNat)
    (lanes : vs.length = m.lanes) (sizes : ∀ v ∈ vs, v.length = m.width) :
    (m.put k vs f).map State.view =
      if f > exist then .error .invalid
      else if unsigned k ≥ m.capacity then .error .tooBig
      else if f = noExist then .error .exists
      else .ok (fun q => if q = k then some vs else m.view q) :=
  Silmaril.Proofs.Machine.BPF.Maps.array_refines m k vs f arr key lanes sizes

/-- Updating one lane preserves the others. New hash keys start with zero lanes. -/
theorem lane_refines (m m' : State) (k v : Bytes) (i j : Nat) (f : UInt64)
    (h : m.updateLane k i v f = .ok m') :
    (ValueRef.mk k j).read m' = if i = j then some v else ((m.view k).getD m.zeroSlots)[j]? :=
  Silmaril.Proofs.Machine.BPF.Maps.lane_refines m m' k v i j f h

theorem percpu_update (m : State) (k : Bytes) (vs : Slots) (f : UInt64)
    (cpu : m.spec.perCpu) (count : vs.length = m.cpus) (sizes : ∀ v ∈ vs, v.length = m.width) :
    m.updateBuffer k (pack m.width vs) f = m.put k vs f :=
  Silmaril.Proofs.Machine.BPF.Maps.percpu_update m k vs f cpu count sizes

theorem hash_capacity (m m' : State) (k : Bytes) (vs : Slots) (flags : UInt64)
    (ha : m.spec.isArray = false) (hb : m.table.length ≤ m.capacity)
    (h : m.put k vs flags = .ok m') : m'.table.length ≤ m'.capacity :=
  Silmaril.Proofs.Machine.BPF.Maps.hash_capacity m m' k vs flags ha hb h

theorem push_capacity (m m' : State) (v : Bytes) (flags : UInt64)
    (hpos : m.capacity > 0) (hb : m.items.length ≤ m.capacity)
    (h : m.push v flags = .ok m') : m'.items.length ≤ m'.capacity :=
  Silmaril.Proofs.Machine.BPF.Maps.push_capacity m m' v flags hpos hb h

theorem outer_refines (m m' : Outer) (resolve : Directory) (k : Bytes) (fd : UInt32)
    (f : UInt64) (h : m.update resolve k fd f = .ok m') :
    ∃ ref, resolve fd = some ref ∧ m.template.acceptsInner ref.spec ∧
      m'.lookupId k = .ok (u32 ref.id) ∧
      m'.lookup = (fun q => if q = k then some ref else m.lookup q) :=
  Silmaril.Proofs.Machine.BPF.Maps.outer_refines m m' resolve k fd f h

/-- Command bytes and structured requests have identical effects and errors. -/
theorem syscall_encode (m : State) (fd : UInt32) (read : Read) (a : Attr) :
    m.syscallBytes fd read a.cmd a.encode = m.syscall fd read a := by
  rw [State.syscallBytes, attr_roundtrip]

end Silmaril.Machine.BPF.Maps
