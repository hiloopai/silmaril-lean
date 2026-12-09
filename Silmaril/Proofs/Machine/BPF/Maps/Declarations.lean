module

public import Silmaril.Machine.BPF.Maps.Defs

public section
namespace Silmaril.Proofs.Machine.BPF.Maps
open Silmaril.Machine.BPF.Maps

theorem kind_roundtrip (t : MapType) : MapType.ofCode t.code = some t := by
  cases t <;> rfl

theorem typed_parse (s : Spec) (k v : UInt32) (resolve : Btf.Structs)
    (ht : s.kind ≠ .unspec) (hk : k ≠ 0) (hv : v ≠ 0) :
    Btf.parse resolve (Btf.typedMembers s k v) =
      some { outer := { spec := s, keyId := k, valueId := v } } := by
  simp [Btf.parse, Btf.typedMembers, Btf.readDecl, Btf.readMember, Btf.readSized,
    Btf.uint, Btf.typed, Btf.readUint, kind_roundtrip, ht, hk, hv]

theorem common_initial (s : Spec) (k v fd : UInt32) (cpus : Nat) (resolve : Btf.Structs)
    (ht : s.kind ≠ .unspec) (hk : k ≠ 0) (hv : v ≠ 0) :
    (Btf.parse resolve (Btf.typedMembers s k v)).map
      (fun d => (d.outer.create fd 0).initial cpus) = some (s.initial cpus) ∧
    ({ fields := s.fields } : Create).initial cpus = s.initial cpus := by
  rw [typed_parse _ _ _ _ ht hk hv]
  simp [Create.initial, Create.hasExtensions, Btf.Decl.create, Spec.fields, Legacy.spec, kind_roundtrip, ht]

theorem sized_create (s : Spec) (resolve : Btf.Structs) (ht : s.kind ≠ .unspec) :
    (Btf.parse resolve (Btf.sizedMembers s)).map (fun d => d.outer.create 0 0) =
      some ({ fields := s.fields } : Create) := by
  simp [Btf.parse, Btf.sizedMembers, Btf.readDecl, Btf.readMember, Btf.readSized,
    Btf.uint, Btf.readUint, kind_roundtrip, ht, Btf.Decl.create]

end Silmaril.Proofs.Machine.BPF.Maps
