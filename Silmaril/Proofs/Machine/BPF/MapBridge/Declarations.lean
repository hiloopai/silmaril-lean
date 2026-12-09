module

public import Silmaril.Machine.BPF.MapBridge.Declarations
import Silmaril.Machine.BPF.BTF.Thms
import Silmaril.Machine.BPF.Maps.Thms

public section
namespace Silmaril.Proofs.Machine.BPF.MapBridge
open Silmaril.Machine.BPF Silmaril.Machine.BPF.MapBridge

theorem section_roundtrip (g : BTF.Graph) (h : g.wireFits) (data : Maps.Bytes) (syms : Symbols) :
    (BTF.encode .le g).bind (fun bs => fromSections bs data syms) = fromGraph g data syms := by
  obtain ⟨bs, he, hd⟩ := Option.bind_eq_some_iff.mp (BTF.decode_encode .le g h)
  simp [he, fromSections, hd]

theorem typed_initial (g : BTF.Graph) (id : Nat) (s : Maps.Spec) (k v fd : UInt32)
    (cpus : Nat) (ht : s.kind ≠ .unspec) (hk : k ≠ 0) (hv : v ≠ 0)
    (hm : members g id = some (Maps.Btf.typedMembers s k v)) :
    (parseStruct g id).map (fun d => (d.outer.create fd 0).initial cpus) =
      (Maps.Legacy.decode s.fields.encode).map (fun d => ({ fields := d } : Maps.Create).initial cpus) := by
  obtain ⟨hb, hl⟩ := Maps.common_initial s k v fd cpus (fun i => members g i.toNat) ht hk hv
  simp [parseStruct, hm, hb, hl, Maps.legacy_roundtrip]

private theorem binding_sound (g : BTF.Graph) (v : BTF.VarInfo) (b : Binding)
    (h : binding g v = some b) :
    ∃ t, g.kindAt b.varId = some (.var t 1) ∧ g.sizeOf 8 t = some b.size ∧
      parseStruct g t = some b.decl := by
  unfold binding at h
  obtain ⟨node, hn, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  simp [Option.bind_eq_some_iff] at h
  rename_i _ t he
  obtain ⟨⟨_, hs⟩, _, _, _, hp, rfl⟩ := h
  refine ⟨t, by simp [BTF.Graph.kindAt, hn, he], ?_, hp⟩
  by_cases hsize : g.sizeOf 8 t = some v.size
  · exact hsize
  simp [guard, hsize] at hs

private theorem bindings_sound (g : BTF.Graph) (vs : List BTF.VarInfo) (bs : List Binding)
    (h : vs.mapM (binding g) = some bs) (b : Binding) (hb : b ∈ bs) :
    ∃ v, binding g v = some b := by
  induction vs generalizing bs with
  | nil => simp_all
  | cons v vs ih =>
    simp [List.mapM_cons, Option.bind_eq_some_iff] at h
    grind

theorem declarations_sound (g : BTF.Graph) (data : Maps.Bytes) (syms : Symbols)
    (bs : List Binding) (b : Binding) (h : fromGraph g data syms = some bs) (hb : b ∈ bs) :
    ∃ t, g.kindAt b.varId = some (.var t 1) ∧ g.sizeOf 8 t = some b.size ∧
      parseStruct g t = some b.decl := by
  have hx : ∃ vs : List BTF.VarInfo, vs.mapM (binding g) = some bs := by
    simp [fromGraph, Option.bind_eq_some_iff] at h
    obtain ⟨_, size, vs, _, _, h⟩ := h
    split at h <;> simp [Option.bind_eq_some_iff] at h <;> grind
  obtain ⟨vs, he⟩ := hx
  obtain ⟨v, hv⟩ := bindings_sound g vs bs he b hb
  exact binding_sound g v b hv

theorem sections_valid (bs data : Maps.Bytes) (syms : Symbols) (maps : List Binding)
    (h : fromSections bs data syms = some maps) :
    ∃ g, BTF.parse ⟨8, true⟩ bs = some (.le, g) ∧
      (mapsSection g).isSome ∧ fromGraph g data syms = some maps := by
  unfold fromSections at h
  obtain ⟨⟨e, g⟩, hd, hm⟩ := Option.bind_eq_some_iff.mp h
  cases e <;> try contradiction
  refine ⟨g, ?_, ?_, hm⟩
  · apply (BTF.parse_iff ..).mpr
    refine ⟨hd, ?_⟩
    by_cases hv : g.valid ⟨8, true⟩
    · exact hv
    · simp [fromGraph, hv, guard, failure] at hm
  · cases ht : mapsSection g <;> simp_all [fromGraph]

theorem typed_pointee (g : BTF.Graph) (id t size : Nat)
    (hp : g.kindAt id = some (.ptr t)) (hs : g.sizeOf 8 t = some size)
    (ht : t < 2^32) (hb : size < 2^32) :
    typedShape g id = some (Maps.Btf.typed t.toUInt32 size.toUInt32) := by
  simp [typedShape, word32, hp, hs, ht, hb]

end Silmaril.Proofs.Machine.BPF.MapBridge
