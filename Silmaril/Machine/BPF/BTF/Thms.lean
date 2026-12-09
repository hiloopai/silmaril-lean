module

public import Silmaril.Machine.BPF.BTF.Defs
import Silmaril.Proofs.Machine.BPF.BTF.Types
import Silmaril.Proofs.Machine.BPF.BTF.Extension
import Silmaril.Proofs.Machine.BPF.BTF.Validation

/-! Byte-level roundtrips and consequences of the structural metadata checks. -/

public section

namespace Silmaril.Machine.BPF.BTF

theorem decode_encode (e : Endian) (g : Graph) (h : g.wireFits) :
    (encode e g).bind decode = some (e, g) :=
  Proofs.Machine.BPF.BTF.graph e g h

theorem decodeExt_encodeExt (e : Endian) (x : Ext) (h : x.wireFits) :
    (encodeExt e x).bind decodeExt = some (e, x) :=
  Proofs.Machine.BPF.BTF.extension e x h

theorem parse_encode (e : Endian) (g : Graph) (p : Profile) (h : g.valid p) :
    (encode e g).bind (parse p) = some (e, g) :=
  Proofs.Machine.BPF.BTF.validGraph e g p h

theorem parseExt_encodeExt (e : Endian) (g : Graph) (x : Ext) (h : x.valid g) :
    (encodeExt e x).bind (parseExt e g) = some x :=
  Proofs.Machine.BPF.BTF.validExt e g x h

theorem parse_iff (p : Profile) (bs : Bytes) (e : Endian) (g : Graph) :
    parse p bs = some (e, g) ↔ decode bs = some (e, g) ∧ g.valid p :=
  Proofs.Machine.BPF.BTF.parsed p bs e g

theorem parseExt_iff (e : Endian) (g : Graph) (bs : Bytes) (x : Ext) :
    parseExt e g bs = some x ↔ decodeExt bs = some (e, x) ∧ x.valid g :=
  Proofs.Machine.BPF.BTF.parsedExt e g bs x

theorem readNode_words (t : Node) (tail : Wire.Words) (h : t.fits) :
    readNode (t.words ++ tail) = some (t, tail) :=
  Proofs.Machine.BPF.BTF.node t tail h

theorem CoreKind.ofCode_code (k : CoreKind) : CoreKind.ofCode k.code = some k :=
  Proofs.Machine.BPF.BTF.code k

theorem Graph.valid_node (g : Graph) (p : Profile) (h : g.valid p) (t : Node) (ht : t ∈ g.types) :
    g.namesValid t ∧ g.refsValid t ∧ g.layoutValid p t.kind :=
  Proofs.Machine.BPF.BTF.nodeValid g p h t ht

theorem Graph.valid_lookup (g : Graph) (p : Profile) (h : g.valid p)
    (t : Node) (ht : t ∈ g.types) (i : TypeId) (hi : i ∈ t.kind.refs) (hne : i ≠ 0) :
    ∃ target, g.lookup i = some target :=
  Proofs.Machine.BPF.BTF.lookupRef g p h t ht i hi hne

theorem Graph.valid_stringAt (g : Graph) (p : Profile) (h : g.valid p)
    (t : Node) (ht : t ∈ g.types) (off : StrOff) (ho : off ∈ t.names) :
    ∃ bytes, g.stringAt off = some bytes :=
  Proofs.Machine.BPF.BTF.nameRef g p h t ht off ho

theorem Graph.member_bound (g : Graph) (ptrBytes size : Nat) (isUnion flag : Bool)
    (ms : List Member) (h : g.compositeValid ptrBytes size isUnion flag ms)
    (m : Member) (hm : m ∈ ms) :
    ∃ s, g.memberSpan ptrBytes flag m = some s ∧ s.stop ≤ 8 * size :=
  Proofs.Machine.BPF.BTF.memberBound g ptrBytes size isUnion flag ms h m hm

/-- No nonempty subset of the stored IDs has an internal by-value successor at every ID. -/
theorem Graph.valid_no_cycle (g : Graph) (p : Profile) (h : g.valid p)
    (cycle : List TypeId) (sub : cycle ⊆ g.ids)
    (closed : ∀ i ∈ cycle, ∃ j ∈ cycle, j ∈ g.dependencies i) : cycle = [] :=
  Proofs.Machine.BPF.BTF.noCycle g p h cycle sub closed

theorem Ext.valid_relo (x : Ext) (g : Graph) (h : x.valid g) (s : SecInfo CoreRelo)
    (hs : s ∈ x.relos) (r : CoreRelo) (hr : r ∈ s.records) :
    r.insnOff % 8 = 0 ∧ (∃ t, g.lookup r.typeId = some t) ∧
    (∃ path, g.stringAt r.accessStrOff = some path ∧ path ≠ []) :=
  Proofs.Machine.BPF.BTF.reloValid x g h s hs r hr

theorem Graph.stringAt_bounds (g : Graph) (off : StrOff) (s : Bytes) (h : g.stringAt off = some s) :
    off + s.length < g.strings.length ∧ 0 ∉ s ∧ g.strings[off + s.length]? = some 0 :=
  Proofs.Machine.BPF.BTF.stringBounds g off s h

theorem Graph.resolve_terminal (g : Graph) (i j : TypeId) (h : g.resolve i = some j) :
    j = 0 ∨ ∃ n, g.lookup j = some n ∧ n.kind.modifier? = none :=
  Proofs.Machine.BPF.BTF.resolved g i j h

end Silmaril.Machine.BPF.BTF
