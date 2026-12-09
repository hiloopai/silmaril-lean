module

public import Silmaril.Machine.BPF.BTF.Defs
import Silmaril.Proofs.Machine.BPF.BTF.Types
import Silmaril.Proofs.Machine.BPF.BTF.Extension

public section

namespace Silmaril.Proofs.Machine.BPF.BTF
open Silmaril.Machine.BPF.BTF

theorem nodeValid (g : Graph) (p : Profile) (h : g.valid p) (t : Node) (ht : t ∈ g.types) :
    g.namesValid t ∧ g.refsValid t ∧ g.layoutValid p t.kind := by
  simp only [Graph.valid, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hn, hr⟩, hl⟩ := h.2 t ht
  exact ⟨hn, hr, hl⟩

theorem lookupRef (g : Graph) (p : Profile) (h : g.valid p)
    (t : Node) (ht : t ∈ g.types) (i : TypeId) (hi : i ∈ t.kind.refs) (hne : i ≠ 0) :
    ∃ target, g.lookup i = some target := by
  have hv := List.all_eq_true.mp (nodeValid g p h t ht).2.1 i hi
  simpa [hne, Option.isSome_iff_exists] using hv

theorem nameRef (g : Graph) (p : Profile) (h : g.valid p)
    (t : Node) (ht : t ∈ g.types) (off : StrOff) (ho : off ∈ t.names) :
    ∃ bytes, g.stringAt off = some bytes := by
  have hv := (nodeValid g p h t ht).1
  simp only [Graph.namesValid, Bool.and_eq_true, List.all_eq_true] at hv
  exact Option.isSome_iff_exists.mp (hv.1 off ho)

theorem memberBound (g : Graph) (ptrBytes size : Nat) (isUnion flag : Bool) (ms : List Member)
    (h : g.compositeValid ptrBytes size isUnion flag ms) (m : Member) (hm : m ∈ ms) :
    ∃ s, g.memberSpan ptrBytes flag m = some s ∧ s.stop ≤ 8 * size := by
  simp only [Graph.compositeValid, Bool.and_eq_true, List.all_eq_true] at h
  have hs := h.1 _ (List.mem_map.mpr ⟨m, hm, rfl⟩)
  cases he : g.memberSpan ptrBytes flag m <;> simp_all

theorem peelKeeps (g : Graph) (cycle : List TypeId)
    (closed : ∀ i ∈ cycle, ∃ j ∈ cycle, j ∈ g.dependencies i)
    (fuel : Nat) (todo : List TypeId) (sub : cycle ⊆ todo) :
    cycle ⊆ g.peel fuel todo := by
  induction fuel generalizing todo with
  | zero => exact sub
  | succ fuel ih =>
    simp only [Graph.peel]
    split
    · exact sub
    · apply ih
      intro i hi
      obtain ⟨j, hj, hd⟩ := closed i hi
      exact List.mem_filter.mpr ⟨sub hi, List.any_eq_true.mpr ⟨j, hd, by simp [sub hj]⟩⟩

theorem noCycle (g : Graph) (p : Profile) (h : g.valid p)
    (cycle : List TypeId) (sub : cycle ⊆ g.ids)
    (closed : ∀ i ∈ cycle, ∃ j ∈ cycle, j ∈ g.dependencies i) : cycle = [] := by
  have stays := peelKeeps g cycle closed g.types.length g.ids sub
  simp only [Graph.valid, Bool.and_eq_true, Graph.finiteLayout, List.isEmpty_iff] at h
  rw [h.1.2] at stays
  simpa using stays

theorem reloValid (x : Ext) (g : Graph) (h : x.valid g) (s : SecInfo CoreRelo)
    (hs : s ∈ x.relos) (r : CoreRelo) (hr : r ∈ s.records) :
    r.insnOff % 8 = 0 ∧ (∃ t, g.lookup r.typeId = some t) ∧
    (∃ path, g.stringAt r.accessStrOff = some path ∧ path ≠ []) := by
  simp only [Ext.valid, Bool.and_eq_true, sectionsValid, List.all_eq_true] at h
  have hv := (h.2 s hs).2 r hr
  simp [Graph.reloValid, Graph.named, Option.isSome_iff_exists] at hv
  cases he : g.stringAt r.accessStrOff <;> simp_all

theorem parsed (p : Profile) (bs : Bytes) (e : Endian) (g : Graph) :
    parse p bs = some (e, g) ↔ decode bs = some (e, g) ∧ g.valid p := by
  cases hd : decode bs with
  | none => simp [parse, hd]
  | some pair =>
    obtain ⟨order, t⟩ := pair
    cases hv : t.valid p <;> simp [parse, hd, hv, guard, failure] <;> grind

theorem parsedExt (e : Endian) (g : Graph) (bs : Bytes) (x : Ext) :
    parseExt e g bs = some x ↔ decodeExt bs = some (e, x) ∧ x.valid g := by
  cases hd : decodeExt bs with
  | none => simp [parseExt, hd]
  | some pair =>
    obtain ⟨order, t⟩ := pair
    by_cases he : order = e <;> cases hv : t.valid g <;>
      simp [parseExt, hd, he, hv, guard, failure] <;> grind

theorem validGraph (e : Endian) (g : Graph) (p : Profile) (h : g.valid p) :
    (encode e g).bind (parse p) = some (e, g) := by
  have fits : g.wireFits := by
    simp only [Graph.valid, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.2
  have hg := graph e g fits
  cases he : encode e g <;> simp_all [parsed]

theorem validExt (e : Endian) (g : Graph) (x : Ext) (h : x.valid g) :
    (encodeExt e x).bind (parseExt e g) = some x := by
  have fits : x.wireFits := by
    simp only [Ext.valid, Bool.and_eq_true] at h
    exact h.1.1.1
  have hx := extension e x fits
  cases he : encodeExt e x <;> simp_all [parsedExt]

theorem stringBounds (g : Graph) (off : StrOff) (s : Bytes) (h : g.stringAt off = some s) :
    off + s.length < g.strings.length ∧ 0 ∉ s ∧ g.strings[off + s.length]? = some 0 := by
  have first (bs : Bytes) (hz : 0 ∈ bs) :
      let front := bs.takeWhile (· != 0)
      front.length < bs.length ∧ 0 ∉ front ∧ bs[front.length]? = some 0 := by
    induction bs with
    | nil => simp at hz
    | cons b bs ih =>
      by_cases hb : b = 0
      · simp [hb]
      · have ht := ih (by simpa [Ne.symm hb] using hz)
        simpa [hb, Ne.symm hb] using ht
  simp [Graph.stringAt] at h
  obtain ⟨hz, rfl⟩ := h
  have hf := first (g.strings.drop off) hz
  simp only [List.length_drop, List.getElem?_drop] at hf
  exact ⟨by rw [Nat.add_comm]; exact Nat.lt_sub_iff_add_lt.mp hf.1, hf.2⟩

theorem resolved (g : Graph) (i j : TypeId) (h : g.resolve i = some j) :
    j = 0 ∨ ∃ n, g.lookup j = some n ∧ n.kind.modifier? = none := by
  unfold Graph.resolve at h
  generalize g.types.length + 1 = fuel at h
  induction fuel generalizing i with
  | zero => simp [Graph.resolveAux] at h
  | succ fuel ih =>
    cases i with
    | zero => left; simpa [Graph.resolveAux] using h.symm
    | succ i =>
      cases hn : g.lookup (i+1) with
      | none => simp [Graph.resolveAux, hn] at h
      | some n =>
        cases hm : n.kind.modifier? with
        | some k => exact ih k (by simpa [Graph.resolveAux, hn, hm] using h)
        | none =>
          have hj : i+1 = j := by simpa [Graph.resolveAux, hn, hm] using h
          exact .inr ⟨n, hj ▸ hn, hm⟩

end Silmaril.Proofs.Machine.BPF.BTF
