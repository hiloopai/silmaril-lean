module

public import Silmaril.Dwarf.Info.Traversal.Defs
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Info.Traversal.Layout

public section
namespace Silmaril.Proofs.Dwarf.Info.Traversal

open Silmaril.Dwarf Silmaril.Dwarf.Info
open Wire (encode Endian Format)

variable {e : Endian} {a b : Header} {data : ByteArray} {xs ys : List UInt8}

private theorem peel {x y w : Nat}
    (eq : encode e w x ++ xs = encode e w y ++ ys)
    (hx : x < 256 ^ w) (hy : y < 256 ^ w) : x = y ∧ xs = ys := by
  obtain ⟨nums, rest⟩ := List.append_inj eq (by simp [Wire.encode_length])
  have same := congrArg (Wire.decode e) nums
  rw [Wire.decode_encode _ _ _ hx, Wire.decode_encode _ _ _ hy] at same
  exact ⟨same, rest⟩

private theorem suffix (enc : a.Encoded e data) :
    ∃ tail, a.image e ++ tail = data.data.toList.drop a.id.start := by
  rw [← enc.2.2.2, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  exact ⟨_, List.take_append_drop ..⟩

private def fields (e : Endian) (a : Header) : List UInt8 :=
  match a.version with
  | .v4 => encode e 2 4 ++ encode e a.format.offsetSize a.abbrevOffset ++ encode e 1 a.addressSize
  | .v5 => encode e 2 5 ++ encode e 1 a.kind.number ++ encode e 1 a.addressSize ++
    encode e a.format.offsetSize a.abbrevOffset

private def extra (e : Endian) (w : Nat) : Kind → List UInt8
  | .compile | .partialUnit => []
  | .skeleton id | .splitCompile id => encode e 8 id
  | .typeUnit sig off | .splitType sig off => encode e 8 sig ++ encode e w off

private def len (e : Endian) (f : Format) (n : Nat) : List UInt8 :=
  match f with
  | .dwarf32 => encode e 4 n
  | .dwarf64 => encode e 4 0xffffffff ++ encode e 8 n

private theorem lengths {f g : Format} {x y : Nat}
    (eq : len e f x ++ xs = len e g y ++ ys)
    (hx : x < if f == .dwarf32 then 0xfffffff0 else 256 ^ f.offsetSize)
    (hy : y < if g == .dwarf32 then 0xfffffff0 else 256 ^ g.offsetSize) :
    f = g ∧ x = y ∧ xs = ys := by
  cases f <;> cases g <;> simp [Format.offsetSize] at hx hy
  all_goals simp only [len, List.append_assoc] at eq
  · exact ⟨rfl, peel eq (by omega) (by omega)⟩
  · have := (peel eq (by omega) (by decide)).1
    omega
  · have := (peel eq (by decide) (by omega)).1
    omega
  · exact ⟨rfl, peel (List.append_cancel_left eq) hx hy⟩

private theorem num (k : Kind) : k.number < 256 ^ 1 := by cases k <;> simp [Kind.number]

private theorem common (fmt : a.format = b.format)
    (eq : fields e a ++ xs = fields e b ++ ys)
    (ha : a.representable) (hb : b.representable) :
    a.version = b.version ∧ a.addressSize = b.addressSize ∧ a.abbrevOffset = b.abbrevOffset ∧
      (a.version = .v4 ∨ a.kind.number = b.kind.number) ∧ xs = ys := by
  simp only [Header.representable, Bool.and_eq_true, decide_eq_true_eq, fmt] at ha hb
  obtain ⟨⟨⟨sa, oa⟩, _⟩, _⟩ := ha
  obtain ⟨⟨⟨sb, ob⟩, _⟩, _⟩ := hb
  cases va : a.version <;> cases vb : b.version <;>
    simp only [fields, va, vb, fmt, List.append_assoc] at eq
  · obtain ⟨off, eq⟩ := peel (List.append_cancel_left eq) oa ob
    obtain ⟨size, rest⟩ := peel eq sa sb
    exact ⟨rfl, size, off, .inl rfl, rest⟩
  · have := (peel eq (by decide) (by decide)).1
    contradiction
  · have := (peel eq (by decide) (by decide)).1
    contradiction
  · obtain ⟨kind, eq⟩ := peel (List.append_cancel_left eq) (num _) (num _)
    obtain ⟨size, eq⟩ := peel eq sa sb
    obtain ⟨off, rest⟩ := peel eq oa ob
    exact ⟨rfl, size, off, .inr kind, rest⟩

/-- Version 4 distinguishes compilation and partial units only at the root. -/
private def SameKind (k l : Kind) : Prop :=
  k = l ∨ k = .compile ∧ l = .partialUnit ∨ k = .partialUnit ∧ l = .compile

private theorem v4_number (id : a.id = b.id) (va : a.version = .v4) (vb : b.version = .v4)
    (ha : a.allowed) (hb : b.allowed) : SameKind a.kind b.kind ∨ a.kind.number = b.kind.number := by
  simp only [Header.allowed, Bool.and_eq_true, id, va, vb] at ha hb
  cases x : a.kind <;> cases y : b.kind <;> simp_all [SameKind, Kind.number]

private theorem extra_unique (fmt : a.format = b.format) (numEq : a.kind.number = b.kind.number)
    (eq : extra e a.format.offsetSize a.kind ++ xs = extra e b.format.offsetSize b.kind ++ ys)
    (ha : a.representable) (hb : b.representable) : a.kind = b.kind := by
  simp only [Header.representable, Bool.and_eq_true, fmt] at ha hb
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  cases x : a.kind <;> cases y : b.kind <;> simp [x, y, Kind.number] at numEq
  all_goals first | rfl | skip
  all_goals
    simp only [x, y, fmt, extra, List.append_assoc] at eq
    simp only [x, y, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    first
    | obtain ⟨rfl, rest⟩ := peel eq ha.1 hb.1
      obtain ⟨rfl, _⟩ := peel rest ha.2 hb.2
      rfl
    | obtain ⟨rfl, _⟩ := peel eq ha hb
      rfl

theorem header_unique (id : a.id = b.id) (ha : a.Encoded e data) (hb : b.Encoded e data)
    (aa : a.allowed) (ab : b.allowed) :
    a.first = b.first ∧ a.stop = b.stop ∧ a.abbrevOffset = b.abbrevOffset ∧
      a.version = b.version ∧ a.format = b.format ∧ a.addressSize = b.addressSize ∧
      (a.kind.rootTag = b.kind.rootTag → a = b) := by
  obtain ⟨xs, hx⟩ := suffix ha
  obtain ⟨ys, hy⟩ := suffix hb
  rw [id] at hx
  have eq := hx.trans hy.symm
  change (len e a.format a.unitLength ++ fields e a ++ extra e a.format.offsetSize a.kind) ++ xs =
    (len e b.format b.unitLength ++ fields e b ++ extra e b.format.offsetSize b.kind) ++ ys at eq
  simp only [List.append_assoc] at eq
  have ra := ha.1
  have rb := hb.1
  simp only [Header.representable, Bool.and_eq_true, decide_eq_true_eq] at ra rb
  obtain ⟨fmt, n, eq⟩ := lengths eq ra.1.2 rb.1.2
  obtain ⟨ver, size, offset, k, eq⟩ := common fmt eq ha.1 hb.1
  have kind : SameKind a.kind b.kind := by
    rcases k with v4 | k
    · rcases v4_number id v4 (ver.symm.trans v4) aa ab with same | k
      · exact same
      · exact .inl (extra_unique fmt k eq ha.1 hb.1)
    · exact .inl (extra_unique fmt k eq ha.1 hb.1)
  have first : a.first = b.first := by
    rcases kind with k | ⟨x, y⟩ | ⟨x, y⟩ <;> simp [Header.first, *]
  have stop : a.stop = b.stop := by
    have := first_gt b
    have := hb.2.1
    have := ha.2.1
    simp only [Header.unitLength, id, fmt] at n
    omega
  refine ⟨first, stop, offset, ver, fmt, size, fun tag => ?_⟩
  have k : a.kind = b.kind := by
    rcases kind with k | ⟨x, y⟩ | ⟨x, y⟩
    · exact k
    all_goals simp [Kind.rootTag, x, y] at tag
  cases a; cases b
  cases id; cases ver; cases fmt; cases size; cases offset; cases k; cases stop; rfl

end Silmaril.Proofs.Dwarf.Info.Traversal
