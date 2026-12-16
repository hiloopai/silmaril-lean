module

public import Silmaril.Dwarf.Info.Packed.Header
import Silmaril.Dwarf.Wire.Thms

@[expose] public section
namespace Silmaril.Proofs.Dwarf.Info.Packed

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Packed
open Wire (Cursor Endian Format encode)
variable {α β : Type} {x : α} {y : β} {c mid rest : Cursor} {e : Endian}

theorem bind_ok {r : Read.Parser α} {f : α → Read.Parser β}
    (a : r c = .ok (x, mid)) (b : f x mid = .ok (y, rest)) :
    (r >>= f) c = .ok (y, rest) := by
  change (r c).bind _ = _
  rw [a]; exact b

private theorem mapped {r : Read.Parser α} {f : α → β} (a : r c = .ok (x, rest)) :
    (f <$> r) c = .ok (f x, rest) := by
  change (r c).map _ = _
  rw [a]; rfl

def Reads {α : Type} (r : Read.Parser α) (x : α) (bytes : List UInt8) : Prop :=
  ∀ (c : Cursor) (tail : List UInt8), c.bytes = bytes ++ tail →
    ∃ rest, r c = .ok (x, rest) ∧ rest.limit = c.limit ∧ rest.bytes = tail

private theorem num {w n : Nat} (lim : n < 256 ^ w) :
    Reads (Read.field (Wire.uint e w)) n (encode e w n) := by
  intro c tail bytes
  obtain ⟨r, run, adv, eq⟩ := Wire.uint_roundtrip e w n c tail lim bytes
  exact ⟨r, by simp [Read.field, run, Except.mapError], adv.2.1, eq⟩

private theorem offset {fmt : Format} {n : Nat} (lim : n < 256 ^ fmt.offsetSize) :
    Reads (Read.field (Wire.offset e fmt .abbrev)) ⟨.abbrev, n⟩ (encode e fmt.offsetSize n) := by
  intro c tail bytes
  obtain ⟨r, run, adv, eq⟩ := Wire.uint_roundtrip e fmt.offsetSize n c tail lim bytes
  exact ⟨r, by simp [Read.field, Wire.offset, run, Except.mapError], adv.2.1, eq⟩

def commonBytes (e : Endian) (h : Header) : List UInt8 :=
  let off := encode e h.format.offsetSize h.abbrevOffset
  let size := encode e 1 h.addressSize
  match h.version with
  | .v4 => off ++ size
  | .v5 => encode e 1 h.kind.number ++ size ++ off

def extraBytes (e : Endian) (w : Nat) : Kind → List UInt8
  | .compile | .partialUnit => []
  | .skeleton id | .splitCompile id => encode e 8 id
  | .typeUnit sig off | .splitType sig off => encode e 8 sig ++ encode e w off

theorem version (v : Version) :
    Reads (Read.header.version e) v (encode e 2 (if v == .v4 then 4 else 5)) := by
  intro c tail bytes
  cases v <;> simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at bytes
  all_goals
    obtain ⟨r, run, lim, eq⟩ := num (by decide) c tail bytes
    exact ⟨r, bind_ok run rfl, lim, eq⟩

private theorem number (k : Kind) : k.number < 256 ^ 1 := by cases k <;> simp [Kind.number]

theorem common {h : Header} (allowed : h.allowed) (raw : rawKind h) (rep : h.representable) :
    Reads (Read.header.common e h.format h.id h.version)
      (h.kind.number, h.addressSize, ⟨.abbrev, h.abbrevOffset⟩) (commonBytes e h) := by
  intro c tail bytes
  simp only [Header.representable, Bool.and_eq_true, decide_eq_true_eq] at rep
  have size : [1, 2, 4, 8].contains h.addressSize := (Bool.and_eq_true_iff.mp allowed).1
  cases hv : h.version <;>
    simp only [commonBytes, hv, List.append_assoc] at bytes <;>
    simp only [Read.header.common, beq_iff_eq, reduceCtorEq, ↓reduceIte]
  · have k : h.kind.number = (if h.id.space = .types then 2 else 1) := by
      simpa [rawKind, hv] using raw
    obtain ⟨i, x, a, bs⟩ := offset rep.1.1.2 c _ bytes
    obtain ⟨r, y, b, eq⟩ := num (w := 1) rep.1.1.1 i _ bs
    refine ⟨r, bind_ok (mid := c) rfl (bind_ok (mid := c) rfl (bind_ok x (bind_ok y ?_))),
      b.trans a, eq⟩
    simp only [size, k]; rfl
  · obtain ⟨i, x, a, bs⟩ := num (number _) c _ bytes
    obtain ⟨j, y, b, bs⟩ := num (w := 1) rep.1.1.1 i _ bs
    obtain ⟨r, z, l, eq⟩ := offset rep.1.1.2 j _ bs
    refine ⟨r, bind_ok x (bind_ok y (bind_ok z (bind_ok (mid := r) rfl ?_))), l.trans (b.trans a), eq⟩
    simp only [size]; rfl

theorem extra {h : Header} (rep : h.representable) :
    Reads (Read.header.extra e h.format h.kind.number) h.kind (extraBytes e h.format.offsetSize h.kind) := by
  intro c tail bytes
  simp only [Header.representable, Bool.and_eq_true] at rep
  obtain ⟨_, rep⟩ := rep
  cases k : h.kind <;> simp only [k, extraBytes, List.append_assoc] at bytes
  all_goals first | exact ⟨c, rfl, rfl, bytes⟩ | skip
  all_goals
    simp only [k, Bool.and_eq_true, decide_eq_true_eq] at rep
    first
    | obtain ⟨i, x, a, bs⟩ := num (w := 8) rep.1 c _ bytes
      obtain ⟨r, y, b, eq⟩ := num rep.2 i _ bs
      exact ⟨r, bind_ok x (bind_ok y rfl), b.trans a, eq⟩
    | obtain ⟨r, x, a, eq⟩ := num (w := 8) rep c _ bytes
      exact ⟨r, mapped x, a, eq⟩

end Silmaril.Proofs.Dwarf.Info.Packed
