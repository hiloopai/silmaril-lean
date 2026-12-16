module

public import Silmaril.Dwarf.Info.Packed.Defs
import Silmaril.Proofs.Dwarf.Info.Packed.Step
import Silmaril.Proofs.Dwarf.Info.Packed.Probe

public section
namespace Silmaril.Proofs.Dwarf.Info.Packed

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Packed
variable {h : Header} {s : Spec} {v : View} {pos code n : Nat}

private theorem attr (ok : fixed h s = some n) (le : pos + n ≤ h.stop) :
    v.attribute h pos s = some (pos + n) := by
  unfold fixed at ok
  split at ok
  · contradiction
  · rename_i valid
    have direct : s.form ≠ 0x16 := fun eq => valid (.inl eq)
    have good : ¬(s.implicitValue.isSome ≠ (s.form == 0x21) ∨ (formClasses h.version s.form).isEmpty) :=
      fun bad => valid (.inr bad)
    unfold View.attribute
    rw [View.select.eq_def, ite_eq_right direct]
    simp only [bind, Option.bind, good, ↓reduceIte]
    split at ok
    · rename_i eq
      cases ok
      simp [eq, View.skip, advance, le]
    · rename_i eq
      split at ok
      · rename_i allowed
        cases ok
        simp only [eq, View.skip, advance, le, allowed, ↓reduceIte]
      · contradiction
    · rename_i eq
      cases ok
      simp [eq, View.skip]
    · contradiction

private theorem attrs {ss : List Spec} (ok : widths h ss = some n) (le : pos + n ≤ h.stop) :
    v.attributes h pos ss = some (pos + n) := by
  induction ss generalizing n pos with
  | nil => cases ok; rfl
  | cons s ss ih =>
    obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp rest
    have a := attr (v := v) (pos := pos) hx (by omega)
    have b := ih (pos := pos + x) hy (by omega)
    simp [View.attributes, a, b, Nat.add_assoc]

private theorem digit {stop : Nat} (lt : pos < stop) (small : code < 128)
    (eq : (v.byte pos).toNat = code) : v.uleb stop pos = some (code, pos + 1) := by
  unfold View.uleb
  rw [View.leb, ite_eq_left lt]
  simp [eq, small, Wire.Leb.unsigned, show code < 2 ^ 64 by omega]

variable {m : Machine} {a : Framing.Active}

theorem leaf (ok : leafWidth a code = some n) (digitEq : (m.info.byte pos).toNat = code)
    (lt : pos + (1 + n) < a.header.stop) (lim : a.header.stop ≤ m.info.size) :
    m.step ⟨pos, some a⟩ =
      some (⟨a.header.id, ⟨pos, pos + (1 + n)⟩, some code⟩, ⟨pos + (1 + n), some a⟩) := by
  obtain ⟨d, found, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · rename_i valid
    obtain ⟨depth, nz, small, children, nested, tag⟩ := valid
    have num := digit (stop := a.header.stop) (by omega) small digitEq
    have fields := attrs (v := m.info) (pos := pos + 1) ok (by omega)
    have bound : pos ≤ a.header.stop := by omega
    have ne := Nat.ne_of_lt lt
    simp only [Machine.step, Machine.read, bound, lim, and_self, ↓reduceIte,
      View.event, bind, Option.bind, num, nz, found, fields, Nat.add_assoc,
      Framing.transition, depth, nested, tag, children, Framing.transition.finish]
    simp [Except.toOption, depth, show (a.depth == 0) = false by simpa,
      show (pos + (1 + n) == a.header.stop) = false by simpa, Framing.project,
      Traversal.Record.extent, Framing.after,
      show pos + (1 + n) ≤ m.info.size by omega]
  · contradiction

theorem jump {count : Nat} (ready : Framing.Reached m.session ⟨pos, some a⟩)
    (ok : leafWidth a code = some n) (codes : Codes m.info pos (1 + n) count code)
    (lt : pos + count * (1 + n) < a.header.stop) (lim : a.header.stop ≤ m.info.size) :
    Framing.Reached m.session ⟨pos + count * (1 + n), some a⟩ := by
  induction count with
  | zero => simpa using ready
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at lt ⊢
    have prior := ih (fun j le => codes j (by omega)) (by omega)
    have one := step (leaf ok (codes k (by omega)) lt lim)
    exact .next prior (single one (Nat.le_refl _)).1

theorem codes_join {stride k : Nat} (x : Codes v pos stride n code)
    (y : Codes v (pos + n * stride) stride k code) : Codes v pos stride (n + k) code := by
  intro i hi
  by_cases h : i < n
  · exact x i h
  · have eq := y (i - n) (by omega)
    rwa [Nat.add_assoc, ← Nat.add_mul, show n + (i - n) = i by omega] at eq

end Silmaril.Proofs.Dwarf.Info.Packed
