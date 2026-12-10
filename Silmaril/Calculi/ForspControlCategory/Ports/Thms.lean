module

public import Silmaril.Calculi.ForspControlCategory.Ports.Defs
import Silmaril.Proofs.Calculi.ForspControlCategory.Link
import Silmaril.Proofs.Calculi.ForspControlCategory.Ports

/-! # Composition on both sides of the compiler -/

public section
namespace Silmaril.Calculi.ForspControlCategory

open CategoryTheory ForspControl
open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Eval)

variable {α Φ W : Type} {rel : Spec α Φ W} {input : Env α} {instr : Instr α Φ W}
  {m n l : Nat} {a : Entries Φ m} {b : Entries Φ n} {i : Fin m}
  {s t : W} {x v : Value α} {k : Nat}
  {p q : Program α Φ} {f : Arrow α W m n} {g : Arrow α W n l}

theorem bounded_wire : Bounded input instr (wire m) m := by
  intro i _ _ _ _ _ h
  cases h; exact i.isLt

theorem source_wire : sourceRel input instr (wire m) m = 𝟙 (Port α W m) :=
  Proofs.source_wire

/-- The first exit picks the second entry. Only its argument and world pass
through. Both computations see the same ambient environment. -/
theorem link_iff (ha : Bounded input instr a n) :
    Eval instr (extend input x) (link a b i) s k v t ↔
      ∃ j : Fin n, ∃ y u, Eval instr (extend input x) (a i) s j.val y u ∧
        Eval instr (extend input y) (b j) u k v t :=
  Proofs.link_iff ha

theorem Bounded.link (ha : Bounded input instr a n) (hb : Bounded input instr b l) :
    Bounded input instr (ForspControlCategory.link a b) l :=
  Proofs.bounded_link ha hb

theorem source_link (ha : Bounded input instr a n) :
    sourceRel input instr (link a b) l = sourceRel input instr a n ≫ sourceRel input instr b l :=
  Proofs.source_link ha

theorem frame_injective (xs : Code α Φ) : Function.Injective (frame (m := m) (W := W) xs) :=
  Proofs.frame_injective xs

theorem Realizes.eq (h : Realizes rel p f) : targetRel rel p m n = f :=
  Proofs.realizes_eq h

theorem realizes_skip : Realizes rel .skip (𝟙 (Port α W m)) :=
  Proofs.realizes_skip

theorem Realizes.seq (hp : Realizes rel p f) (hq : Realizes rel q g) :
    Realizes rel (p.seq q) (f ≫ g) :=
  Proofs.realizes_seq hp hq

/-- Uniform, exhaustive agreement, even on a nonempty stack suffix. -/
theorem compile_realizes (H : Exact rel input instr) (ha : Bounded input instr a n) :
    Realizes rel (compile a) (sourceRel input instr a n) :=
  Proofs.compile_realizes H ha

theorem compile_eq (H : Exact rel input instr) (ha : Bounded input instr a n) :
    targetRel rel (compile a) m n = sourceRel input instr a n :=
  (compile_realizes H ha).eq

/-- Compare the entire successful store sets of two distinct target programs. -/
theorem compile_link (H : Exact rel input instr) (ha : Bounded input instr a n)
    (hb : Bounded input instr b l) (xs : Code α Φ) (z : Port α W m) (out : Store α Φ W) :
    ForspCategory.denote rules rel (compile (link a b)) (frame xs z) (.ok out) ↔
      ForspCategory.denote rules rel ((compile a).seq (compile b)) (frame xs z) (.ok out) := by
  rw [compile_realizes H (ha.link hb) xs z out, source_link ha]
  exact ((compile_realizes H ha).seq (compile_realizes H hb) xs z out).symm

end Silmaril.Calculi.ForspControlCategory
