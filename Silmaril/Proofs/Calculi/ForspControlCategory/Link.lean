module

public import Silmaril.Calculi.ForspControlCategory.Ports.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Reflection.Thms

/-! # Composition by binding all external exits exactly once -/

public section
namespace Silmaril.Calculi.ForspControlCategory.Proofs

open CategoryTheory ForspControl
open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Eval Follow)

variable {α Φ W : Type} {input : Env α} {instr : Instr α Φ W}
  {m n p : Nat} {a : Entries Φ m} {b : Entries Φ n} {i : Fin m}
  {s t : W} {x y v : Value α} {k : Nat}

private theorem skip_old (input : Env α) (x y : Value α) (i : Nat) :
    extend (extend input x) y (DeBruijn.lift Nat.succ i) = extend input y i := by
  cases i <;> rfl

private theorem followed (j : Fin n) :
    Follow instr (extend input x) (handlers b) j.val y s k v t ↔
      Eval instr (extend input y) (b j) s k v t := by
  constructor
  · intro h
    cases h with
    | exit outside => omega
    | step _ block tail =>
        obtain ⟨l, rfl, h⟩ := block.of_renameLabels
        cases tail with
        | step inside => omega
        | exit =>
            rw [Nat.add_sub_cancel_left]
            exact h.of_renameVars (skip_old input x y)
  · intro h
    have block := (h.renameVars (skip_old input x y)).renameLabels (n + ·)
    have tail : Follow instr (extend input x) (handlers b) (n + k) v t k v t := by
      simpa using (Follow.exit (instr := instr) (env := extend input x) (blocks := handlers b)
        (value := v) (s := t) (Nat.le_add_right n k))
    exact .step j.isLt block tail

theorem link_iff (ha : Bounded input instr a n) :
    Eval instr (extend input x) (link a b i) s k v t ↔
      ∃ j : Fin n, ∃ y u, Eval instr (extend input x) (a i) s j.val y u ∧
        Eval instr (extend input y) (b j) u k v t := by
  constructor
  · intro h
    cases h with
    | cfg first tail =>
        let j := Fin.mk _ (ha _ _ _ _ _ _ first)
        exact ⟨j, _, _, first, (followed j).mp tail⟩
  · rintro ⟨j, _, _, first, second⟩
    exact .cfg first ((followed j).mpr second)

theorem bounded_link (ha : Bounded input instr a n) (hb : Bounded input instr b p) :
    Bounded input instr (link a b) p := by
  intro i x s k v t h
  obtain ⟨_, _, _, _, r⟩ := (link_iff ha).mp h
  exact hb _ _ _ _ _ _ r

theorem source_link (ha : Bounded input instr a n) :
    sourceRel input instr (link a b) p = sourceRel input instr a n ≫ sourceRel input instr b p := by
  apply RelCat.Hom.ext
  apply Set.ext
  rintro ⟨⟨i, x, s⟩, ⟨l, v, t⟩⟩
  constructor
  · intro h
    obtain ⟨j, y, u, h, k⟩ := (link_iff ha).mp h
    exact ⟨(j, y, u), h, k⟩
  · rintro ⟨⟨j, y, u⟩, h, k⟩
    exact (link_iff ha).mpr ⟨j, y, u, h, k⟩

theorem source_wire :
    sourceRel input instr (wire m) m = 𝟙 (Port α W m) := by
  apply RelCat.Hom.ext
  apply Set.ext
  rintro ⟨⟨⟨i, hi⟩, x, s⟩, ⟨⟨j, hj⟩, v, t⟩⟩
  constructor
  · intro h
    cases h with | br h => cases h; rfl
  · intro h
    cases h
    exact .br .var

end Silmaril.Calculi.ForspControlCategory.Proofs
