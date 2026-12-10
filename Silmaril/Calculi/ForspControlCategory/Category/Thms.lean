module

public import Silmaril.Calculi.ForspControlCategory.Category.Defs

/-! # A faithful compiler functor that commutes with interpretation -/

public section
namespace Silmaril.Calculi.ForspControlCategory

open CategoryTheory ForspControl
open Silmaril.Isotope.LambdaSSA.Semantics (Env)

variable {α Φ W : Type} {rel : Spec α Φ W} {input : Env α} {instr : Instr α Φ W}
  {m n l : Nat} {a : Entries Φ m} {b : Entries Φ n}
  {p q : Program α Φ} {f : Arrow α W m n} {g : Arrow α W n l}

theorem sourceArrow_link (ha : Bounded input instr a n) (hb : Bounded input instr b l) :
    sourceArrow (ha.link hb) = sourceArrow ha ≫ sourceArrow hb :=
  Subtype.ext (source_link ha)

theorem targetArrow_seq (hp : Realizes rel p f) (hq : Realizes rel q g) :
    targetArrow (hp.seq hq) = targetArrow hp ≫ targetArrow hq :=
  Subtype.ext ((hp.seq hq).eq.trans (congrArg₂ (· ≫ ·) hp.eq.symm hq.eq.symm))

variable (H : Exact rel input instr)

/-- Computing on representatives gives precisely the functor on arrows. -/
theorem compiler_map (ha : Bounded input instr a n) :
    (compiler H).map (sourceArrow ha) = targetArrow (compile_realizes H ha) :=
  Subtype.ext (compile_eq H ha).symm

/-- The triangle of interpretation functors commutes. -/
theorem compiler_meaning : compiler H ⋙ meaning (forsp rel) = meaning (ssa input instr) := rfl

instance : (compiler H).Faithful where
  map_injective eq := by
    have same := congrArg Subtype.val eq
    exact Subtype.ext same

end Silmaril.Calculi.ForspControlCategory
