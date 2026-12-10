module

public import Silmaril.Logic.Isabelle.Logics.ZF.Defs
public import Silmaril.Logic.Isabelle.Logics.ZF.Algebra.Thms

/-! # Well-founded interpretation of nested replacement terms -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.ZF

/-- Function interpretations indexed by symbol, then by arity. -/
abbrev Ops (M : Type*) := ℕ → (n : ℕ) → (Fin n → M) → M

variable {M : Type*} [Membership M M] (A : Algebra M)

/-- Only the binary relation numbered zero is used for membership. -/
def relation : (n : ℕ) → ℕ → (Fin n → M) → Prop
  | 2, 0, xs => xs 0 ∈ xs 1
  | _, _, _ => False

abbrev interpret (f : Ops M) : FOL.Model :=
  ⟨M, ⟨A.empty⟩, fun {n} o => f o n, fun {n} => relation n⟩

/-- At positive arities a replacement symbol specifies a unique predicate.
The earlier operations interpret that predicate, including its parameters. -/
noncomputable def install (f : Ops M) : Ops M := open Classical in
  fun o n => match n with
  | 0 => fun _ => if o = 1 then A.infinite else A.empty
  | l + 1 => fun xs =>
    if o = 2 then A.power (xs 0)
    else if o = 3 then A.bigUnion (xs 0)
    else if h : ∃ P : FOL.Formula (l + 2), symbol P = o then
      A.image (xs 0) fun x y =>
        FOL.holds (interpret A f) (Fin.cons y (Fin.cons x (Fin.tail xs))) h.choose
    else A.empty

/-- Stage n has already assigned all symbols below n. -/
noncomputable def stage : ℕ → Ops M
  | 0 => fun _ _ _ => A.empty
  | n + 1 => fun o => if o = n then install A (stage n) o else stage n o

noncomputable def operations : Ops M := fun o => install A (stage A o) o

/-- Expansion of the original membership structure with the same carrier. -/
noncomputable abbrev model : FOL.Model := interpret A (operations A)

end Silmaril.Logic.Isabelle.Logics.ZF
