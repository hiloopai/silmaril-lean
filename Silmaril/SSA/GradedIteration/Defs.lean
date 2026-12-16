module

public import Mathlib.Order.Closure
public import Silmaril.SSA.Krishnaswami.Trans.Defs.Thms

/-!
# Grading Neel Krishnaswami's direct and label calculi

New extension of *λ_iter, EEC with iteration, and the label calculus*,
§7, open point 3. See `NOTICES/KrishnaswamiSSA` for the source and
`docs/projects/compilers/ssa-graded-iteration.md` for the model assumptions.
-/

@[expose] public section

namespace SSA.GradedIteration

universe g
variable {S : Sig} {G : Type g} [SemilatticeSup G] [OrderBot G]

/-- Instruction bounds and the least closed loop bound. The native effect
index continues to distinguish pure values from computations. -/
structure Grades (S : Sig) (G : Type g) [SemilatticeSup G] where
  cost : S.EOp → G
  loop : ClosureOperator G

namespace Grades

variable (d : Grades S G)

/-- Structural upper bound. The initial state is computed once. -/
def direct {ε : Eff} {Γ : Ctx S} {A : S.Ty} : Tm S ε Γ A → G
  | .var _ => ⊥
  | .unit => ⊥
  | .pop _ a => direct a
  | .eop f a => direct a ⊔ d.cost f
  | .let_ a b => direct a ⊔ direct b
  | .pair a b => direct a ⊔ direct b
  | .letpair a b => direct a ⊔ direct b
  | .inl a => direct a
  | .inr a => direct a
  | .case a b c => direct a ⊔ (direct b ⊔ direct c)
  | .abort a => direct a
  | .iter a b => direct a ⊔ d.loop (direct b)

/-- Bound the computation from the accepted payload to the ambient stoup.
For a region there is no extra payload. Feedback repeats the body `t`,
then runs the external handler `s`. -/
def control {Γ : Ctx S} {L : S.LTy} {P : S.CTy} : LTm S Γ L P → G
  | .stoup => ⊥
  | .top => ⊥
  | .fst t => control t
  | .snd t => control t
  | .pair t u => control t ⊔ control u
  | .lam r => control r
  | .fix s t => d.loop (control t) ⊔ control s
  | .app t _ => control t
  | .let_ _ r => control r
  | .letpair _ r => control r
  | .op f _ r => d.cost f ⊔ control r
  | .case _ r s => control r ⊔ control s
  | .abort _ => ⊥
  | .slet t u => control u ⊔ control t

end Grades

/-- Add a fixed capability for unbounded iteration. -/
def withLoop (δ : G) : ClosureOperator G where
  toFun a := a ⊔ δ
  monotone' _ _ h := sup_le_sup_right h _
  le_closure' _ := le_sup_left
  idempotent' _ := by rw [sup_assoc, sup_idem]

/-- The two-point bounds of the notes. A loop or an effectful
instruction always contributes the upper bound. -/
def boolean (S : Sig) : Grades S Bool :=
  ⟨fun _ => true, withLoop true⟩

end SSA.GradedIteration
