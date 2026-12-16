module

public import Silmaril.SSA.AssertionCompleteness.Targets.Defs

/-!
# Pure transitions in Neel Krishnaswami's flowchart calculus

The program counter and loop data inhabit one type. A pure expression
computes either an exit value or the next counter and data.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionFlowcharts.PureLoop

open _root_.SSA Ref AssertionCompleteness

variable {S : Sig} {Γ : Ctx S} {A B : S.Ty}

abbrev Transition (Γ : Ctx S) (A B : S.Ty) := Tm S .pure (A :: Γ) (.sum B A)

/-- A test with one exit and one recursive edge. -/
def body (v : Transition Γ A B) : LTm S Γ (.prod (.arr B) (.arr A)) (.lab (.arr A)) :=
  .lam (.case v (.app (.fst .stoup) (.var .z)) (.app (.snd .stoup) (.var .z)))

/-- The actual region in the pinned sequential syntax. -/
def run (v : Transition Γ A B) (x : Tm S .pure Γ A) : Reg S Γ (.arr B) :=
  .app (.fix .stoup (body v)) x

/-- Subdivide every round into two. The left tag first passes
the state unchanged to the right tag. The right tag evaluates the
original transition and reenters at the left tag on a back edge. -/
def subdivide (v : Transition Γ A B) : Transition Γ (.sum A A) B :=
  .case (.var .z) (.inr (.inr (.var .z)))
    (.case (v.ren Ren.wk.lift) (.inl (.var .z)) (.inr (.inl (.var .z))))

/-- A silent back edge, polymorphic in the exit type. -/
def forever (Γ : Ctx S) (B : S.Ty) : Reg S Γ (.arr B) :=
  .app (.fix .stoup (.snd .stoup)) .unit

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] (I : Model N S W)

/-- Finite paths of the given transition. The input environment stays
fixed while the loop argument changes. -/
inductive Ends (v : Transition Γ A B) (γ : I.env Γ) (y : I.ty B) : I.ty A → Prop
  | exit {a} : I.val v (γ, a) = .inl y → Ends v γ y a
  | step {a a'} : I.val v (γ, a) = .inr a' → Ends v γ y a' → Ends v γ y a

/-- The only effect law used by the construction. Both arms of the
test are jumps. Their join should guarantee all three predicates. -/
def PureJoin (e : EffAlg I) : Prop :=
  ∀ Δ, e.fx (e.join (e.one (Γ := Δ)) e.one) = Fx.one

variable {I} {l : S.LTy}

/-- Ordinary derivability with a certificate for the C3 rules. -/
def Control (sg : Specs I) (e : EffAlg I) (L : LTyR I Γ l)
    (r s : RTm I Γ l .reg) (P : Assn I Γ) : Prop :=
  ∃ d : Der sg e (.eqReg L r s P), ControlEq d

end Silmaril.SSA.AssertionFlowcharts.PureLoop
