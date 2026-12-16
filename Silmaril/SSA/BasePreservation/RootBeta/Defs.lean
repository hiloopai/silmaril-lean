module

public import Silmaril.SSA.BasePreservation.Expansion.Thms
public import Silmaril.SSA.BasePreservation.Expansion.Value.Thms
public import Silmaril.SSA.BasePreservation.Parallel.Thms

/-!
# Root β steps that do not substitute for the stoup

New results on Neel Krishnaswami's *ssa-v2*, base S7.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.BasePreservation.RootBeta

open Ref SSA.Std BaseStructure
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

/-- Select the four value rules of `RegBeta`, excluding stoup substitution. -/
def valueHead : RTm (model N) Γ l .reg → Prop
  | .let_ .. | .letpair .. | .case .. => True
  | _ => False

/-- Select both projections among the label β rules. -/
def projection {k : sig.LTy} : RTm (model N) Γ l (.lab k) → Prop
  | .fst .. | .snd .. => True
  | _ => False

/-- The five head contraction rules for value substitutions. -/
inductive ValueStep : RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Prop
  | value {r s : RTm (model N) Γ l .reg} : RegBeta r s → valueHead r → ValueStep r s
  | arrow {A : sig.Ty} (r : RTm (model N) (A :: Γ) l .reg) (v : Tm sig .pure Γ A) :
      ValueStep (.app (.lam r) v) (r.subst₁ v)

/-- Contract at the roots of disjoint subprograms, traversing only parallel nodes.
Each of the two threads and the sequential continuation may change. -/
inductive InParallel : {Γ : Ctx sig} → {l : sig.LTy} →
    RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Prop
  | same {Γ : Ctx sig} {l : sig.LTy} (r : RTm (model N) Γ l .reg) : InParallel r r
  | step {Γ : Ctx sig} {l : sig.LTy} {r s : RTm (model N) Γ l .reg} : ValueStep r s → InParallel r s
  | par {Γ : Ctx sig} {l : sig.LTy} {A B : sig.Ty} {x x' : RTm (model N) Γ (.arr A) .reg}
      {y y' : RTm (model N) Γ (.arr B) .reg} {t t' : RTm (model N) (B :: A :: Γ) l .reg} :
      InParallel x x' → InParallel y y' → InParallel t t' → InParallel (.par x y t) (.par x' y' t')

namespace Test

open Expansion.Value

/-- Five ways to bind the known left bit to the probe. -/
inductive Form
  | let_ | pair | inl | inr | arrow

variable (N)

/-- A constant left bit makes the existing observation functional. -/
noncomputable def reduced : RTm (model N) [] (.arr .unit) .reg := probe N (.inl .unit)

/-- With a bit variable the same test is ambiguous on some environments. -/
noncomputable def redex : Form → RTm (model N) [] (.arr .unit) .reg
  | .let_ => .let_ (.inl .unit) (probe N (.var .z))
  | .pair => .letpair (.pair .unit (.inl .unit)) (probe N (.var .z))
  | .inl => .case (.inl (.inl .unit)) (probe N (.var .z)) (probe N (.var .z))
  | .inr => .case (.inr (.inl .unit)) (probe N (.var .z)) (probe N (.var .z))
  | .arrow => .app (.lam (probe N (.var .z))) (.inl .unit)

end Test
end SSA.BasePreservation.RootBeta
