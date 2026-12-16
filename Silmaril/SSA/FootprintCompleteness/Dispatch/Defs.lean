module

public import Silmaril.SSA.FootprintCompleteness.Defs

/-!
# Tagged exits for Neel Krishnaswami’s SSA

New application of the original `LTy.erase`, `LTm` and `LTyR.at`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.FootprintCompleteness

open Ref SSA.Std Silmaril.SSA.AssertionCompleteness

/-- Route the newest value to its indicated exit. A product of labels
is represented by a sum of tagged data. There is no tag for `top`. -/
def body {S : Sig} : (l : S.LTy) → {Γ : Ctx S} → Reg S (l.erase :: Γ) l
  | .arr _, _ => .app .stoup (.var .z)
  | .top, _ => .abort (.var .z)
  | .prod l m, _ => .case (.var .z) (.slet (.fst .stoup) (body l)) (.slet (.snd .stoup) (body m))

/-- A real label term, with no actions, ghost code or recursion. -/
def dispatcher {S : Sig} (l : S.LTy) {Γ : Ctx S} : LTm S Γ l (.lab (.arr l.erase)) :=
  .lam (body l)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

/-- The input assertion of the dispatcher retains the post of each individual exit. -/
noncomputable def packed (L : LTyR (model N) Γ l) : Assn (model N) (l.erase :: Γ) where
  sat δ := L.at δ.1 δ.2
  smul_mem π δ w h := LTyR.at_smul_mem π L δ.1 δ.2 w h

/-- Bind the exits of the tagged program to the original product of labels. -/
noncomputable def route (l : sig.LTy) (r : RTm (model N) Γ (.arr l.erase) .reg) : RTm (model N) Γ l .reg :=
  .slet (realize (model N) (dispatcher l)) r

end SSA.FootprintCompleteness
