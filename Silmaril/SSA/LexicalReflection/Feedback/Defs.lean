module

public import Silmaril.SSA.LexicalReflection.Expressions.Thms

/-! Single-label feedback on Neel Krishnaswami's lexical regions. -/

@[expose] public section

namespace SSA.LexicalReflection

open Rgn

variable {S : Sig} {Γ L : Ctx S} {A B : S.Ty}

/-- Copair continuations on a tagged input. -/
def branch (k : Rgn S (A :: Γ) L) (l : Rgn S (B :: Γ) L) :
    Rgn S (.sum A B :: Γ) L :=
  .case (.var (ε := .pure) .z) (k.ren Ren.wk.lift) (l.ren Ren.wk.lift)

/-- Forward the current parameter. -/
def jump (x : Var L A) : Rgn S (A :: Γ) L := .br x (.var .z)

/-- Start the recursive block on the current parameter. -/
def call (s : Rgn S (A :: Γ) (A :: L)) : Rgn S (A :: Γ) L :=
  loop (jump .z) (s.ren Ren.wk.lift)

/-- Substitute at the newest exit and forward the ambient exits. -/
def replace (k : Rgn S (A :: Γ) L) : LSubst S Γ (A :: L) L
  | _, .z => k
  | _, .s x => jump x

end SSA.LexicalReflection
