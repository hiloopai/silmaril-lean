module

public import Silmaril.SSA.LexicalReflection.Closure.Thms
public import Silmaril.SSA.LexEquations.Normal.Thms

/-! Packing labels on Neel Krishnaswami's original lexical syntax. -/

@[expose] public section

namespace SSA.LexicalReflection

open Rgn LexEquations

variable {S : Sig} {Γ K L : Ctx S}

/-- Sum of the label parameter types, with an initial empty summand. -/
abbrev Tag (K : Ctx S) : S.Ty := (lty K).erase

/-- Encode an exit as an injection into the chosen tag label. -/
def pack (K : Ctx S) (x : Var L (Tag K)) : LSubst S Γ K L :=
  fun _ y => .br x (exitTag y (.var .z))

/-- Decode a tag by case analysis, running the corresponding component. -/
def dispatch : (K : Ctx S) → LSubst S Γ K L → Rgn S (Tag K :: Γ) L
  | [], _ => Rgn.abort (.var .z)
  | _ :: K, f => .case (.var (ε := .pure) .z)
      ((dispatch K (fun _ x => f (.s x))).ren Ren.wk.lift) ((f .z).ren Ren.wk.lift)

/-- Replace one mutual group by a single label whose body dispatches
to the old blocks. External exits are left alone. -/
def packWhere (K : Ctx S) (r : Rgn S Γ (K ++ L)) (W : Blocks S Γ L K) : Rgn S Γ L :=
  let f := LSubst.ext [Tag K] (pack K .z)
  .wh [Tag K] (r.lsubst f) (Blocks.one ((dispatch K W).lsubst f.wk))

/-- Every where declares exactly one label. External exits are arbitrary. -/
def Unary : {Γ L : Ctx S} → Rgn S Γ L → Prop
  | _, _, .br _ _ => True
  | _, _, .let_ _ r | _, _, .letpair _ r => Unary r
  | _, _, .case _ r s => Unary r ∧ Unary s
  | _, _, .wh N r W => N.length = 1 ∧ Unary r ∧ ∀ ⦃A : S.Ty⦄ (x : Var N A), Unary (W x)

/-- Pack each group independently, retaining the original exit interface. -/
def unary : {Γ L : Ctx S} → Rgn S Γ L → Rgn S Γ L
  | _, _, .br x a => .br x a
  | _, _, .let_ a r => .let_ a (unary r)
  | _, _, .letpair a r => .letpair a (unary r)
  | _, _, .case a r s => .case a (unary r) (unary s)
  | _, _, .wh N r W => packWhere N (unary r) fun _ x => unary (W x)

end SSA.LexicalReflection
