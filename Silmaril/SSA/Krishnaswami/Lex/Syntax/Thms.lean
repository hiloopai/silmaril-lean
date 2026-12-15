module

public import Silmaril.SSA.Krishnaswami.Lab.Record.Thms
public import Silmaril.SSA.Krishnaswami.Trans.CLemmas.Thms
public import Silmaril.SSA.Krishnaswami.Trans.CSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Syntax.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Lexical SSA: syntax, and the translation to λ_lab (ssa.md §1.1, §1.2, §2.1, §2.2)

`Rgn S Γ L` is the set of derivations of `Γ ⊢ r ▷ L`, for λ_SSA under the restrictions of
ssa.md §2.1: two effects, and pure variables.  Expressions are the terms of λ_iter.

A label context is a list of argument types and a label is a de Bruijn index into it
(`SSA/Lab/Record.lean`).  A where-block `r where (ℓᵢ(xᵢ) : {tᵢ},)ᵢ` declaring the labels `N` is
`Rgn.wh N r W`, where `W` gives the block `tᵢ` of each label of `N`; `r` and the blocks are typed
in the label context `N ++ L`.

`Rgn.tr` is the translation `⟦−⟧` of ssa.md §2.2.  Since the syntax is intrinsically typed, its
type is (E1).  `LTm.whBody` and `LTm.whFix` are `B_W` and `F_W`, as functions of the translated
blocks.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

/-- Regions of lexical SSA: `Rgn S Γ L` is `Γ ⊢ r ▷ L`. -/
inductive Rgn (S : Sig) : Ctx S → Ctx S → Type
  /-- `br ℓ a`, with `a` pure -/
  | br {Γ L : Ctx S} {A : S.Ty} : Var L A → Tm S .pure Γ A → Rgn S Γ L
  /-- `let x = a; r` -/
  | let_ {ε : Eff} {Γ L : Ctx S} {A : S.Ty} : Tm S ε Γ A → Rgn S (A :: Γ) L → Rgn S Γ L
  /-- `let (x, y) = e; r` -/
  | letpair {ε : Eff} {Γ L : Ctx S} {A B : S.Ty} :
      Tm S ε Γ (.prod A B) → Rgn S (B :: A :: Γ) L → Rgn S Γ L
  /-- `case e {ιl x : r, ιr y : s}` -/
  | case {ε : Eff} {Γ L : Ctx S} {A B : S.Ty} :
      Tm S ε Γ (.sum A B) → Rgn S (A :: Γ) L → Rgn S (B :: Γ) L → Rgn S Γ L
  /-- `r where (ℓᵢ(xᵢ) : {tᵢ},)ᵢ`, declaring the labels `N` -/
  | wh {Γ L : Ctx S} (N : Ctx S) :
      Rgn S Γ (N ++ L) → (∀ ⦃A : S.Ty⦄, Var N A → Rgn S (A :: Γ) (N ++ L)) → Rgn S Γ L

/-- The blocks of a where-block that declares the labels `N` in label context `L`. -/
abbrev Blocks (S : Sig) (Γ L N : Ctx S) : Type := ∀ ⦃A : S.Ty⦄, Var N A → Rgn S (A :: Γ) (N ++ L)

namespace LTm

variable {Γ : Ctx S} {K : Ctx S}

/-- `B_W`: the body of the fix of a where-block, an `N`-record in stoup `k'' : ⟦K⟧ & ⟦N⟧`. -/
def whBody (N : Ctx S) (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K))) :
    Lbl S Γ (.prod (lty K) (lty N)) (lty N) :=
  rcd N fun _ x => .lam (.slet (cat N (.fst .stoup) (.snd .stoup)) (w x))

/-- `F_W = fix k (k''. B_W)`: the record of the blocks, an `N`-record in stoup `k : ⟦K⟧`. -/
def whFix (N : Ctx S) (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K))) :
    Lbl S Γ (lty K) (lty N) :=
  .fix .stoup (whBody N w)

end LTm

namespace Rgn

open LTm

variable {Γ Δ : Ctx S} {L : Ctx S}

/-- Rename the value variables of a region. -/
def ren : {Γ Δ L : Ctx S} → Rgn S Γ L → Ren Γ Δ → Rgn S Δ L
  | _, _, _, .br x a, ρ => .br x (a.ren ρ)
  | _, _, _, .let_ a r, ρ => .let_ (a.ren ρ) (r.ren ρ.lift)
  | _, _, _, .letpair e r, ρ => .letpair (e.ren ρ) (r.ren ρ.lift.lift)
  | _, _, _, .case e r s, ρ => .case (e.ren ρ) (r.ren ρ.lift) (s.ren ρ.lift)
  | _, _, _, .wh N r W, ρ => .wh N (r.ren ρ) fun _ x => (W x).ren ρ.lift

/-- The translation `⟦r⟧` of a region to λ_lab (ssa.md §2.2).  Its type is (E1). -/
def tr : {Γ L : Ctx S} → Rgn S Γ L → Reg S Γ (lty L)
  | _, _, .br x a => .app (proj x .stoup) a
  | _, _, .let_ a r => a.C r.tr
  | _, _, .letpair e r => e.C (.letpair (.var .z) (r.tr.ren Ren.wk.lift.lift))
  | _, _, .case e r s =>
      e.C (.case (.var .z) (r.tr.ren Ren.wk.lift) (s.tr.ren Ren.wk.lift))
  | _, _, .wh N r W => .slet (cat N .stoup (whFix N fun _ x => (W x).tr)) r.tr

end Rgn

end SSA
