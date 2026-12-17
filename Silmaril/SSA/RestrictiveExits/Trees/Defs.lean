module

public import Silmaril.SSA.Krishnaswami.Conc.Embed.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Ctx.Thms

/-! # Immediate exits in Neel Krishnaswami's threaded calculus

See `NOTICES/KrishnaswamiSSA` and *ssa-v2*, `notes/concurrent/theorems.md` §6.1.
-/

@[expose] public section

namespace Silmaril.SSA.RestrictiveExits.Trees

open _root_.SSA _root_.SSA.Ref
variable {N : Type} [DecidableEq N] [Infinite N] {S : Sig} {W : Type} [NomSepAlg N W]
  {I : Ref.Model N S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

/-- At this environment the region is literally a return, or the label
is literally a return at every incoming entry. No execution is needed. -/
def Returns (γ : I.env Γ) : {p : S.CTy} → CTm T Γ l p → Prop
  | .reg, r => ∃ x, r.den γ = Tree.ret x
  | .lab _, t => ∀ y, ∃ x, t.den γ y = Tree.ret x

end Silmaril.SSA.RestrictiveExits.Trees
