module

public import Silmaril.SSA.Refinement.UniformReserve.Standard.Thms

/-!
# Covering the target invariant

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.SC.Std.UniformReserve

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {l k m m' : sigD16.LTy} {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {M : LTyR (thr A).parts Γ m} {M' : LTyR (thr A).parts Γ m'} {s : CTm (thr A) Γ ξ l (.lab k)}
  {h : CTm (thr A) Γ ξ m' (.lab m)} {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)}
  {t' : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

/-- Every target entry and admitted part, including its obligation, has
a source preimage. Its names need not be in the target's known set. -/
def Onto (h : CTm (thr A) Γ ξ m' (.lab m)) (M : LTyR (thr A).parts Γ m)
    (M' : LTyR (thr A).parts Γ m') : Prop :=
  ∀ γ y, ∀ q ∈ M'.at γ y, ∃ x, q ∈ M.at γ x ∧ h.den γ x = Tree.ret y

end SSA.Designated.SC.Std.UniformReserve
