module

public import Silmaril.SSA.Refinement.UniformDer.Finite.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Feedback.Thms

/-!
# One private input in a typed SC label

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.Ref.UniformSwap

open _root_.SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

/-- A source label has an input whose private name is isolated.
The projection identifies eligible names only. Neither the target
body nor a target run occurs in this predicate. -/
def IsolatedInput (M : LTyR T.parts Γ m) (u : CTm T Γ ξ l (.lab m))
    (h : CTm T Γ ξ m' (.lab m)) : Prop :=
  ∃ γ x q y a, q ∈ M.at γ x ∧ h.den γ x = Tree.ret y ∧
    a ∈ supp x ∧ a ∉ supp γ ∪ supp y ∪ supp q.1 ∧
    Pool.UniformSwap.Isolates I.Mt T.sem (u.den γ) (supp γ) x q.1 a

/-- The one-atom form of the criterion on a single-thread start.
The named context can mention either atom. -/
def PrivateSwaps (M : LTyR T.parts Γ m) (u : CTm T Γ ξ l (.lab m))
    (h : CTm T Γ ξ m' (.lab m)) : Prop :=
  ∀ γ x q y a, q ∈ M.at γ x → h.den γ x = Tree.ret y →
    a ∈ supp x → a ∉ supp γ ∪ supp y ∪ supp q.1 →
    ∀ D : Finset A, supp γ ∪ supp x ∪ supp q.1 ⊆ D → ∀ b ∉ D,
      LeRev I.Mt T.sem (insert b D) (u.den γ x) (u.den γ (FinPerm.swap a b • x)) q.1

end SSA.Designated.Ref.UniformSwap
