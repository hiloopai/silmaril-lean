module

public import Silmaril.SSA.Refinement.UniformSwap.Typed.Thms

/-!
# The finite set of critical source names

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

/-- The input atoms outside the parameters and owned part that
some good context can isolate. Independent of *both* projections
and target bodies. Membership need not be decidable effectively. -/
noncomputable def critical (u : CTm T Γ ξ l (.lab m)) (γ : I.env Γ) (x : I.lab m)
    (p : Part A W T.Fml) : Finset A :=
  letI := Classical.decPred (Pool.UniformSwap.Isolates I.Mt T.sem (u.den γ) (supp γ) x p)
  (supp x \ (supp γ ∪ supp p)).filter (Pool.UniformSwap.Isolates I.Mt T.sem (u.den γ) (supp γ) x p)

/-- Name retention only for the critical subset of each entry. -/
def Retains (M : LTyR T.parts Γ m) (u : CTm T Γ ξ l (.lab m)) (h : CTm T Γ ξ m' (.lab m)) : Prop :=
  ∀ γ x q y, q ∈ M.at γ x → h.den γ x = Tree.ret y → critical u γ x q.1 ⊆ supp y

end SSA.Designated.Ref.UniformSwap
