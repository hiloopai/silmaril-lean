module

public import Silmaril.SSA.Refinement.UniformSwap.RankTyped.Defs
public import Silmaril.SSA.Refinement.UniformSwap.RankOrdinal.Thms

/-!
# An ordinal inequality on two label terms

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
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

/-- Compare two *syntax terms*. Only observers in which both
mark-to-mark relations are accessible at the start and the second
rank is at least `ω` need checking. -/
def NoRankDrop (M : LTyR T.parts Γ m) (u v : CTm T Γ ξ l (.lab m)) : Prop :=
  ∀ γ x p, p ∈ M.at γ x → ∀ D, supp γ ∪ supp x ⊆ D →
    ∀ (E : Pool.Env A W T.Fml (I.lab l)) [MulAction (FinPerm A) E.Q] V i o q,
      Start E D V i p.1 o q → Fits T.sem (Cfg.one V i (u.den γ x) p.1 o) (E.part q) →
      ∀ (a : Acc (Sys.MarkRank.Next (Pool.sys I.Mt T.sem E)) (D, Cfg.one V i (u.den γ x) p.1 o, q))
        (b : Acc (Sys.MarkRank.Next (Pool.sys I.Mt T.sem E)) (D, Cfg.one V i (v.den γ x) p.1 o, q)),
        Ordinal.omega0 ≤ b.rank → a.rank ≤ b.rank

end SSA.Designated.Ref.UniformSwap
