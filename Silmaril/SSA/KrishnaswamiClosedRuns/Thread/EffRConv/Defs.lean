module

public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffR.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Thread/EffRConv.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9.
   See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-det-conv.md. -/

@[expose] public section

universe u

namespace SSA.V4b3f8f5b.SC.Pool

open Nom SepAlg
open _root_.SSA.Pool hiding DetR
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

/-- Krishnaswami's (C) in §7.13. A refinement of a deterministic upper thread
reverses if its initial pool cannot diverge beside any environment. -/
def DetConv (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) : Prop :=
  ∀ {X : Type u} [Nominal 𝔸 X] {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml}, supp p ⊆ D → LeRet M sem D c c' p → DetR M sem D c' p →
    (∀ (E : SSA.Pool.Env 𝔸 W Fml X) (D₁ : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (o : Option Fml) (q : E.Q),
      D ⊆ D₁ → ¬ (sys M sem E).Div (D₁, Cfg.one T t c' p o, q)) →
    LeRet M sem D c' c p

end SSA.V4b3f8f5b.SC.Pool
