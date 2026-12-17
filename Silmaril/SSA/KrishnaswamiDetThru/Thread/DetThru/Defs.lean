module

public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolShows.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.EffRConv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThru.lean
   Revision 54a6cc9d1e617a33fcd017ce324b6fc3eac4483d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V54a6cc9d

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Pool

open _root_.SSA.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- Record the returned value and part under the original thread name, with no live thread. -/
def Cfg.done (T : Tbl 𝔸 W Fml) (t : 𝔸) (z : X) (r : Part 𝔸 W Fml) (o : Option Fml) :
    Cfg 𝔸 S W Fml X :=
  ((Cfg.one T t (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R X) r o).dropThr t).putOut t z r

/-- Krishnaswami’s two replay requirements at every fitting named start. A contextual end
implies some step-only completion. Every such completion bounds the initial state
in the finite and infinite observation order at the initial names. -/
def DetThru (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  ∀ (E : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
    (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ → Start E D₁ T t p o q →
    Fits sem (Cfg.one T t c p o) (E.part q) →
    ((∃ σ' q', Ends M sem E D₁ (Cfg.one T t c p o) q σ' q') → ∃ (D₂ : Finset 𝔸) (z : X)
      (r : Part 𝔸 W Fml),
      (sys M sem E).SReach (D₁, Cfg.one T t c p o, q) (D₂, Cfg.done T t z r o, q)) ∧
    ∀ (D₂ : Finset 𝔸) (z : X) (r : Part 𝔸 W Fml),
      (sys M sem E).SReach (D₁, Cfg.one T t c p o, q) (D₂, Cfg.done T t z r o, q) →
      ShLeB387 M sem E D₁ (D₁, Cfg.one T t c p o, q) (D₂, Cfg.done T t z r o, q)

end SC.Pool

end SSA.V54a6cc9d
