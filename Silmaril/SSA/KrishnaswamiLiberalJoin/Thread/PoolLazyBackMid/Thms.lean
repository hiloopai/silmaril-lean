module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackCase.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackShared.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackMid

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackMid.lean
   Revision 6807f84994b3fcea242231f64cc8f6ebc6d1246e. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V6807f849.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

/-- **At a state of the rest layer the part shown has `HeapOk`.** -/
theorem heapOk_inl (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (hI : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env) (E.part x.env.env))
    (hpr : PrAt bs x) : HeapOk bs x.shown x :=
  proof_heapOk_inl H hI hpr

/-- **At the middle state of a binding the part shown has `HeapOk`**, at the state after the move. -/
theorem heapOk_mid (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {z g' : Part 𝔸 W Fml} {x y₀ x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {acc : Bool}
    (hI : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env) (E.part x.env.env))
    (hDσ : Supports (↑D : Set 𝔸) σ) (hDx : Supports (↑D : Set 𝔸) x)
    (hfit : FitsAt sem σ x.shown z) (hbd : LzBd x l y₀)
    (hmv : (Env.rest M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False) G (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs fun _ => False).move y₀ B N l acc x₁)
    (hok : MvOk sem x.shown l g') (hmove : Move sem σ x.shown l σ₁ g') (hfit₁ : Fits sem σ₁ g')
    (hd : Disjoint B (D ∪ supp z.1)) (hout : σ.out = FMap.empty) (hout₁ : σ₁.out = FMap.empty)
    (hpr : PrAt bs x₁)
    (hI₁ : BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ x₁ ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)
      (E.part x₁.env.env))
    (hsh : g'.2 = x₁.shown.2) :
    HeapOk bs g' x₁ :=
  proof_heapOk_mid H hI hDσ hDx hfit hbd hmv hok hmove hfit₁ hd hout hout₁ hpr hI₁ hsh

end

end SSA.V6807f849.SC.Pool
