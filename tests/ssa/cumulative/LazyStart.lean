module

import Silmaril.SSA.KrishnaswamiCurrent.Thms

/-!
A Silmaril client of Neel Krishnaswami's backward simulation. Use the
guarded observer on the source side and the earlier relation on the target
side. The same list works for all related targets and admits a known one.
-/

universe u

namespace SSA.V2e3b0cdc.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V292a0645.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

example (H : BackHyp M sem E fz own G) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (entry : BackStart M sem E own G Rs D σ x)
    (run : (sys M sem (Env.lazyOf M sem E G Rs)).Inf (D, σ, Sum.inl x))
    (out : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs)).Reach (D, σ, Sum.inl x) v →
      v.2.1.out = FMap.empty)
    (safe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs)).Reach (D, σ, Sum.inl x) v →
      SafeActs M v.2.1) :
    let E' := SSA.SC.Pool.Env.liberal M sem E fun _ => False
    ∃ bs : List (𝔸 × 𝔸),
      let rel := SSA.V4648594c.SC.Pool.LzBackT M sem E fz bs ⟨∅⟩ D σ x.shown x
      let D' := D ∪ (bs.map Prod.snd).toFinset
      PrAt bs x ∧
        (∃ σ' x', rel D' σ' x' ∧ Known E' D' σ' x' ∧ (sys M sem E').Inf (D', σ', x')) ∧
        (∀ d p q, rel d p q → (sys M sem E').Inf (d, p, q)) := by
  obtain ⟨bs, prediction, follow⟩ := back_inf H run out safe entry.known (entry.inv H)
  obtain ⟨p, q, related, known, _⟩ := entry.target H (out _ (Sys.Reach.refl _)) prediction
  exact ⟨bs, prediction, ⟨p, q, related, known, follow _ p q related⟩, follow⟩

end SSA.V2e3b0cdc.SC.Pool
