module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong3.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong2.Thms
public import Silmaril.SSA.Krishnaswami.Tree.DaggerLaws.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolSeq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLoopCong3.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A X Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

/-! ## The two readings, for another first pool -/

section Readings

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
/-- The reading of a pool that goes on, for another first pool that goes on to the same pool. -/
theorem FRelOf.setPool {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D₁ : Finset 𝔸}
    {σ₁ σ₁' : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (h : FRelOf sem E I d u (D₁, σ₁, x))
    (hP : ∀ ρ, PRel (Cont d) NoRes σ₁ ρ → PRel (Cont d) NoRes σ₁' ρ)
    (hids : σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ D₁) : FRelOf sem E I d u (D₁, σ₁', x) := by
  obtain ⟨ρ₁, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨ρ₁, hP ρ₁ h1, h2, h3, h4, h5, hids⟩

omit [Nominal 𝔸 Z] in
/-- The same, for a pool that is good. -/
theorem FRelRev.setPool_via_sound {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D₁ : Finset 𝔸}
    {σ₁ σ₁' : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (h : FRelGood M sem E d u (D₁, σ₁, x))
    (hP : ∀ ρ, PRel (Cont d) NoRes σ₁ ρ → PRel (Cont d) NoRes σ₁' ρ)
    (hids : σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ D₁) : FRelGood M sem E d u (D₁, σ₁', x) :=
  FRelOf.setPool h hP hids

end Readings

end Pool

end SSA
