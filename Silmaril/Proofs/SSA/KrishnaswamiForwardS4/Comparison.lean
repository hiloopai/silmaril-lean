module

public import Silmaril.SSA.KrishnaswamiForwardS4.Thread.PoolLazyFwd.Shared.Defs

/-! Independent comparisons of Neel Krishnaswami’s SC forward relations.
See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-forward-s4.md. -/

public section

namespace SSA.V79f482db.SC.Pool.Comparison

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V710257e1.SC.Pool
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open scoped Pointwise ProdAlg

universe u

variable {𝔸 W Fml Y Z Zr : Type u} {S : ActSig.{u}} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸} {F : E.Q → Prop}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
  {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

/-- Forget the inclusion of known names. A free private lock
with a cell in the part witnesses the older overlap clause. -/
theorem proof_earlierState (h : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    SSA.Ve4af7af9.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x r l := by
  refine { h with dirty := ?_ }
  intro a φ p entry outside
  rcases h.dirty a φ p entry outside with names | ⟨b, _, _, cell, off, free⟩ | parked
  · exact Or.inl names
  · exact Or.inr (Or.inl fun dis => Finset.disjoint_left.mp dis cell
      (Finset.mem_sdiff.mpr ⟨FMap.mem_dom_iff.mpr ⟨_, free⟩, off⟩))
  · exact Or.inr (Or.inr parked)

end SSA.V79f482db.SC.Pool.Comparison
