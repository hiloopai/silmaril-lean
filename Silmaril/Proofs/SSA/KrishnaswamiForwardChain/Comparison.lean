module

public import Silmaril.SSA.KrishnaswamiForwardChain.Phase.PoolLazyFwd.Defs
public import Silmaril.SSA.KrishnaswamiForwardChain.Support.PoolLazyFwd.Defs

/-! Independent comparisons of Neel Krishnaswami’s SC forward relations.
See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-forward-chain.md. -/

public section

namespace SSA.Vc44d1a9d.SC.Pool.Comparison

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

/-- Forget the real phase test and specialize the heap comparison to all slots. -/
theorem proof_supportedState (h : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    SSA.Ve0e5f17e.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x r l := by
  refine { h with heap := ?_, phase := ?_ }
  · simpa only [Finset.sdiff_empty] using h.heap ∅ (fun _ hi => (Finset.notMem_empty _ hi).elim)
  · rcases h.phase with ⟨_, g, sn, start, _, preStart⟩ | ⟨_, _, inv⟩
    · exact Or.inl ⟨g, sn, start, preStart⟩
    · exact Or.inr inv

/-- Extra real known names require no change on the lazy side. The
original finite support still witnesses the name clause. -/
theorem proof_widenKnown (h : FwdAt M sem E own G Rs F τz d θ pre gh x r l)
    {D : Finset 𝔸} (sub : r.1 ⊆ D) :
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, r.2) l := by
  obtain ⟨s, hs, pool, obs, images⟩ := h.names
  exact { h with names := ⟨s, hs.trans sub, pool, obs, images⟩
                 gKnown := h.gKnown.trans sub
                 knownR := h.knownR.mono sub }

/-- At a phase-related pair, the only further requirement of the
79f482db state relation is the image test on *all* real known names. -/
theorem proof_allNames_iff (h : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    SSA.V79f482db.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x r l ↔
      ∀ a ∈ r.1, θ a ∈ l.1 := by
  constructor
  · exact fun old => old.names
  · intro all
    exact { proof_supportedState h with names := all }

end SSA.Vc44d1a9d.SC.Pool.Comparison
