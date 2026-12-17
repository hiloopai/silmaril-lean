module

public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwdW.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdW.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.Ve2a996fe.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdMoveTo_of_W {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hFl : FwdFlushOk M sem E fz own G Rs F τz d Jr)
    (H : FwdHyp M sem E fz own G Rs F τz d Jr) {θ : FinPerm 𝔸} {D : Finset 𝔸} {acc : Bool}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdMoveToW M sem E own G Rs F τz d θ D acc r' l) :
    FwdMoveTo M sem E own G Rs F τz d θ D acc r' l := by
  obtain ⟨θ', pre', gh', x', s, l', hmv, hrt, hag, hat⟩ := h
  obtain ⟨x'', l'', hrt', hat'⟩ := hFl H θ' pre' gh' x' r' l' hat
  exact ⟨θ', pre', gh', x'', s, l'', hmv, hrt.trans hrt', hag, hat'⟩

end

end SSA.Vf590ad4c.SC.Pool
