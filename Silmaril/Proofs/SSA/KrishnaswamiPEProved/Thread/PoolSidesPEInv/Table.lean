module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEInv.lean
   Revision 2d0080c609ab86c94ceec0991a2a93b69b488fdf. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2d0080c6.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.Veacde6ef.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem proof_sdMix_mixCfg
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    (π : FinPerm 𝔸) (PL PT : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) :
    SdMix π PL PT σ (mixCfg π PL PT σ) :=
  ⟨rfl, rfl, rfl, rfl, mixTbl_lk π PL PT σ.toTbl, mixTbl_th π PL PT σ.toTbl⟩

theorem proof_mixTbl_empty
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml]
    (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) : mixTbl π ∅ ∅ T = π • T := by
  have h1 : mixMap ∅ π T.lk = π • T.lk :=
    FMap.ext_val (funext fun a => by simp [mixMap_val])
  have h2 : mixMap ∅ π T.th = π • T.th :=
    FMap.ext_val (funext fun a => by simp [mixMap_val])
  show (⟨mixMap ∅ π T.lk, mixMap ∅ π T.th⟩ : Tbl 𝔸 W Fml) = ⟨π • T.lk, π • T.th⟩
  rw [h1, h2]

theorem proof_mixCfg_one
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (o : Option Fml) :
    mixCfg π ∅ ∅ (Cfg.one T t c p o) = Cfg.one (π • T) t c p o := by
  show (Cfg.one T t c p o).withTbl (mixTbl π ∅ ∅ T) = _
  rw [proof_mixTbl_empty]
  rfl

end SSA.V2d0080c6.SC.Pool
