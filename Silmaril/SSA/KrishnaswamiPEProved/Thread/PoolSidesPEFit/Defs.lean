module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEFit.lean
   Revision 2d0080c609ab86c94ceec0991a2a93b69b488fdf. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V2d0080c6.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.Veacde6ef.SC.Pool
open scoped Pointwise ProdAlg

namespace PEFit

@[simp] theorem mixCfg_pool
    {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {π : FinPerm 𝔸} {PL : Finset 𝔸} {PT : Finset 𝔸}
    (σ : Cfg 𝔸 S W Fml X) : (mixCfg π PL PT σ).pool = σ.pool := rfl

@[simp] theorem mixCfg_tok
    {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {π : FinPerm 𝔸} {PL : Finset 𝔸} {PT : Finset 𝔸}
    (σ : Cfg 𝔸 S W Fml X) : (mixCfg π PL PT σ).tok = σ.tok := rfl

@[simp] theorem mixCfg_out
    {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {π : FinPerm 𝔸} {PL : Finset 𝔸} {PT : Finset 𝔸}
    (σ : Cfg 𝔸 S W Fml X) : (mixCfg π PL PT σ).out = σ.out := rfl

@[simp] theorem mixCfg_lk
    {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {π : FinPerm 𝔸} {PL : Finset 𝔸} {PT : Finset 𝔸}
    (σ : Cfg 𝔸 S W Fml X) :
    (mixCfg π PL PT σ).lk = mixMap PL π σ.lk := rfl

@[simp] theorem mixCfg_th
    {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {π : FinPerm 𝔸} {PL : Finset 𝔸} {PT : Finset 𝔸}
    (σ : Cfg 𝔸 S W Fml X) :
    (mixCfg π PL PT σ).th = mixMap PT π σ.th := rfl

end PEFit

end SSA.V2d0080c6.SC.Pool
