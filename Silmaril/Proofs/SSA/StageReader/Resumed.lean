module

public import Silmaril.SSA.StageReader.Resumed.Defs
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms
public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSound.Thms

/-! Independent proofs for Neel Krishnaswami's loop stage. -/

public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Vc314fd3e.SC.Pool.Env (goOn)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y Z : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {own : W → Finset 𝔸}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {w w' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (goOn M sem E (fun _ => False) d).Q}
  {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

namespace Proofs

theorem Resumed.reach (h : Resumed M sem E G d w s) (back : BackHyp M sem E (id : Y → Y) own G)
    (run : (sys M sem (goOn M sem E (fun _ => False) d)).Reach w w') :
    ∃ s', (sys M sem E).Reach s s' ∧ Resumed M sem E G d w' s' := by
  obtain ⟨π, v, m, br, join⟩ := h
  rw [sys_resume] at run
  obtain ⟨v', path, br'⟩ := (resume_merge back.w1 back.pers).reach br (Sys3.reach_apart_iff.mp run)
  obtain ⟨π', s', m', ext, join'⟩ := SSA.Ve4af7af9.SC.Pool.libJoinF_reach back.w1 back.equiv
    back.noInv back.pers back.loc back.semEq back.tokNamed back.named _ join path
  exact ⟨s', ext, π', v', m', br', join'⟩

theorem Resumed.mark (h : Resumed M sem E G d w s) (back : BackHyp M sem E (id : Y → Y) own G)
    (mark : (sys M sem (goOn M sem E (fun _ => False) d)).move w true w') :
    ∃ s', (sys M sem E).move s true s' ∧ Resumed M sem E G d w' s' := by
  obtain ⟨π, v, m, br, join⟩ := h
  rw [sys_resume] at mark
  rcases mark with rest | mark
  · exact (rest.2 rfl).elim
  obtain ⟨acc, v', mv, yes, br'⟩ := (resume_merge back.w1 back.pers).move w v true w' br mark
  rw [yes rfl] at mv
  obtain ⟨π', s', m', ext, join'⟩ := SSA.Ve4af7af9.SC.Pool.libJoinF_move back.w1 back.equiv
    back.noInv back.pers back.loc back.semEq back.tokNamed back.named _ join mv
  rcases ext with old | ext
  · exact (old.1 rfl).elim
  exact ⟨s', ext, π', v', m', br', join'⟩

theorem Resumed.inf (h : Resumed M sem E G d w s) (back : BackHyp M sem E (id : Y → Y) own G)
    (run : (sys M sem (goOn M sem E (fun _ => False) d)).Inf w) : (sys M sem E).Inf s := by
  obtain ⟨π, v, m, br, join⟩ := h
  rw [sys_resume] at run
  exact SSA.Ve4af7af9.SC.Pool.libJoinF_inf back.w1 back.equiv back.noInv back.pers back.loc
    back.semEq back.tokNamed back.named join ((resume_merge back.w1 back.pers).inf br (Sys3.inf_apart_false_iff.mp run))

end Proofs
end SSA.Pool.StageReader
