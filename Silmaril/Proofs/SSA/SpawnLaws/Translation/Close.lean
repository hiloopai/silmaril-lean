module

public import Silmaril.SSA.SpawnLaws.Thms

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

universe u

open _root_.SSA Nom Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' Y Y' : Type u}

attribute [local instance] Machine.instNominalPUnit

variable (s : M.Sched)

-- A bind on the main thread first runs up to its return, then interleaves
-- the remaining child and the continuation. No termination premise is used.
theorem inter_bind_right [Nominal 𝔸 X] (t : Tree S.R X) (d : Tree S.R Y)
    (k : Y → Tree S.R Y') (ht : Tree.FinSupp 𝔸 t) :
    s.inter t (d.bind k) = (s.race t d).bind (fun p => s.inter p.2.1 (k p.1)) := by
  rw [← finish_race s t _ ht, s.race_bind ht, Tree.bind_assoc]
  congr 1
  funext p
  exact finish_race s _ _ p.2.2

private theorem resume (t : Th 𝔸 S) (d : Tree S.R (Y × Th 𝔸 S)) :
    Sched.close ((s.race t.1 d).bind s.after) =
      (s.inter t.1 (Sched.close d)).bind (fun p => Tree.ret p.2) := by
  unfold Sched.close
  rw [inter_bind_right s _ _ _ t.2, Tree.bind_assoc, Tree.bind_assoc]
  congr 1
  funext q
  obtain ⟨_, hs⟩ := s.finSupp_join2 q.2.2 q.1.2.2
  simp only [Sched.after, Tree.ret_bind, Tree.fs_val hs]
  simp only [Sched.join2, Tree.bind_assoc, Tree.ret_bind]
  rw [inter_bind_right s _ _ _ q.2.2, ← finish_race s _ _ q.2.2]
  simp only [Tree.bind_assoc, finish, s.inter_ret_right, Tree.ret_bind]

theorem close_seq (c : Tree S.R (X × Th 𝔸 S)) (k : X → Tree S.R (Y × Th 𝔸 S)) :
    Sched.close (s.seqS c k) = c.bind (fun p =>
      (s.inter p.2.1 (Sched.close (k p.1))).bind fun r => Tree.ret r.2) := by
  unfold Sched.close Sched.seqS
  rw [Tree.bind_assoc]
  congr 1
  funext p
  exact resume s p.2 (k p.1)

theorem close_spawn (t : Tree S.R PUnit.{u+1}) (d : Tree S.R (Y × Th 𝔸 S))
    (ht : Tree.FinSupp 𝔸 t) :
    Sched.close (s.seqS (Sched.spawnR 𝔸 t) fun _ => d) =
      (s.inter t (Sched.close d)).bind (fun p => Tree.ret p.2) := by
  obtain ⟨_, hs⟩ := ht
  rw [close_seq, Sched.spawnR, Tree.ret_bind, Tree.fs_val hs]

end Silmaril.SSA.SpawnLaws.Proofs
