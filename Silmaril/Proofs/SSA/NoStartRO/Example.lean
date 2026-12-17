module

public import Silmaril.Proofs.SSA.NoStartRO.Locks
public import Silmaril.SSA.NoStartRO.Exit.Thms
public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelowRo.Thms

/-! Rule out *all* hereditary witnesses while the partial judgement
and the unit effect continue to hold. -/

public section

namespace SSA.NoStartRO.Example.Proofs

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom Pool SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

theorem effect : V4b3f8f5b.SC.CEffRegR (out (A := A)) program pre Fx.one := by
  intro π hp γ q mem D env known
  have ret : V4b3f8f5b.SC.EffAtR π out D (Tree.ret ()) q :=
    V4b3f8f5b.SC.EffAtR.ret (supports_iff_supp.mp (fun _ _ => rfl)) hp
  rcases γ with ⟨⟨⟨⟩, a⟩, ⟨⟩ | ⟨⟩⟩
  · obtain rfl := (mem_left a).mp mem
    have h := thread_total (left a) (before a) mem D env known 0 ∅ (.inl rfl)
    exact ret.of_le Heap.w1 (LeR.of_not_hasStart (no_start a D) h.unfold.sup
      (by intro σ _; rw [Tree.smul_ret]))
  · change V4b3f8f5b.SC.EffAtR π out D (program.den (right a)) q
    rw [den_right]
    exact ret

theorem partial_valid : (scRuns (thr A)).ValidReg strengthened program inputs := by
  have runs : (scRuns (thr A)).ValidReg out program pre :=
    fun γ => SSA.Ref.scTotBelow_validAt_runs (SSA.Ref.scTot_validAt_below (thread_total γ))
  exact scRuns_roInv_leRet Heap.w1 (.inl (CAssn.LocksetFree.assn entry)) runs
    (fun γ q h D env known => (effect .ro trivial γ q h D env known).2) Fx.one

theorem no_tree (a : A) (D : Finset A) (O : Finset ℕ) (c : (thr A).Tr ((model A).lab K)) :
    ¬ SSA.SC.Pool.TotCl (model A).Mt (thr A).sem (thr A).lvl
      (fun O' _ => postPT (strengthened.at (left a)) Obs.none O O') (fun _ _ => ∅)
      D c (before a).1 0 O := by
  intro h
  have backed : Reserved (thr A).sem (before a).1 :=
    reserved_cell (.inr ⟨⟨.emp, 0⟩, rfl, rfl⟩)
  have low : ∀ B, ¬ Below ((thr A).lvl B) 0 O := fun _ lt => not_lt_of_ge zero_le lt.1
  obtain ⟨_, _, ⟨⟨x, _⟩, mem, _⟩ | stop⟩ := hereditary_exit low backed h
  · rw [post_empty a x] at mem
    exact mem
  · exact Set.not_nonempty_empty stop

theorem invalid {ξ : Comp Γ} (r : CTm (thr A) Γ ξ K .reg) :
    ¬ (SSA.Ref.scTotCl (thr A)).ValidReg strengthened r inputs := by
  intro h
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  have mem := (mem_left a).mpr rfl
  have start : before a ∈ inputs.sat (left a) := ⟨before a, emp, ⟨mem, mem⟩, rfl, join_emp _⟩
  exact no_tree a _ ∅ _ (h (left a) (before a) start (supp (left a) ∪ supp (before a).1)
    Finset.subset_union_left Finset.subset_union_right 0 ∅ (.inl rfl))

theorem right_total (a : A) :
    (scTot (thr A)).ValidAt (strengthened.at (right a)) (supp (right a))
      (program.den (right a)) (inputs.sat (right a)) := by
  rw [den_right]
  rintro q ⟨p, f, ⟨mem, _⟩, frame, j⟩ D _ known
  refine scTot_ret (supports_iff_supp.mp (fun _ _ => rfl)) known ?_
  rw [strengthened, LTyR.at_seq, LTyR.at_star, LTyR.at_and]
  exact ⟨p, f, ⟨(mem_out _ _).mpr ((mem_right a).mp mem), mem⟩, frame, j⟩

end SSA.NoStartRO.Example.Proofs
