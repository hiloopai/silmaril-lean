module

public import Silmaril.Proofs.SSA.Refinement.ClosedOver.Cut

public section

namespace SSA.Refinement.ClosedOver.Proofs

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem W Fml X : Type}
  [NomSepAlg 𝔸 Mem] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {t₀ : 𝔸} {g : Part 𝔸 W Fml} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

variable {y : St 𝔸 S X} {v : Views 𝔸} {m : Mem} {a : 𝔸}

-- A ready child might still be live on the annotated side. Its
-- retirement is an SC step with no RA step and no new names.
-- Adapted from Neel Krishnaswami, RA/Forward.lean, RInv.leave.
theorem retire (inv : Linked R sem Post t₀ g D (y, v) m σ) (ready : y.JoinReady a) :
    ∃ D' σ', RunG M sem g D σ ∅ D' σ' ∧ Linked R sem Post t₀ g D' (y, v) m σ' ∧
      a ∉ σ'.pool.dom := by
  by_cases live : a ∈ σ.pool.dom
  swap
  · exact ⟨D, σ, .refl .., inv, live⟩
  obtain ⟨hr, cur, main⟩ := inv
  obtain ⟨mode, tr, ht, ended⟩ := St.joinReady_iff.mp ready
  have hi := St.mem_threads.mpr ⟨_, ht⟩
  have ne : a ≠ t₀ := fun eq => hr.corr.fresh (eq ▸ St.inl_mem_threads.mp hi)
  obtain ⟨⟨tc, p⟩, hp⟩ := FMap.mem_dom_iff.mp live
  obtain ⟨i, hthread, id, tree⟩ := hr.corr.of_pool hp
  obtain rfl : i = Sum.inl a := hr.corr.tid_inj hthread hi id
  rw [ht] at tree
  obtain rfl := Option.some.inj tree
  rcases ended with ⟨x, ret⟩ | ⟨κ, stop⟩
  · rw [Tree.forget_eq_ret ret] at hp
    exact (ne (hr.ret_only hp)).elim
  obtain ⟨_, f, rfl, _, _⟩ := Tree.forget_eq_node stop
  obtain ⟨Q, token, post⟩ := not_thrFault_stop (local_ok hr hp)
  obtain ⟨τ, fit⟩ := hr.whole
  obtain ⟨⟨Q', state⟩, entry⟩ := FMap.mem_dom_iff.mp ((hr.corr.th a).1 mode)
  obtain rfl : state = .running := (hr.corr.run a _ _ entry).2 live
  have right := fit.agree.runs _ _ entry
  rw [Cfg.tok_whole fit.prod token] at right
  obtain rfl : Q' = Q := (congrArg Excl.val (Option.some.inj right)).symm
  have st := can_stop (M := M) (g := g) hp token entry post
  have aside := Finset.disjoint_left.mp fit.out live
  have hd := Finset.disjoint_empty_left (D ∪ supp (R.erase m))
  refine ⟨_, _, RunG.single (.mk fit st hd), ⟨hr.of_step st hd (st.whole fit (not_base_node hp))
    (((hr.corr.mono3 _ _).stop hp aside entry p).of_eq rfl rfl rfl), ?_, ?_⟩, ?_⟩
  · refine cur.leave rfl rfl fun b Qb pb h => ?_
    rcases FMap.insert_cases (m := σ.th) h with ⟨rfl, e⟩ | ⟨_, h'⟩
    · obtain rfl : pb = p := ThrE.stopped.inj (Prod.mk.inj e).2
      exact Or.inr ⟨_, hp⟩
    · exact Or.inl h'
  · exact Finset.mem_erase.mpr ⟨ne.symm, main⟩
  · exact Finset.notMem_erase _ _

end SSA.Refinement.ClosedOver.Proofs
