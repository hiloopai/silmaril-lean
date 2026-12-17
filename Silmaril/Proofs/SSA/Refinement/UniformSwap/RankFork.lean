module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankLaws

/-!
# Fork–join expansion at every mark rank

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
Adapts his construction of `LeS.join_fork` in `Thread/PoolLawForkJoin.lean`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Sys.MarkRank Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

namespace Proofs

variable {P Q : Fml} {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
  {w : Tree (thrSigF 𝔸 Fml S).R Z} {r : Tree (thrSigF 𝔸 Fml S).R Y} {D : Finset 𝔸} {p : Part 𝔸 W Fml}

omit [Nominal 𝔸 Z] in
/-- The expansion direction of fork–join uses a fresh child ID and
may rename future allocations. Neither side has to terminate. -/
theorem rank_join_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))
    (k : Test.{u}) (hc : Tree.ChildStops w)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs w r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind w fun _ => r) p) :
    RankAt M sem k D (Tree.bind w fun _ => r) (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs w r)) p := by
  intro E act T t o q st fit ok
  let b : Tree (thrSigF 𝔸 Fml S).R Y := Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs w r)
  let σ := Cfg.one T t b p o
  obtain ⟨z, hz⟩ := (fits_one_iff (c' := b)).mp fit
  obtain ⟨prec, pc, pp, mem, split, child⟩ := hs.unfold.fork P Q _ rfl
  obtain ⟨a, avoid⟩ := Infinite.exists_notMem_finset
    (D ∪ supp z.1 ∪ T.th.dom ∪ pp.2.1.dom ∪ z.2.2.2.dom ∪ {t})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at avoid
  obtain ⟨⟨⟨⟨⟨fresh, apart⟩, free⟩, handle⟩, token⟩, ne⟩ := avoid
  have ht : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs w r), p) := FMap.val_single_self _ _
  have absent := FMap.not_mem_dom_iff.mp free
  have hp := join_hdl_of_not_mem Q handle
  have step := Step.fork (M := M) (sem := sem) (g := E.part q) ht prec mem split
    (show a ∉ (FMap.single t _).dom from FMap.not_mem_dom_iff.mpr (by simp [ne]))
    (show a ∉ (FMap.empty : FMap 𝔸 (Y × Part 𝔸 W Fml)).dom by simp)
    (TAct.fork a Q absent hp) hz.prod token
  have edge := EStep.mk (D := D) hz step
    (Finset.disjoint_singleton_left.mpr fun h => (Finset.mem_union.mp h).elim fresh apart)
  let U := D ∪ {a} ∪ supp z.1
  have sub : D ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  have id : a ∈ U := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self a))
  have known := st.known hs'.supports
  have renamed := Sys.MarkRank.Proofs.of_sim (more_sim hW hE hsem st.env U) (moreRel_one known sub) k ok
  apply pass_of_reach k (Sys.Reach.step edge)
  refine Sys.MarkRank.Proofs.of_isim (R := JFRel M sem E t Q κs Z r) (n := 0) (jf_isim hW) ?_ k renamed
  exact JFRel.mid (Finset.Subset.refl U) id
    (FJMid.start ne absent (tokOne_val_of_ne ne o) rfl split hp) hc
    (hs'.weaken sub (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
    ((child a fresh).1.weaken (Finset.insert_subset id sub) (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
    (known.mono sub) (step.fits ⟨z, hz⟩)

end Proofs

end SSA.Pool.UniformSwap
