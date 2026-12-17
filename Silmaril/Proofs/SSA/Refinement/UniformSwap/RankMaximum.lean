module

public import Silmaril.SSA.Refinement.UniformSwap.RankOrdinal.Thms
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankProjection
public import Silmaril.SSA.KrishnaswamiRevised.Compatibility.Safety.Thms

/-!
# A maximal local successor modulo fresh renaming

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Sys.MarkRank Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {sd : Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

namespace Proofs

open Sys.MarkRank.Proofs

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {p g : Part 𝔸 W Fml}
  {a b : Tree (thrSigF 𝔸 Fml S).R Z} {d e : Z → Tree (thrSigF 𝔸 Fml S).R Y}

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
  (hE : M.Equivariant) (hI : M.NoInvent) (hsem : ∀ (π : FinPerm 𝔸) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))

theorem demand_total {V : Type u} (U : Sys V) (s t : V) :
    Sys.MarkRank.Below U s U t ∨ Sys.MarkRank.Below U t U s := by
  by_cases a : U.Inf s
  · exact .inr fun k _ => Sys.MarkRank.inf_iff.mp a k
  by_cases b : U.Inf t
  · exact .inl fun k _ => Sys.MarkRank.inf_iff.mp b k
  have hs := acc_iff.mpr a
  have ht := acc_iff.mpr b
  exact (le_total hs.rank ht.rank).imp (below_iff_rank hs ht).mpr (below_iff_rank ht hs).mpr

theorem demand_max {V : Type u} (U : Sys V) (s : Finset V) (hn : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, Sys.MarkRank.Below U y U x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hn
  | insert a s ha ih =>
    by_cases e : s.Nonempty
    · obtain ⟨x, hx, best⟩ := ih e
      rcases demand_total U a x with cmp | cmp
      · refine ⟨x, Finset.mem_insert_of_mem hx, ?_⟩
        simp only [Finset.mem_insert]
        rintro y (rfl | h)
        · exact cmp
        · exact best y h
      · refine ⟨a, Finset.mem_insert_self .., ?_⟩
        simp only [Finset.mem_insert]
        rintro y (rfl | h)
        · exact fun _ ok => ok
        · exact fun k ok => cmp k (best y h k ok)
    · rw [Finset.not_nonempty_iff_eq_empty.mp e]
      exact ⟨a, by simp, by simpa using (show Sys.MarkRank.Below U a U a from fun _ ok => ok)⟩

include hW hE hsem in
theorem known_below (kn : Known E D σ q) (U : Finset 𝔸) :
    Sys.MarkRank.Below (sys M sem E) (D, σ, q) (sys M sem E) (U, σ, q) := by
  intro k yes
  have more := of_sim (more_sim hW hE hsem kn.env (D ∪ U))
    (moreRel_one kn Finset.subset_union_left) k yes
  exact of_sim (fewer_sim (M := M) (sem := sem) (E := E))
    (x := (D ∪ U, σ, q)) (y := (U, σ, q)) ⟨Finset.subset_union_right, rfl⟩ k more

include hE hsem in
theorem pass_rename {π : FinPerm 𝔸} (named : E.Named D) (fix : ∀ a ∈ D, π a = a)
    (x : LiveState S E) (k : Test.{u}) :
    Pass (sys M sem E) k x ↔ Pass (sys M sem E) k (stSmul π x) := by
  refine ⟨of_sim (sys_smul hE hsem named fix) rfl k, fun yes => ?_⟩
  have h := of_sim (sys_smul hE hsem named (π := π⁻¹) (fun a ha => FinPerm.inv_apply_of_fixes (fix a ha)))
    rfl k yes
  have eq : π.toEmbedding.trans π⁻¹.toEmbedding = Function.Embedding.refl 𝔸 := by
    ext a
    exact π.toPerm.symm_apply_apply a
  simpa [stSmul, Finset.map_map, eq] using h

include hE hsem in
/-- Among the possible steps of a fixed actor, a single one preserves
every test attainable after any of them. Only the actor's branching
up to permutations matters, never the observer's branching. -/
theorem step_max (branch : LocalDivergence.FiniteBranching M sem Y) (kn : Known E D σ q)
    (good : GoodRev M sem D σ (E.part q)) (non : ∃ w, SStep M sem E t (D, σ, q) w) :
    ∃ w, SStep M sem E t (D, σ, q) w ∧ ∀ y, SStep M sem E t (D, σ, q) y →
      Sys.MarkRank.Below (sys M sem E) y (sys M sem E) w := by
  classical
  let U := sys M sem E
  have old : Good M sem D σ (E.part q) := ⟨good.fits, fun i c p h => (good.safe i c p h).toPinned⟩
  obtain ⟨s, rep⟩ := branch D σ (E.part q) old kn.pool (kn.env.supp_part subset_rfl kn.state)
  let reps := (s.image fun v => (v.1, v.2, q)).filter fun z =>
    ∃ w, SStep M sem E t (D, σ, q) w ∧ ∀ k, Pass U k w ↔ Pass U k z
  have cover {w} (h : SStep M sem E t (D, σ, q) w) :
      ∃ z ∈ reps, ∀ k, Pass U k w ↔ Pass U k z := by
    cases edge : h.step with
    | @mk _ _ ρ _ i B N z wf st dis =>
      obtain ⟨π, fixed, mem⟩ := rep i B N ρ st (dis.mono_right Finset.subset_union_left)
      have eq : D ∪ N ∪ supp z.1 = D ∪ N :=
        Finset.union_eq_left.mpr ((kn.whole_sub hsem wf).trans Finset.subset_union_left)
      let v := (D ∪ N ∪ supp z.1, ρ, q)
      have cmp := pass_rename hE hsem kn.env fixed v
      refine ⟨_, Finset.mem_filter.mpr ⟨?_, v, h, cmp⟩, cmp⟩
      exact Finset.mem_image.mpr ⟨_, mem, by simp [stSmul, v, eq, kn.state π fixed]⟩
  obtain ⟨_, hit⟩ := non
  obtain ⟨z, hz, _⟩ := cover hit
  obtain ⟨x, hx, max⟩ := demand_max U reps ⟨z, hz⟩
  obtain ⟨w, hw, cmp⟩ := (Finset.mem_filter.mp hx).2
  refine ⟨w, hw, fun y hy k ok => ?_⟩
  obtain ⟨v, hv, same⟩ := cover hy
  exact (cmp k).mpr (max v hv k ((same k).mp ok))

end Proofs

end SSA.Pool.UniformSwap
