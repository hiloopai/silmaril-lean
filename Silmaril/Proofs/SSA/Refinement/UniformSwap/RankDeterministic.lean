module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankProjection
public import Silmaril.SSA.Refinement.DeterministicPools.Replay.Thms
public import Silmaril.SSA.Refinement.TypedEndpoints.Thms

/-!
# The deterministic upper tree preserves all tests in reverse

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

open SSA.Refinement

variable (h0 : ∀ a w, M.step a w ≠ some ∅)

include hW hM hE hI hsem h0 in
/-- Use the typed cut bridge only to obtain a common autonomous
completion. Replay every demand from that one completed state. -/
theorem reverse_demands (hp : supp p.1 ⊆ D)
    (s : M.SafeDRev sem (fun _ => Set.univ) Sp D a p)
    (det : M.psiDet (Tree.End 𝔸 Fml S Z) D (Tree.cut a) p.1)
    (ex : M.EndsIn (fun _ => Set.univ) D a p.1) (nd : ¬ M.Diverges (Tree.cut a) p.1)
    (le : NoFault.LeS M sem Sp D b a p) :
    Demands M sem Sp D a b p := by
  obtain ⟨single, agree⟩ := Outer.cut_representation hW hE hI hM hp s det ex
  have hb := Pool.safeD_thrF_exits s ex
  have forward := NoFault.of_observations
    (TypedEndpoints.order_of_cut hW hE hI hsem h0 s hb (Machine.agreeNom_iff.mp agree).1)
  have acts : Machine.Acts M.PersAct (Tree.exits a) :=
    (Machine.acts_true _).mono (fun z _ => hM z)
  have total := DeterministicPools.total_of_progress (sem := sem) (Sp := Sp) hW acts h0
    (Tree.supports_exits s.supports) (Machine.psiDet_safe single)
    (Outer.exits_terminates hW hE hM s.supports ex (Machine.psiDet_safe det) nd)
  intro U sub k E act T t o q st ok fit yes
  have lifted := ExitRel.below (ExitRel.live sub ex) k yes
  obtain ⟨v, path, _, R, pair, step, move⟩ := DeterministicPools.completion_replay hW acts hE hI hsem
    (Tree.supports_exits s.supports) (Machine.psiDet_iff.mp single _ _ (join_emp p.1)) total
    (le.trans forward) sub st ok (fits_one_iff.mp fit)
  apply pre k path.reach
  refine of_paths ?_ ?_ pair k lifted
  · intro x y z
    apply Sys.reach_of
    rintro _ _ _ pair (edge | ⟨_, mv⟩)
    · exact ⟨_, .refl _, step _ _ _ pair edge⟩
    · obtain ⟨_, w, edge, _, tail⟩ := move _ _ _ _ pair mv
      exact ⟨w, .move edge, tail⟩
  · intro x y z pair mv
    obtain ⟨_, w, edge, flag, tail⟩ := move _ _ _ _ pair mv
    exact ⟨w, flag rfl ▸ edge, tail⟩

include hW hE hsem in
theorem choose_left (choose : M.Sched) (sup : Supports (↑D : Set 𝔸) a) :
    Demands M sem Sp D a (Tree.bind (Tree.thrF (Tree.op choose.ch)) (choose.pick a b)) p := by
  intro U sub k E act T t o q st stop fit yes
  let c := Tree.bind (Tree.thrF (Tree.op choose.ch)) (choose.pick a b)
  change Pass (sys M sem E) k (U, Cfg.one T t c p o, q)
  let σ := Cfg.one T t c p o
  have hfit : Fits sem σ (E.part q) := fits_one_iff.mp fit
  obtain ⟨z, wf⟩ := hfit
  have ht : σ.pool.val t = some (c, p) := FMap.val_single_self _ _
  obtain ⟨g, big, _⟩ := wf.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  have join := wf.thr_join ht big
  have action : M.ActStep choose.ch z.1 ∅ choose.l z.1 :=
    ⟨_, choose.step_eq _, Or.inl rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  unfold c at ht
  rw [choose.thrF_op_bind] at ht
  have one := Step.base (sem := sem) ht big join action join.1
  rw [choose.pick_l, show σ.setThr t a (p.1, p.2) = _ from Cfg.setThr_oneD16 _ _ _ _ _ _] at one
  have edge := EStep.mk (M := M) (part := E.part) (D := U) wf one (Finset.disjoint_empty_left _)
  have path : (sys M sem E).Reach _ _ := Sys.Reach.step edge
  exact pre k path (of_sim (more_sim hW hE hsem st.env _)
    (moreRel_one (st.known (sup.mono (Finset.coe_subset.mpr sub))) (reach_names path)) k yes)

end Proofs

end SSA.Pool.UniformSwap
