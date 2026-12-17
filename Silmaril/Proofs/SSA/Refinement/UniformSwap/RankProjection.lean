module

public import Silmaril.SSA.Refinement.UniformSwap.RankRuns.Thms
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankTests
public import Silmaril.SSA.Refinement.Outer.Segment.Thms

/-!
# Matching a return-only segment to its base projection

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

abbrev LiveState (S : ActSig.{u}) (E : Env 𝔸 W Fml Y) :=
  Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q

/-- A thread whose cut can only return is paired with its base
projection. On returning, the complete pools are identical. -/
inductive ExitRel (M : Machine 𝔸 S W) (E : Env 𝔸 W Fml Y) : LiveState S E → LiveState S E → Prop
  | same (z) : ExitRel M E z z
  | live {T t c p o q D K} (names : K ⊆ D) (ret : M.EndsIn (fun _ => Set.univ) K c p.1) :
      ExitRel M E (D, Cfg.one T t c p o, q) (D, Cfg.one T t (Tree.thrF (Tree.exits c)) p o, q)

variable {v w v' : LiveState S E} {bit : Bool}

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem ExitRel.step (pair : ExitRel M E v w) (edge : (sys M sem E).step v v') :
    ∃ w', (sys M sem E).step w w' ∧ ExitRel M E v' w' := by
  cases pair with
  | same => exact ⟨_, edge, .same _⟩
  | @live T t c p o q D K names ret =>
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k | k, a⟩, f, rfl⟩
    · rw [Tree.exits_bot, Tree.thrF_bot]
      exact ⟨_, edge, .same _⟩
    · rw [Tree.exits_ret, Tree.thrF_ret]
      exact ⟨_, edge, .same _⟩
    · rw [Tree.thrF_exits_node (Fml := Fml) k a f]
      cases edge with
      | @mk _ _ _ _ i B N z fit step fresh =>
        obtain rfl : i = t := Finset.mem_singleton.mp step.mem_pool
        obtain ⟨g, z', y, u, h, big, join, act, hj, rfl, rfl⟩ :=
          step.base_inv (FMap.val_single_self ..)
        let src : Tree (thrSigF 𝔸 Fml S).R Y := .node ⟨.inl k, a⟩ f
        let dst : Tree (thrSigF 𝔸 Fml S).R Y := .node ⟨.inl k, a⟩ fun y => Tree.thrF (Tree.exits (f y))
        have rel := prel_one T i src dst p (tokOne i o) FMap.empty emp
        refine ⟨_, EStep.mk (rel.fitsAt fit)
          (Step.base (FMap.val_single_self ..) ?_ join act hj) fresh, ?_⟩
        · erw [rel.part_eq, rel.slots_eq]
          exact big
        · rw [Cfg.one_setThr', Cfg.one_setThr']
          refine .live ?_ (ret.step join.1 act (fresh.mono_right (names.trans Finset.subset_union_left)) hj)
          rw [Finset.union_assoc]
          exact (Finset.union_subset_union names (Finset.Subset.refl _)).trans Finset.subset_union_left
    · exact ret.not_thr.elim

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem ExitRel.move (pair : ExitRel M E v w) (edge : (sys M sem E).move v bit v') :
    ∃ w', (sys M sem E).move w bit w' ∧ ExitRel M E v' w' := by
  cases pair with
  | same => exact ⟨_, edge, .same _⟩
  | @live T t c p o q D K names ret =>
    cases edge with
    | @mk _ _ _ _ _ B N l z fit offer act after fresh =>
      let dst := Tree.thrF (𝔸 := 𝔸) (Fml := Fml) (Tree.exits c)
      have rel := prel_one T t c dst p (tokOne t o) FMap.empty emp
      have ns := (names.trans (Finset.subset_union_left (s₂ := N))).trans (Finset.subset_union_left (s₂ := supp z.1))
      cases act with
      | quiet eq => exact ⟨_, .mk (rel.fitsAt fit) offer (.quiet eq) (rel.fits_iff.mpr after) fresh, .live ns ret⟩
      | node h dis =>
        exact ⟨_, .mk (rel.fitsAt fit) offer (.node h dis) (fits_one_iff.mp after) fresh, .live ns ret⟩
      | cont hit _ _ => cases hit

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem ExitRel.below (pair : ExitRel M E v w) :
    Sys.MarkRank.Below (sys M sem E) v (sys M sem E) w := by
  refine of_paths ?_ (fun rel mv => rel.move mv) pair
  intro s t u
  apply Sys.reach_of
  rintro _ _ _ r (step | ⟨_, mv⟩)
  · obtain ⟨_, edge, r⟩ := r.step step
    exact ⟨_, .step edge, r⟩
  · obtain ⟨_, edge, r⟩ := r.move mv
    exact ⟨_, .move edge, r⟩

end Proofs

end SSA.Pool.UniformSwap
