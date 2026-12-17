module

public import Silmaril.SSA.RunEffects.DetLoop.Nonexit.Thms
public import Silmaril.SSA.RunEffects.DetSeq.Bind.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Thread.EffRBind.Thms

/-! Determinacy of feedback. A fresh left exit of any deterministic
round bound suffices. Otherwise every cutoff has a nonreturning bound. -/

public section

namespace SSA.RunEffects.DetLoop.Proofs

universe u
open Nom SepAlg Pool
open scoped ProdAlg Pointwise

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D sd : Finset A} {p : Part A W F} {a : X}
  {c : X → Tree (thrSigF A F S).R (Y ⊕ X)} {J : Finset A → Set (X × Part A W F)}

private theorem det_ret (y : Y) : DetR M sem D (Tree.ret y) p := by
  apply DetR.forget (s := supp y)
  refine RoR.detR (.inl ⟨y, .refl (ValidRuns.ret ?_ (fun _ _ => Set.mem_univ _))⟩)
  exact Tree.supports_ret_iff.mpr ((supp_supports y).mono (Finset.coe_subset.mpr Finset.subset_union_right))

variable (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
  (h0 : ∀ a w, M.step a w ≠ some ∅) (replay : DetSeq.Replayable M)
  (hj : ∀ K L, K ⊆ L → J K ⊆ J L) (hc : FunSupports (↑sd : Set A) c)
  (valid : ∀ K x r, sd ⊆ K → Supports (↑K : Set A) (Tree.ret x : Tree (thrSigF A F S).R X) →
    (x, r) ∈ J K → ValidRuns M sem (fun L => sumPost Set.univ (J L)) (fun _ => ∅) K (c x) r)
  (det : ∀ K x r, sd ⊆ K → Supports (↑K : Set A) (Tree.ret x : Tree (thrSigF A F S).R X) →
    (x, r) ∈ J K → DetR M sem K (c x) r)

include hw hm he hi hs h0 replay hj hc valid det in
private theorem rounds (n : ℕ) (sub : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R X))
    (hp : supp p ⊆ D) (inv : (a, p) ∈ J D) :
    DetR M sem D (Tree.rounds c n a) p := by
  induction n generalizing D a p with
  | zero => exact det_ret (Sum.inr a)
  | succ n ih =>
    have sup := funSupports_round (funSupports_rounds hc n)
    have vr := ValidRuns.rounds hw hm he hi hs hj hc valid (n + 1) sub ha inv
    refine DetSeq.bind_replayable hw hm he hi hs h0 replay (sup.mono (Finset.coe_subset.mpr sub))
      hp (valid _ _ _ sub ha inv) (det _ _ _ sub ha inv) ?_
      (vr.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))
    intro K z r sk hz hr post
    cases z with
    | inl y => exact det_ret (Sum.inl y)
    | inr x =>
      have sx := (supp_supports (Sum.inr x : Y ⊕ X)).mono (Finset.coe_subset.mpr hz)
      exact ih (sub.trans sk) (Machine.supports_ret_inr.mp (Tree.supports_ret_iff.mpr sx)) hr post

-- Tighten the run post of a base lift. The underlying segment of any
-- outbox entry would give a fresh exit from the original reservation.
include hw hm in
private theorem only_right {b : Tree S.R (Y ⊕ X)} (hb : Supports (↑D : Set A) b)
    (safe : ¬ M.Faults b p.1) (v : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D b.thrF p)
    (none : ∀ B y w, Disjoint B D → ¬ M.Exits b p.1 B (.inl y) w) :
    ValidRuns M sem (fun _ => {e | ∃ x, e.1 = .inr x}) (fun _ => ∅) D b.thrF p := by
  let Q : Finset A → Set ((Y ⊕ X) × W) := fun _ => {e | ∃ x, e.1 = .inr x}
  have ends : M.EndsIn Q D (Tree.thrF (Fml := F) b) p.1 := by
    intro K e w r
    rw [Tree.cut_thrF] at r
    obtain ⟨L, z, w', run, ret⟩ := r.of_bind
    obtain ⟨rfl, rfl, rfl⟩ := ret.of_ret
    cases z with
    | inl y =>
      obtain ⟨B, sep, ex⟩ := DetSeq.fresh_exit hw hm hb safe run
      exact (none B y _ sep ex).elim
    | inr x => exact ⟨_, rfl, x, rfl⟩
  exact (RunInvariance.validRuns_of_ends v ends (fun _ _ _ => subset_rfl)).conseq
    (fun _ _ h => h.2.1) (fun _ => subset_rfl)

include hw hm he hi hs h0 replay hj hc valid det in
theorem det_or_nonexit (sub : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R X))
    (hp : supp p ⊆ D) (inv : (a, p) ∈ J D) :
    DetR M sem D (Tree.dagger c a) p ∨ NonexitBounds M sem D (Tree.dagger c a) p := by
  by_cases done : DetR M sem D (Tree.dagger c a) p
  · exact .inl done
  right
  intro E _ K q t T o _ _ _ L σ q' path
  obtain ⟨n, τ, reach, empty⟩ := cut_reach_one (fun _ => ⊥) path
  have cut := ValidRuns.cutOff hw hm he hi hs (Post := fun _ => Set.univ)
    (fun _ _ _ => subset_rfl) hc valid n sub ha inv
  obtain ⟨s, b, hb, db, le⟩ := rounds hw hm he hi hs h0 replay hj hc valid det n sub ha hp inv
  have inc : D ⊆ D ∪ s := Finset.subset_union_left
  -- A fresh left exit would attach just a return to the selected path.
  -- The other branch of the continuation is the actual, unbounded loop.
  have none : ∀ B y w, Disjoint B (D ∪ s) → ¬ M.Exits b p.1 B (.inl y) w := by
    intro B y w sep ex
    have loop := ValidRuns.dagger hw hm he hi hs (Post := fun _ => Set.univ)
      (fun _ _ _ => subset_rfl) hc valid sub ha inv
    rw [Tree.dagger_rounds c n a] at loop done
    apply done
    exact DetR.forget (DetSeq.bind_of_fresh_exit hw hm he hi hs h0 replay hb db le
      (hc.resume.mono (Finset.coe_subset.mpr (sub.trans inc))) (hp.trans inc) ex sep
      (det_ret (D := D) y) (loop.mono inc))
  have post := only_right hw hm hb (db _ rfl _ _ (join_emp p.1)).1 le.valid' none
  let tail : Y ⊕ X → Tree (thrSigF A F S).R Y := Sum.elim Tree.ret (fun _ => ⊥)
  have supported : FunSupports (↑sd : Set A) tail :=
    funSupports_elim_ret (fun π _ _ => Tree.smul_bot π)
  have upper : ValidRuns M sem (fun _ => ∅) (fun _ => ∅) (D ∪ s) (b.thrF.bind tail) p := by
    refine ValidRuns.bind hw hm he hi hs supported (sub.trans inc) post ?_
    rintro D' z r _ _ ⟨x, rfl⟩
    exact ValidRuns.bot _ _ _ _
  have bound := LeRet.bind_left hw hm he hi hs supported (sub.trans inc) le (cut.mono inc)
    (upper.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))
  let b' : Tree S.R Y := b.bind (Sum.elim Tree.ret (fun _ => ⊥))
  have lift : b'.thrF = b.thrF.bind tail := by
    unfold b'
    rw [Tree.thrF_bind]
    congr 1
    funext z
    cases z with
    | inl y => exact Tree.thrF_ret y
    | inr _ => exact Tree.thrF_bot
  exact ⟨_, s, b', L, τ, cut.sup, reach, fun e => by rw [empty e, e], lift.symm ▸ bound, lift.symm ▸ upper⟩

include hw hm he hi hs h0 replay hj hc valid det in
theorem dagger (sub : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R X)) (inv : (a, p) ∈ J D)
    {b : Tree S.R Y} (hb : Supports (↑(D ∪ supp p) : Set A) b) (db : M.Det b {p.1})
    (release : Releases M sem (D ∪ supp p) b p) : DetR M sem D (Tree.dagger c a) p := by
  have inc : D ⊆ D ∪ supp p := Finset.subset_union_left
  rcases det_or_nonexit hw hm he hi hs h0 replay hj hc valid det (sub.trans inc)
    (ha.mono (Finset.coe_subset.mpr inc)) Finset.subset_union_right (hj _ _ inc inv) with yes | bounds
  · exact DetR.forget yes
  have loop := ValidRuns.dagger hw hm he hi hs (Post := fun _ => Set.univ)
    (fun _ _ _ => subset_rfl) hc valid sub ha inv
  have nb := NbR.dagger hw hm he hi hs hj hc valid (fun K x r sk sx i =>
    DetR.nbR hw he hs h0 (valid K x r sk sx i).sup (det K x r sk sx i)) sub ha inv
  exact ⟨supp p, b, hb, db, DetLoop.nonexit_le hw he hs bounds release (loop.mono inc)
    (DetSeq.valid_base hw hm hs hb db) (nb.mono inc)⟩

end SSA.RunEffects.DetLoop.Proofs
