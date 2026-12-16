module

public import Silmaril.Proofs.SSA.Refinement.TypedEndpoints.Replay

/-!
# A stuck run must visit a segment end

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.4
and `theorems.md` P9(a), revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
The cut and bind arguments adapt his `PoolBridgeCut`. Factoring the stuck
witness and transferring the fifth observation are new.
-/

public section

namespace SSA.Refinement.TypedEndpoints.Proofs

universe u

open Nom Pool
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c d : Tree (thrSigF A F S).R X} {p : Part A W F}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]

variable (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
  (hI0 : ∀ a w, M.step a w ≠ some ∅)

omit [MulAction (FinPerm A) E.Q] in
include hI0 in
theorem through_end {σ : Cfg A S W F X} {q q' : E.Q} {t : A}
    (one : σ.pool.dom = {t}) (good : GoodRev M sem D σ (E.part q))
    (h : StuckAt M sem E D σ q q') :
    ∃ K τ r, (segSys M sem E t).Reach (D, σ, q) (K, τ, r) ∧ τ.AtEnd t ∧
      StuckAt M sem E K τ r q' := by
  obtain ⟨L, ξ, run, live, dead⟩ := h
  rcases reach_seg run one with ⟨pre, single⟩ | ⟨⟨K, τ, r⟩, pre, atEnd, tail⟩
  · refine ⟨L, ξ, q', pre, ?_, L, ξ, .refl _, live, dead⟩
    obtain ⟨⟨a, v⟩, ht⟩ := FMap.mem_dom_iff.mp (single.symm ▸ Finset.mem_singleton_self t)
    obtain ⟨z, fit⟩ := (GoodRev.reach run good).fits
    have waits := ((LocalOutcomes.disabled_iff fit
      (LocalOutcomes.reachRev_not_localFault good run) dead.1).mp dead.2).1 t a v ht
    rcases (LocalOutcomes.waits_iff_of_progress hI0 _).mp waits with
      ⟨ℓ, κ, _, rfl, _⟩ | ⟨i, κ, _, rfl, _⟩
    · exact ⟨_, _, _, ht, Tree.cut_thr .acquire ℓ κ⟩
    · exact ⟨_, _, _, ht, Tree.cut_thr .join i κ⟩
  · exact ⟨K, τ, r, pre, atEnd, L, ξ, tail, live, dead⟩

include hW hE hI hsem hI0 in
theorem of_cut (hc : M.SafeDRev sem (fun _ => Set.univ) Sp s c p)
    (hd : M.SafeDRev sem (fun _ => Set.univ) Sp s d p)
    (href : M.RefNom s (Tree.cut c) (Tree.cut d) p.1) :
    Observations.Order M sem {Observations.dead} Sp s c d p := by
  refine OpenLock.Correspondence.order_iff.mpr
    ⟨LeSRev.of_cut hW hE hI hsem hc.supports hd.supports hc hd href, ?_⟩
  intro E _ D q t T o sub start stop fit q' stuck
  obtain ⟨K, τ, r, pre, atEnd, tail⟩ := through_end hI0 (t := t) rfl
    (good_one_of_safeDRev hc sub stop fit) stuck
  obtain ⟨_, hk, hk', ht, ht', hole, fits, frame, named, known⟩ :=
    one_start hsem (hc.supports.mono sub) (hd.supports.mono sub) start fit
  obtain ⟨π, L, fixes, incl, src, reach⟩ :=
    end_catch hW hE hI hsem hk ht hk' ht' hole fits frame
      (fun N q₁ v => href.exits _ D _ sub named known frame N q₁ v) pre atEnd
  exact splice hW hE hsem hk' incl src fixes reach tail

include hW hE hI in
theorem agree_cut {a b : Tree S.R X} (hp : supp p ⊆ s)
    (ha : Supports (↑s : Set A) a) (hb : Supports (↑s : Set A) b)
    (hag : M.AgreeNom s a b p.1) :
    M.AgreeNom s (Tree.cut (Tree.thrF a : Tree (thrSigF A F S).R X)) (Tree.cut (Tree.thrF b)) p.1 := by
  have hr : FunSupports (↑s : Set A)
      (fun x : X => (Tree.ret (.inl x) : Tree S.R (Tree.End A F S X))) :=
    fun π _ x => Tree.smul_ret π _
  rw [Tree.cut_thrF, Tree.cut_thrF]
  have hp₁ : supp p.1 ⊆ s :=
    (show supp p.1 ⊆ supp p from supp_prod (𝔸 := A) p.1 p.2 ▸ Finset.subset_union_left).trans hp
  exact Machine.AgreeNom.bind hE hI hW ha hb hp₁ hr hr hag
    (fun _ _ _ => Machine.AgreeNom.refl _ _ _)

include hW hE hI hsem hI0 in
theorem of_agreeNom {a b : Tree S.R X} (hp : supp p ⊆ s)
    (ha : Supports (↑s : Set A) a) (hb : Supports (↑s : Set A) b)
    (hc : M.SafeDRev sem (fun _ => Set.univ) Sp s (Tree.thrF a) p)
    (hd : M.SafeDRev sem (fun _ => Set.univ) Sp s (Tree.thrF b) p)
    (hag : M.AgreeNom s a b p.1) :
    NoFault.EquivS M sem Sp s (Tree.thrF a) (Tree.thrF b) p := by
  obtain ⟨fwd, bwd⟩ := Machine.agreeNom_iff.mp (agree_cut hW hE hI hp ha hb hag)
  exact ⟨NoFault.of_observations (of_cut hW hE hI hsem hI0 hc hd fwd),
    NoFault.of_observations (of_cut hW hE hI hsem hI0 hd hc bwd)⟩

end SSA.Refinement.TypedEndpoints.Proofs
