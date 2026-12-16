module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolCong.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuck.Thms

/-!
# The fifth observation before and after a continuation starts

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.4,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
Adapts his `SyncRev.switch` and `SyncRev.poolLe` in the public port.
The shared shadow gives identical roots before the switch. Afterwards
P3 compares the distinguished thread and the shadow has no further switch.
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

variable {Z : Type u} [Nominal A Z] {f g : Z → Tree (thrSigF A F S).R X}
  {Qt : Finset A → Set (Z × Part A W F)} {t : A}
  {σ₀ : Cfg A S W F (X ⊕ Z)} {σ τ : Cfg A S W F X} {q q' : E.Q}

omit [MulAction (FinPerm A) E.Q] in
private theorem sync_dead (hs : SyncRev M sem f g t Qt D σ₀ σ τ (E.part q))
    (pending : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p))
    (dead : (sys M sem E).Dead (D, σ, q)) : (sys M sem E).Dead (D, τ, q) := by
  have rel : PRel (fun _ _ => True) Eq τ σ := by
    refine ⟨hs.left.tbl.trans hs.right.tbl.symm, hs.left.rest.trans hs.right.rest.symm,
      ?_, ?_, hs.left.tok.trans hs.right.tok.symm⟩
    · intro i
      rcases hs.right.pool i with ⟨e, e'⟩ | ⟨x, y, ex, ey, _, hp⟩
      · exact .inl ⟨e', hs.left.pool.none_left e⟩
      · obtain ⟨z, ez, _, hp'⟩ := hs.left.pool.left ex
        exact .inr ⟨y, z, ey, ez, trivial, hp'.trans hp.symm⟩
    · intro i
      rcases hs.right.out i with ⟨e, e'⟩ | ⟨x, y, ex, ey, hy, hp⟩
      · exact .inl ⟨e', hs.left.out.none_left e⟩
      · obtain ⟨z, ez, hz, hp'⟩ := hs.left.out.left ex
        exact .inr ⟨y, z, ey, ez, Sum.inl.inj (hy.symm.trans hz), hp'.trans hp.symm⟩
  apply dead_rel rel _ dead
  intro i b a p hb ha
  obtain ⟨r, hr, er⟩ := hs.left.thr' ha
  obtain ⟨b', hb', er'⟩ := hs.right.thr hr
  obtain rfl : b = b' := (Prod.mk.inj (Option.some.inj (hb.symm.trans hb'))).1
  change a = Tree.bind r (Sum.elim Tree.ret f) at er
  change b = Tree.bind r (Sum.elim Tree.ret g) at er'
  rw [er, er']
  rcases Tree.cases r with rfl | ⟨x, rfl⟩ | ⟨α, κ, rfl⟩
  · rw [Tree.bot_bind] at er
    exact (dead.1 ⟨i, p, er ▸ ha⟩).elim
  · cases x with
    | inl y => rw [Tree.ret_bind, Tree.ret_bind]; exact .ret rfl
    | inr z => exact (hs.ne_inr pending hr z rfl).elim
  · rw [Tree.bind_node, Tree.bind_node]
    exact .node fun _ => trivial

include hW in
private theorem sync_until_stuck (mono : Monotone Qt)
    (sw : ∀ {K ρ₀ ρ ξ r z p}, SyncRev M sem f g t Qt K ρ₀ ρ ξ (E.part r) → Known E K ρ r →
      StopOk sem Sp (ρ.tok.val t) → ρ₀.pool.val t = some (Tree.ret (Sum.inr z), p) →
      StuckAt M sem E K ρ r q' → StuckAt M sem E K ξ r q')
    (hs : SyncRev M sem f g t Qt D σ₀ σ τ (E.part q)) (hk : Known E D σ q) (ht : t ∈ D)
    (ho : StopOk sem Sp (σ.tok.val t))
    (stuck : StuckAt M sem E D σ q q') : StuckAt M sem E D τ q q' := by
  by_cases h : ∃ z p, σ₀.pool.val t = some (Tree.ret (Sum.inr z), p)
  · obtain ⟨z, p, e⟩ := h
    exact sw hs hk ho e stuck
  obtain ⟨K, ξ, run, live, dead⟩ := stuck
  have sim := sync_untilRev (M := M) (sem := sem) (E := E) (d := f) (d' := g) (t := t)
    (Sp := Sp) hW (fun _ _ h => mono h)
  rcases sim.reach (.mk hs hk ht (fun _ => ho) (iff_of_false id h)) run with
    ⟨_, pre, rel⟩ | ⟨_, _, pre, rel, tail⟩
  · cases rel with
    | mk state _ _ _ pending =>
      refine ⟨_, _, pre, ?_, sync_dead state (fun z p e => pending.mpr ⟨z, p, e⟩) dead⟩
      rwa [state.right.pool.dom_eq, ← state.left.pool.dom_eq]
  · obtain ⟨state, known, _, stop, atReturn⟩ := rel
    obtain ⟨z, p, e⟩ := atReturn.mp trivial
    obtain ⟨_, slot, _⟩ := state.left.thr e
    obtain ⟨L, υ, post, facts⟩ :=
      sw state known (stop (FMap.mem_dom_of_eq_some slot)) e ⟨K, ξ, tail, live, dead⟩
    exact ⟨L, υ, pre.trans post, facts⟩

include hW hM hE hI hsem in
theorem sync_stuck (mono : Monotone Qt)
    (cmp : ∀ D z p, (z, p) ∈ Qt D →
      LeSRev M sem Sp D (f z) (g z) p ∧ ShowsStuckS M sem Sp D (f z) (g z) p)
    (hs : SyncRev M sem f g t Qt D σ₀ σ τ (E.part q)) (hk : Known E D σ q) (ht : t ∈ D)
    (ho : StopOk sem Sp (σ.tok.val t))
    (stuck : StuckAt M sem E D σ q q') : StuckAt M sem E D τ q q' := by
  apply sync_until_stuck hW mono _ hs hk ht ho stuck
  intro K ρ₀ ρ ξ r z p state known stop e hit
  obtain ⟨ord, extra⟩ := cmp _ _ _ (state.no_inr e).2
  obtain ⟨a, ha, ea⟩ := state.left.thr e
  obtain ⟨b, hb, eb⟩ := state.right.thr e
  obtain rfl : a = f z := by simpa only [Bnd, Tree.ret_bind, Sum.elim_inr] using ea
  obtain rfl : b = g z := by simpa only [Bnd, Tree.ret_bind, Sum.elim_inr] using eb
  have hit' := ord.replace_stuck hW hM hE hI hsem extra subset_rfl ha known state.good stop _ hit
  -- Replace the distinguished return by the new continuation in the shadow.
  -- All of its returns now land on the left, so the switch cannot occur again.
  let y : Tree (thrSigF A F S).R (X ⊕ Z) := Tree.bind (g z) fun x => Tree.ret (.inl x)
  have erase (k : Z → Tree (thrSigF A F S).R X) : Bnd k y (g z) := by
    unfold Bnd y
    rw [Tree.bind_assoc]
    simp only [Tree.ret_bind, Sum.elim_inl, Tree.bind_ret]
  have left := state.left.setThr t (erase f) p
  have right := state.right.setThr t (erase g) p
  rw [Cfg.setThr_self hb] at right
  have good := state.good.setThr ha ord.safe' subset_rfl stop
  have joined : SyncRev M sem f g t (fun _ => ∅) K (ρ₀.setThr t y p) (ρ.setThr t (g z) p) ξ
      (E.part r) := by
    refine ⟨⟨left.fits_iff.mp good.fits, ?_⟩, left, right, good⟩
    intro i a v slot
    change (ρ₀.pool.insert t (y, p)).val i = some (a, v) at slot
    by_cases h : i = t
    · subst i
      rw [FMap.val_insert_self] at slot
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj slot)
      exact (safeD_inlRev ord.safe' t t).conseq (fun _ => subset_rfl)
        (StopOk.stopPost (σ := ρ₀) (by rw [← state.left.tok]; exact stop))
    · rw [FMap.val_insert_of_ne _ h] at slot
      exact (state.shadow.safe i a v slot).conseq
        (fun _ _ he z hz => (h (he z hz).1).elim) (fun _ => subset_rfl)
  exact sync_until_stuck (Qt := fun _ => ∅) hW monotone_const (fun st _ _ e _ => (st.no_inr e).2.elim)
    joined (known.setThr ha ord.safe'.supports) (Cfg.supports_thr known.pool ha).1
    (stopOk_empty _) hit'

end SSA.Refinement.TypedEndpoints.Proofs
