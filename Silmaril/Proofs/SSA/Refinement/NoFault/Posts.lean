module

public import Silmaril.SSA.Refinement.NoFault.Posts.Defs

/-!
# Run postconditions on the no-fault domain

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.11 and `invariant-safety.md` §1.1,
revision `a2ebf544f396e3308a97fe978015623e04822480`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.NoFault.Proofs

universe u

open Nom Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c d e : Tree (thrSigF A F S).R X} {p : Part A W F}
  {L K : Set (Tree (thrSigF A F S).R X)}
variable {E : Pool.Env A W F X} {σ : Cfg A S W F X} {g : Part A W F}
  {Post : Finset A → Set (X × Part A W F)}

open Pool.LocalOutcomes

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem local_iff (hf : Fits sem σ g) :
    ¬ LocalFault M sem D σ ↔ ¬ Fault M sem σ g ∧ Outbox.Local M D σ := by
  rw [localFault_iff hf, not_or]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h i k a κ r ht
    exact not_actionFault_iff.mp (fun bad => h ⟨i, k, a, κ, r, ht, bad⟩)
  · rintro h ⟨i, k, a, κ, r, ht, bad⟩
    exact not_actionFault_iff.mpr (h i k a κ r ht) bad

variable {u v : Finset A × Cfg A S W F X × E.Q} {t : A}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem fits_reach (hf : Fits sem u.2.1 (E.part u.2.2))
    (hr : (sys M sem E).Reach u v) : Fits sem v.2.1 (E.part v.2.2) := by
  induction hr with
  | refl => exact hf
  | tail _ tr ih =>
    rcases tr with hs | ⟨_, hm⟩
    · cases hs with
      | mk _ step _ => exact step.fits ih
    · cases hm with
      | mk _ _ _ fit _ => exact fit

theorem valid_iff :
    Outbox.Valid M sem Post Sp s c p ↔
      Domain M sem Sp s c p ∧ Outbox.Returns M sem Post Sp s c p ∧ Stops M sem Sp s c p := by
  constructor
  · intro h
    refine ⟨⟨h.supports, ?_⟩, h.returns, ?_⟩
    · rintro E _ B q t T o sub start tok fit ⟨K, τ, q'⟩ hr
      obtain ⟨nf, loc, _⟩ := h.prefixes E B q t T o sub start tok fit K τ q' hr
      exact (local_iff (fits_reach fit hr)).mpr ⟨nf, loc⟩
    · exact fun E _ B q t T o sub start tok fit K τ q' hr =>
        (h.prefixes E B q t T o sub start tok fit K τ q' hr).2.2
  · rintro ⟨hc, ret, st⟩
    refine ⟨hc.supports, ret, ?_⟩
    intro E _ B q t T o sub start tok fit K τ q' hr
    obtain ⟨nf, loc⟩ := (local_iff (fits_reach fit hr)).mp (hc.free E B q t T o sub start tok fit _ hr)
    exact ⟨nf, loc, st E B q t T o sub start tok fit K τ q' hr⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- A live id known at the start cannot have been reused by a fork. -/
theorem live_token (ht : t ∈ u.1) (hr : (sys M sem E).Reach u v)
    (hl : t ∈ v.2.1.pool.dom) : v.2.1.tok.val t = u.2.1.tok.val t := by
  induction hr with
  | refl => rfl
  | tail r tr ih =>
    rcases tr with hs | ⟨_, hm⟩
    · cases hs with
      | mk _ step fresh =>
        have hb := Finset.disjoint_right.mp fresh (Finset.mem_union_left _ (reach_names r ht))
        have live := (Finset.mem_union.mp (step.pool_dom hl)).resolve_right hb
        exact (step.tok_of hb hl).trans (ih live)
    · cases hm with
      | mk hf _ move _ _ =>
        have live := move.pool_eq ▸ hl
        exact (move.tok_of hf.out live).trans (ih live)

theorem stops_of_exact (hc : Domain M sem Sp s c p) (hex : ExactTokens sem Sp s) :
    Stops M sem Sp s c p := by
  intro E _ B q t T o sub start tok fit K τ q' hr κ r node K' more
  have nf := hc.free E B q t T o sub start tok fit _ hr
  have permit : Permitted M sem K (τ.tok.val t) r ⟨.inr .stop, PUnit.unit⟩ := by
    by_contra no
    exact nf ⟨t, _, r, node, _, κ, rfl, no⟩
  obtain ⟨φ, eq, value⟩ := permit
  have old := live_token start.id hr (FMap.mem_dom_of_eq_some node)
  have initial : o = some φ := (tokOne_val_self t o).symm.trans (old.symm.trans eq)
  exact hex φ (initial ▸ tok) K' ((sub.trans (reach_names hr)).trans more) value

-- Use the public recorder theorem. Both runs support the same result, but their
-- endpoint knowledge sets may be different.
theorem returns_down (hw : NomSepAlg.W1 A W) (h : NoFault.Order M sem tests Sp s c d p)
    (hi : Outbox.Independent s Post) (hv : Outbox.Returns M sem Post Sp s d p) :
    Outbox.Returns M sem Post Sp s c p := by
  intro E _ B q t T o sub start tok fit K σ q' run i x r out
  obtain ⟨K', τ, run', out', _⟩ :=
    Outbox.transfer h.shows.finRev sub start tok fit ⟨K, σ, run, out, rfl⟩
  obtain ⟨eq, post⟩ := hv E B q t T o sub start tok (fits_one_iff.mp fit) K' τ q' run' i x r out'
  have known {a : Tree (thrSigF A F S).R X} {C ρ} (ha : Domain M sem Sp s a p)
      (hr : (sys M sem E).Reach (B, Cfg.one T t a p o, q) (C, ρ, q'))
      (hy : ρ.out.val i = some (x, r)) : s ∪ supp (x, r) ⊆ C := by
    have k := Known.reach hw hr (start.known (ha.supports.mono sub))
    obtain ⟨_, hx, hp⟩ := Cfg.supports_out k.pool hy
    rw [supp_prod]
    exact Finset.union_subset (sub.trans (reach_names hr)) (Finset.union_subset hx hp)
  exact ⟨eq, hi _ _ _ (known h.right run' out') (known h.left run out) post⟩

end SSA.Refinement.NoFault.Proofs
