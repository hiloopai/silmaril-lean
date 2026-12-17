module

public import Silmaril.SSA.Refinement.UniformSwap.Checkpoint.Defs

/-!
# A single indispensable private atom at each failing cut

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs

-- A whole observer state space need not be nominal. Minimise just
-- the finite supports of the particular reached value.
private theorem least_at {Z : Type u} [MulAction (FinPerm 𝔸) Z] {z : Z} {F : Finset 𝔸}
    (h : Supports (↑F : Set 𝔸) z) :
    ∃ K : Finset 𝔸, Supports (↑K : Set 𝔸) z ∧ ∀ V : Finset 𝔸, Supports (↑V : Set 𝔸) z → K ⊆ V := by
  classical
  have hex : ∃ n, ∃ K : Finset 𝔸, Supports (↑K : Set 𝔸) z ∧ K.card = n := ⟨F.card, F, h, rfl⟩
  obtain ⟨K, hk, n⟩ := Nat.find_spec hex
  refine ⟨K, hk, fun V hv => ?_⟩
  have le : K.card ≤ (K ∩ V).card := n.trans_le (Nat.find_min' hex ⟨_, hk.inter hv, rfl⟩)
  rw [← Finset.eq_of_subset_of_card_le Finset.inter_subset_left le]
  exact Finset.inter_subset_right

omit [Nominal 𝔸 A'] in
theorem not_separated_iff {Q : Type u} [MulAction (FinPerm 𝔸) Q] {e : Q}
    {w : Tree (thrSigF 𝔸 Fml S).R Y} {v : Cfg 𝔸 S W Fml (Y ⊕ A)} {C P F : Finset 𝔸}
    (hw : Supports (↑C : Set 𝔸) w) (hv : Supports (↑P : Set 𝔸) (v.dropOut t))
    (he : Supports (↑P : Set 𝔸) e) :
    ¬ Separated F w v t e ↔ ∃ i ∉ F,
      (∀ K : Finset 𝔸, Supports (↑K : Set 𝔸) w → i ∈ K) ∧
      (∀ V : Finset 𝔸, Supports (↑V : Set 𝔸) (v.dropOut t) → Supports (↑V : Set 𝔸) e → i ∈ V) := by
  constructor
  · intro bad
    obtain ⟨K, hk, small⟩ := least_at hw
    have pair : Supports (↑P : Set 𝔸) (v.dropOut t, e) := fun π fix => Prod.ext (hv π fix) (he π fix)
    obtain ⟨V, hv', least⟩ := least_at pair
    have no : ¬ K ∩ V ⊆ F := fun sub => bad ⟨K, V, hk, fun π fix => congrArg Prod.fst (hv' π fix),
      fun π fix => congrArg Prod.snd (hv' π fix), sub⟩
    obtain ⟨i, hi, out⟩ := Finset.not_subset.mp no
    obtain ⟨left, right⟩ := Finset.mem_inter.mp hi
    exact ⟨i, out, fun k h => small k h left, fun y a b =>
      least y (fun π fix => Prod.ext (a π fix) (b π fix)) right⟩
  · rintro ⟨i, out, left, right⟩ ⟨k, y, h, a, b, sub⟩
    exact out (sub (Finset.mem_inter.mpr ⟨left k h, right y a b⟩))

theorem overlap_of_not_checkpoints (H : Square M sem J J' sd c c' τ)
    (fail : ¬ Checkpoints M sem J sd c τ) :
    RecurringOverlap M sem J sd c τ := by
  classical
  unfold Checkpoints at fail
  push Not at fail
  obtain ⟨D, a, p, hd, mem, E, act, T, t, o, q, start, fit, n, no⟩ := fail
  let _ := act
  refine ⟨D, a, p, hd, mem, E, act, T, t, o, q, start, fit, n, fun m hm => ?_⟩
  have bad := no m hm
  simp only [ClearBatch] at bad
  push Not at bad
  obtain ⟨v, w, V, σ, z, x, r, pre, mark, post, out, live, both⟩ := bad
  have path := (pre.trans (Sys.Reach.move mark)).trans post
  obtain ⟨base, val⟩ := Finset.union_subset_iff.mp hd
  have sr := safeD_roundsRev H.hcs H.hc m base (supports_ret_selfD16 (supports_iff_supp.mpr val))
    (show (a, p) ∈ Machine.namesPost J D from ⟨mem, start.part⟩)
  have known := Known.reach H.hW path (start.known sr.supports)
  have kept := KeptRev.reach (sumPost_mono H.hJ) path (kept_oneD16 (fits_one_iff.mp fit) sr)
  have residual := Cfg.supports_dropOut known.pool ((reach_names path) start.id)
  have tree : Supports (↑(sd ∪ supp x) : Set 𝔸) (Tree.dagger c x) :=
    H.hcs.dagger.apply_of Finset.subset_union_left (supports_iff_supp.mpr Finset.subset_union_right)
  obtain ⟨i, privateName, need, shared⟩ := (not_separated_iff tree residual known.state).mp both
  have hx := (Finset.mem_union.mp (need _ tree)).resolve_left fun hi =>
    privateName (Finset.mem_union_left _ (Finset.mem_union_left _ (base hi)))
  exact ⟨v, w, V, σ, z, x, r, i, pre, mark, post, out, (kept.out t _ _ out).2.1,
    live, hx, privateName, need, shared⟩

theorem not_checkpoints_of_overlap (h : RecurringOverlap M sem J sd c τ) : ¬ Checkpoints M sem J sd c τ := by
  rintro ok
  obtain ⟨D, a, p, hd, mem, E, act, T, t, o, q, start, fit, n, bad⟩ := h
  let _ := act
  obtain ⟨m, hm, clear⟩ := ok D a p hd mem E T t o q start fit n
  obtain ⟨v, w, V, σ, z, x, r, i, pre, mark, post, out, _, live, _, priv, left, right⟩ := bad m hm
  rcases clear v w V σ z x r pre mark post out with done | ⟨C, P, hc, hp, he, sub⟩
  · exact live.ne_empty done
  · exact priv (sub (Finset.mem_inter.mpr ⟨left _ hc, right _ hp he⟩))

end Proofs

end SSA.Pool.UniformSwap
