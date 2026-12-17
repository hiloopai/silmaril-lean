module

public import Silmaril.SSA.LocalDivergence.Runs.Descendants.Defs
public import Silmaril.SSA.LocalDivergence.Runs.Observer.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Contact.Descendants.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Extract

/-!
# A swap at a live return provides the next separating test

Independent proofs for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), at
`d92c7ea60350d4e818fe68f39d23bc43f1a14b41`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.RunLimit

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 B W} {T : ThrModel I.toInterpretation N}
  {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 𝔸 W) (hl : ∀ a, I.mach.LocalAct a)
  {Q : Set (Y × Part 𝔸 W T.Fml)} {J : Set (X × Part 𝔸 W T.Fml)}
  {J' : Set (Z × Part 𝔸 W T.Fml)} {sc D : Finset 𝔸}
  {c : X → T.Tr (Y ⊕ X)} {c' : Z → T.Tr (Y ⊕ Z)} {τ : X → Z}
  {x : X} {p : Part 𝔸 W T.Fml}

variable {y : X} {E : Pool.Env 𝔸 W T.Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {σ : Cfg 𝔸 I.sig W T.Fml Y} {t : 𝔸} {q z : E.Q}

open UniformSwap.Contact.Descendants

variable (hf : Pool.RunLimit.FiniteOutcomes I.Mt)
  (sq : Square (EqSemRuns.pool T he hi hw hl) Q J J' sc c c' τ)
  (base : sc ⊆ D) (sx : supp x ⊆ D) (sy : supp y ⊆ D)
  (mx : (x, p) ∈ J) (my : (y, p) ∈ J) (image : τ x = τ y)
  (ht : σ.pool.val t = some (Tree.dagger c x, p))
  (hk : Known E D σ q) (hs : Sound I.Mt T.sem E (D, σ, q))

namespace Proofs

open UniformSwap.Contact

/-- A fitting test which succeeds for the source and fails after
projection. Failure is always at the stated invariant entry. -/
abbrev Lost (T : ThrModel I.toInterpretation N) (J : Set (X × Part 𝔸 W T.Fml))
    (sc : Finset 𝔸) (c : X → T.Tr (Y ⊕ X)) (c' : Z → T.Tr (Y ⊕ Z)) (τ : X → Z)
    (w : X × Part 𝔸 W T.Fml) : Prop :=
  w ∈ J ∧ ∃ V, sc ∪ supp w.1 ⊆ V ∧ MarkTest T V (Tree.dagger c w.1) (Tree.dagger c' (τ w.1)) w.2

include hf sq base in
private theorem lift_swap (mem : (x, p) ∈ admitted T J) (sep : Separated I.Mt T.sem c τ D (x, p)) :
    SeparatingReturn T J sc c τ D (x, p) ∧ Lost T J sc c c' τ (x, p) := by
  classical
  obtain ⟨U, i, j, sub, add, hi', hj, fail⟩ := sep
  obtain ⟨arg, part⟩ := Finset.union_subset_iff.mp sub
  obtain ⟨du, sx⟩ := Finset.union_subset_iff.mp arg
  have bound := Finset.union_subset (base.trans du) sx
  have e : (x, p) ∈ Machine.namesPost (admitted T J) U := ⟨mem, part⟩
  obtain ⟨name, outside⟩ := Finset.mem_sdiff.mp hi'
  have ok : PrivateSwap sc τ x p i j := by
    refine ⟨Finset.mem_sdiff.mpr ⟨name, fun h => outside
      (Finset.union_subset_union_left (Finset.union_subset_union_left base) h)⟩, ?_⟩
    intro h
    apply hj
    rw [show D ∪ supp x ∪ supp (τ x) ∪ supp p = supp x ∪ (D ∪ supp (τ x) ∪ supp p) by ac_rfl]
    exact Finset.union_subset_union_right
      (Finset.union_subset_union_left (Finset.union_subset_union_left base)) h
  have witness : SwapWitness T J sc c τ U x p i j := by
    by_contra missing
    exact fail (compare_swap he hi hw hl hf sq bound add e ok missing)
  refine ⟨⟨U, i, j, du, fun m => outside (Finset.mem_union_left _ (Finset.mem_union_left _ m)),
    fun m => hj (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ m))), witness⟩,
    mem.1, U, bound, ?_⟩
  obtain ⟨E, act, V, q, t, L, o, uv, st, fit, yes, no⟩ := witness.marked
  obtain ⟨eq, other, sy, _⟩ := swap_data (restrict_square he hi hw hl sq) bound add e ok
  have rev := reverse he hi hw hl sq (base.trans du) (Machine.supports_ret_of_supp sy) other
  rw [eq] at rev
  exact ⟨E, act, V, q, t, L, o, uv, st, fit, yes,
    fun win => no (rev.shows.infs E V q t L o uv st (stopOk_empty _) (fits_one_iff.mp fit) win)⟩

include hf sq in
theorem lost_step (v : X × Part 𝔸 W T.Fml) (h : Lost T J sc c c' τ v) :
    ∃ a, After I.Mt T.sem sc c v a ∧ ∃ (ctx : Trial I.Mt T.sem sc c a) (n : ℕ),
      ∀ m ≥ n, ∃ w, ctx.hit τ m w ∧ SeparatingReturn T J sc c τ ctx.names w ∧ Lost T J sc c c' τ w := by
  obtain ⟨mem, _, bound, E, _, U, q, t, L, o, sub, st, fit, yes, no⟩ := h
  have start : HasStart I.sig X T.sem ∅ v.2 := (HasStart.of_start (Finset.empty_subset _) st fit).cast
  obtain ⟨a, path, ctx, n, later⟩ := Descendants.step (restrict_square he hi hw hl sq)
    (bound.trans sub) ⟨mem, start⟩ st fit yes no
  refine ⟨a, path, ctx, n, fun m ge => ?_⟩
  obtain ⟨⟨x, p⟩, entry, hit, sep⟩ := later m ge
  exact ⟨(x, p), hit, lift_swap he hi hw hl hf sq (Finset.subset_union_left.trans ctx.bound) entry sep⟩

end Proofs
end SSA.Designated.Ref.RunLimit
