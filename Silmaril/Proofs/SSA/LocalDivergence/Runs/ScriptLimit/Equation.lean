module

public import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Limit
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Uniformity
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Observer.Image

/-!
# Discharge the feedback equation and observer independence from script plans

Independent work on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (T5),
`8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ScriptLimit

open Nom Pool SepAlg
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

namespace Proofs

open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated.Ref.RunLimit
open _root_.SSA.Designated.Ref.RunLimit.Proofs (reverse restrict_square admitted)

variable {D : Finset A} {x y : X} {p : Owned A}
  (sq : Square (poolEqRuns A) Q J J' sc c d τ) (base : sc ⊆ D) (sx : supp x ⊆ D)

include sq base sx in
theorem equation (mem : (x, p) ∈ Machine.namesPost J D) (scripts : PlansAt J sc D c d τ x p) :
    (poolEqRuns A).Rel (Machine.namesPost Q) (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger d (τ x)) p := by
  rcases _root_.SSA.Designated.Ref.RunLimit.alternative equivariantD16 noInventD16 Heap.w1 localActD16
    finiteOutcomes sq base (Machine.supports_ret_of_supp sx) mem with win | ⟨test, _⟩
  · exact win
  obtain ⟨E, _, U, q, t, L, o, sub, st, fit, yes, fail⟩ := test
  obtain ⟨_, _, plan, init⟩ := scripts E U q t L o sub st fit yes
  have m : (x, p) ∈ Machine.namesPost (admitted (thr A) J) U :=
    ⟨⟨mem.1, (HasStart.of_start (Finset.empty_subset _) st fit).cast⟩, st.part⟩
  have rev := reverse equivariantD16 noInventD16 Heap.w1 localActD16 sq (base.trans sub)
    (Machine.supports_ret_of_supp (sx.trans sub)) m
  let v : Site E X := ⟨U, Cfg.one L t (Tree.dagger d (τ x)) p o, q, t, x, p⟩
  have e : Entry sc J d τ v :=
    ⟨base.trans sub, sx.trans sub, mem.1, FMap.val_single_self _ _, st.known rev.valid.sup, fits_one_iff.mp fit⟩
  exact (fail (plan_infs sq plan e init)).elim

include sq base sx in
theorem same_image (sy : supp y ⊆ D) (mx : (x, p) ∈ J) (my : (y, p) ∈ J) (image : τ x = τ y)
    {σ : Cfg A (model A).sig (Heap A) (thr A).Fml Y} {t : A} {q : E.Q}
    (ht : σ.pool.val t = some (Tree.dagger c x, p)) (hk : Known E D σ q)
    (hs : Sound (model A).Mt (thr A).sem E (D, σ, q))
    {due : ℕ → Prop} {P : ℕ → Site E X → Prop} (plan : Plan sc J c d τ due P)
    (init : P 0 ⟨D, σ.setThr t (Tree.dagger d (τ x)) p, q, t, x, p⟩) :
    Infs (model A).Mt (thr A).sem E D (σ.setThr t (Tree.dagger c y) p) q := by
  have part := (Cfg.supports_thr hk.pool ht).2.2
  have H := restrict_square equivariantD16 noInventD16 Heap.w1 localActD16 sq
  have st := _root_.SSA.Designated.Ref.RunLimit.Proofs.hasStart_here (X := X) ht hk hs.here.fits
  have back := reverse equivariantD16 noInventD16 Heap.w1 localActD16 sq base
    (Machine.supports_ret_of_supp sy) ⟨⟨my, st⟩, part⟩
  rw [← image] at back
  have known := hk.setThr ht back.valid.sup
  obtain ⟨_, sound, _⟩ := same_image_sound equivariantD16 noInventD16 Heap.w1 localActD16
    sq base sx sy mx my image ht hk hs
  let v : Site E X := ⟨D, σ.setThr t (Tree.dagger d (τ x)) p, q, t, x, p⟩
  have e : Entry sc J d τ v := ⟨base, sx, mx, FMap.val_insert_self _ _ _, known, sound.here.fits⟩
  have yes := plan_infs sq plan e init
  have win := (back.shows.replace H.hW H.hM H.hE H.hI H.hsem back.valid'.sup
    subset_rfl (FMap.val_insert_self _ _ _) known sound (stopOk_empty _)).2.2.2 yes
  rwa [Cfg.setThr_setThr] at win

end Proofs
end SSA.Designated.SC.Std.ScriptLimit
