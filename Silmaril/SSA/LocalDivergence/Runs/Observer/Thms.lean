module

public import Silmaril.SSA.LocalDivergence.Runs.Observer.Joined.Thms
public import Silmaril.SSA.LocalDivergence.Runs.Observer.Pool.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Observer.Image

/-!
# Infinite observations at two feedback inputs with the same projection

Independent results on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, (O) at
`64f20713c8112010468463a5306e49e4acf802cb`. See `NOTICES/KrishnaswamiSSA`.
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

variable (hf : Pool.RunLimit.FiniteOutcomes I.Mt)
  (sq : Square (EqSemRuns.pool T he hi hw hl) Q J J' sc c c' τ)
  (base : sc ⊆ D) (sx : supp x ⊆ D) (sy : supp y ⊆ D)
  (mx : (x, p) ∈ J) (my : (y, p) ∈ J) (image : τ x = τ y)
  (ht : σ.pool.val t = some (Tree.dagger c x, p))
  (hk : Known E D σ q) (hs : Sound I.Mt T.sem E (D, σ, q))

include sq base sx sy mx my image ht hk hs in
/-- No branching assumption. At the projection and at the second
input it suffices to derive pool soundness from the first input. -/
theorem same_image_sound :
    Known E D (σ.setThr t (Tree.dagger c y) p) q ∧
    Sound I.Mt T.sem E (D, σ.setThr t (Tree.dagger c' (τ x)) p, q) ∧
    Sound I.Mt T.sem E (D, σ.setThr t (Tree.dagger c y) p, q) :=
  Proofs.same_image_sound he hi hw hl sq base sx sy mx my image ht hk hs

include hf sq base sx in
/-- All five observations and the original exit post, for a square
whose source has arbitrarily late joined batches. -/
theorem equation_of_joinedBatches (joined : Pool.UniformSwap.JoinedBatches J c)
    (e : (x, p) ∈ Machine.namesPost J D) :
    (EqSemRuns.pool T he hi hw hl).Rel (Machine.namesPost Q) (fun _ => ∅) D
      (Tree.dagger c x) (Tree.dagger c' (τ x)) p :=
  Proofs.equation_of_joinedBatches he hi hw hl hf sq base sx joined e

include hf sq base sx mx ht hk hs in
/-- In a sound source pool, the semantic square alone compares the
endpoint observations of the source loop and the projected loop. -/
theorem projection_divAt :
    DivAt I.Mt T.sem E D σ q z ↔ DivAt I.Mt T.sem E D (σ.setThr t (Tree.dagger c' (τ x)) p) q z :=
  Proofs.projection_divAt he hi hw hl hf sq base sx mx ht hk hs

include hf sq base sx sy mx my image ht hk hs in
/-- Divergence at exactly the same observer state in the two pools.
No restriction on the forks or the map. -/
theorem same_image_divAt :
    DivAt I.Mt T.sem E D σ q z ↔ DivAt I.Mt T.sem E D (σ.setThr t (Tree.dagger c y) p) q z :=
  Proofs.same_image_divAt he hi hw hl hf sq base sx sy mx my image ht hk hs

include hf sq base sx sy mx my image ht hk hs in
/-- Infinitely many marks on one run. Peers already present are unrestricted. -/
theorem same_image_infs_of_joinedBatches (joined : Pool.UniformSwap.JoinedBatches J c) :
    Infs I.Mt T.sem E D σ q ↔ Infs I.Mt T.sem E D (σ.setThr t (Tree.dagger c y) p) q :=
  Proofs.same_image_infs he hi hw hl hf sq base sx sy mx my image ht hk hs joined

end SSA.Designated.Ref.RunLimit

namespace SSA.Designated.SC.Std

open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated.Ref.RunLimit
open Nom Pool SepAlg
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {Q : Set (Y × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml)} {J : Set (X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml)}
  {J' : Set (Z × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml)} {sc D : Finset 𝔸}
  {c : X → (thr 𝔸).Tr (Y ⊕ X)} {c' : Z → (thr 𝔸).Tr (Y ⊕ Z)} {τ : X → Z}
  {x y : X} {p : Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml}
  {E : Pool.Env 𝔸 (Heap 𝔸) (thr 𝔸).Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {σ : Cfg 𝔸 (model 𝔸).sig (Heap 𝔸) (thr 𝔸).Fml Y} {t : 𝔸} {q z : E.Q}

variable (sq : Square (poolEqRuns 𝔸) Q J J' sc c c' τ)
  (base : sc ⊆ D) (sx : supp x ⊆ D) (sy : supp y ⊆ D)
  (mx : (x, p) ∈ J) (my : (y, p) ∈ J) (image : τ x = τ y)
  (ht : σ.pool.val t = some (Tree.dagger c x, p))
  (hk : Known E D σ q) (hs : Sound (model 𝔸).Mt (thr 𝔸).sem E (D, σ, q))

include sq base sx in
/-- The semantic feedback rule with Krishnaswami's proposed no-fork premise. -/
theorem unif_of_forkFree (no : ∀ u, Pool.UniformSwap.ForkFree (c u)) (e : (x, p) ∈ Machine.namesPost J D) :
    (poolEqRuns 𝔸).Rel (Machine.namesPost Q) (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger c' (τ x)) p :=
  equation_of_joinedBatches equivariantD16 noInventD16 Heap.w1 localActD16 finiteOutcomes
    sq base sx (.of_forkFree _ no) e

include sq base sx sy mx my image ht hk hs in
/-- Endpoint clause of (O) for a known, sound standard pool. Both
inputs are supported in the common reservation. Forks are unrestricted. -/
theorem divAt_same_image :
    DivAt (model 𝔸).Mt (thr 𝔸).sem E D σ q z ↔
      DivAt (model 𝔸).Mt (thr 𝔸).sem E D (σ.setThr t (Tree.dagger c y) p) q z :=
  same_image_divAt equivariantD16 noInventD16 Heap.w1 localActD16 finiteOutcomes
    sq base sx sy mx my image ht hk hs

include sq base sx sy mx my image ht hk hs in
/-- Marked clause of (O) on the standard heap with cofinally joined
source batches. This includes every fork-free source. -/
theorem infs_same_image_of_joinedBatches (joined : Pool.UniformSwap.JoinedBatches J c) :
    Infs (model 𝔸).Mt (thr 𝔸).sem E D σ q ↔
      Infs (model 𝔸).Mt (thr 𝔸).sem E D (σ.setThr t (Tree.dagger c y) p) q :=
  same_image_infs_of_joinedBatches equivariantD16 noInventD16 Heap.w1 localActD16 finiteOutcomes
    sq base sx sy mx my image ht hk hs joined

end SSA.Designated.SC.Std
