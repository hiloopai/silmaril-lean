module

public import Silmaril.SSA.LocalDivergence.Runs.Observer.Thms
public import Silmaril.SSA.LocalDivergence.Runs.Recurrence.Pool.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Recurrence.Square

/-!
# Infinitely marked feedback in the presence of persistent children

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), revision
`e4bd9661e941d1788c6ad5e4a84aba8863290c72`. See `NOTICES/KrishnaswamiSSA`.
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

open Pool.PoolTraces
open Pool.RunLimit (EscapeAt Recurrent RecurrentAt)

include hf sq base sx sy mx my image ht hk hs in
/-- Failure of (O) forces two internal paths leaving every orbit.
They test the same schedule, possibly at different positions. -/
theorem same_image_escape (yes : Infs I.Mt T.sem E D σ q)
    (no : ¬ Infs I.Mt T.sem E D (σ.setThr t (Tree.dagger c y) p) q) :
    ∃ w : List (Letter E), ∃ f, Infs I.Mt T.sem (along D (some f : Tail E)) D σ ⟨q, w, 0⟩ ∧
      (∃ v K a, EscapeAt I.Mt T.sem E D (σ.setThr t (Tree.dagger c' (τ x)) p) q w (some f) v K a) ∧
      (∃ v K a, EscapeAt I.Mt T.sem E D (σ.setThr t (Tree.dagger c y) p) q w (some f) v K a) :=
  Proofs.same_image_escape he hi hw hl hf sq base sx sy mx my image ht hk hs yes no

include hf sq base sx sy mx my image ht hk hs in
/-- Recurrence in either receiving pool gives one infinitely marked
run at the other input. No condition on joins or retained names. -/
theorem same_image_of_recurrent
    (recurs : Recurrent I.Mt T.sem E D (σ.setThr t (Tree.dagger c' (τ x)) p) q ∨
      Recurrent I.Mt T.sem E D (σ.setThr t (Tree.dagger c y) p) q)
    (yes : Infs I.Mt T.sem E D σ q) : Infs I.Mt T.sem E D (σ.setThr t (Tree.dagger c y) p) q :=
  Proofs.same_image_of_recurrent he hi hw hl hf sq base sx sy mx my image ht hk hs recurs yes

include hf sq base sx in
/-- At one entry, recurrence in the open tests of the projected loop
suffices for unrestricted feedback projection with the given exit post. -/
theorem equation_of_recurrent (mem : (x, p) ∈ Machine.namesPost J D)
    (recurs : RecurrentAt I.Mt T.sem D (Tree.dagger c' (τ x)) p) :
    (EqSemRuns.pool T he hi hw hl).Rel (Machine.namesPost Q) (fun _ => ∅) D
      (Tree.dagger c x) (Tree.dagger c' (τ x)) p :=
  Proofs.equation_of_recurrent he hi hw hl hf sq base sx mem recurs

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

open Pool.PoolTraces
open Pool.RunLimit (EscapeAt Recurrent RecurrentAt)

include sq base sx sy mx my image ht hk hs in
/-- A necessary witness for failure of (O) on the standard heap.
Both paths are in actual pools, with no fairness assumption. -/
theorem infs_same_image_escape (yes : Infs (model 𝔸).Mt (thr 𝔸).sem E D σ q)
    (no : ¬ Infs (model 𝔸).Mt (thr 𝔸).sem E D (σ.setThr t (Tree.dagger c y) p) q) :
    ∃ w : List (Letter E), ∃ f,
      Infs (model 𝔸).Mt (thr 𝔸).sem (along D (some f : Tail E)) D σ ⟨q, w, 0⟩ ∧
      (∃ v K a, EscapeAt (model 𝔸).Mt (thr 𝔸).sem E D (σ.setThr t (Tree.dagger c' (τ x)) p) q w (some f) v K a) ∧
      (∃ v K a, EscapeAt (model 𝔸).Mt (thr 𝔸).sem E D (σ.setThr t (Tree.dagger c y) p) q w (some f) v K a) :=
  same_image_escape equivariantD16 noInventD16 Heap.w1 localActD16 finiteOutcomes
    sq base sx sy mx my image ht hk hs yes no

include sq base sx sy mx my image ht hk hs in
/-- The marked implication of (O) on the standard heap with binary choice.
The recurrence test may use the common projection or the other input. -/
theorem infs_same_image_of_recurrent
    (recurs : Recurrent (model 𝔸).Mt (thr 𝔸).sem E D (σ.setThr t (Tree.dagger c' (τ x)) p) q ∨
      Recurrent (model 𝔸).Mt (thr 𝔸).sem E D (σ.setThr t (Tree.dagger c y) p) q)
    (yes : Infs (model 𝔸).Mt (thr 𝔸).sem E D σ q) :
    Infs (model 𝔸).Mt (thr 𝔸).sem E D (σ.setThr t (Tree.dagger c y) p) q :=
  same_image_of_recurrent equivariantD16 noInventD16 Heap.w1 localActD16 finiteOutcomes
    sq base sx sy mx my image ht hk hs recurs yes

include sq base sx in
/-- The full equation at this entry. Only autonomous runs of the
projected thread and its descendants are subject to the recurrence check. -/
theorem unif_of_recurrent (mem : (x, p) ∈ Machine.namesPost J D)
    (recurs : RecurrentAt (model 𝔸).Mt (thr 𝔸).sem D (Tree.dagger c' (τ x)) p) :
    (poolEqRuns 𝔸).Rel (Machine.namesPost Q) (fun _ => ∅) D
      (Tree.dagger c x) (Tree.dagger c' (τ x)) p :=
  equation_of_recurrent equivariantD16 noInventD16 Heap.w1 localActD16 finiteOutcomes
    sq base sx mem recurs

end SSA.Designated.SC.Std
