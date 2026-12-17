module

public import Silmaril.SSA.LocalDivergence.Runs.Descendants.Defs
public import Silmaril.SSA.LocalDivergence.Runs.Observer.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Contact.Descendants.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Descendants.Image

/-!
# Changing the feedback value by induction on live contacts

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

include hf sq base sx in
/-- Failure of the original open equation forces an infinite chain
of separating swaps. Each swap is at a live return of a marked batch. -/
theorem equation_or_chain (mem : (x, p) ∈ Machine.namesPost J D) :
    (EqSemRuns.pool T he hi hw hl).Rel (Machine.namesPost Q) (fun _ => ∅) D
      (Tree.dagger c x) (Tree.dagger c' (τ x)) p ∨
    (¬ Founded I.Mt T.sem sc c τ (x, p) ∧ SeparatingChain T J sc c c' τ (x, p)) :=
  Proofs.equation_or_chain he hi hw hl hf sq base sx mem

include hf sq base sx in
/-- The original open equation including validity and joint stuckness. -/
theorem equation_of_founded (acc : Founded I.Mt T.sem sc c τ (x, p)) (mem : (x, p) ∈ Machine.namesPost J D) :
    (EqSemRuns.pool T he hi hw hl).Rel (Machine.namesPost Q) (fun _ => ∅) D
      (Tree.dagger c x) (Tree.dagger c' (τ x)) p :=
  Proofs.equation_of_founded he hi hw hl hf sq base sx acc mem

include hf sq base sx sy mx my image ht hk hs in
/-- §4.15 (O) at a known, sound pool. Only the successful entry
needs the descent check. Peers may stay live forever. -/
theorem founded_infs (acc : Founded I.Mt T.sem sc c τ (x, p)) (yes : Infs I.Mt T.sem E D σ q) :
    Infs I.Mt T.sem E D (σ.setThr t (Tree.dagger c y) p) q :=
  Proofs.founded_infs he hi hw hl hf sq base sx sy mx my image ht hk hs acc yes

include hf sq base sx sy mx my image ht hk hs in
/-- Necessary evidence against (O). At each stage one context works
for all sufficiently large batch lengths. The contexts at successive
stages and the observers testing the swaps can differ. -/
theorem failure_chain (yes : Infs I.Mt T.sem E D σ q)
    (no : ¬ Infs I.Mt T.sem E D (σ.setThr t (Tree.dagger c y) p) q) :
    ¬ Founded I.Mt T.sem sc c τ (x, p) ∧ SeparatingChain T J sc c c' τ (x, p) :=
  Proofs.failure_chain he hi hw hl hf sq base sx sy mx my image ht hk hs yes no

universe r

variable {α : Type r} [Preorder α] [WellFoundedLT α]
  {f : X × Part 𝔸 W T.Fml → α} {s : X × Part 𝔸 W T.Fml → Finset 𝔸}

include sq in
/-- Check the source at single-round returns. No termination,
join or finite-outcome assumption is needed for this implication. -/
theorem founded_of_rank (rank : Rank I.Mt T.sem sc c τ J f s) (mem : (x, p) ∈ J) :
    Founded I.Mt T.sem sc c τ (x, p) :=
  Proofs.founded_of_rank he hi hw hl sq rank mem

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

open UniformSwap.Contact.Descendants

include sq base sx in
/-- Failure of the original open equation forces an infinite chain
of separating swaps. Each swap is at a live return of a marked batch. -/
theorem unif_or_separatingChain (mem : (x, p) ∈ Machine.namesPost J D) :
    (poolEqRuns 𝔸).Rel (Machine.namesPost Q) (fun _ => ∅) D
      (Tree.dagger c x) (Tree.dagger c' (τ x)) p ∨
    (¬ Founded (model 𝔸).Mt (thr 𝔸).sem sc c τ (x, p) ∧ SeparatingChain (thr 𝔸) J sc c c' τ (x, p)) :=
  equation_or_chain equivariantD16 noInventD16 Heap.w1 localActD16 finiteOutcomes
    sq base sx mem

include sq base sx in
/-- The original open equation including validity and joint stuckness. -/
theorem unif_of_founded (acc : Founded (model 𝔸).Mt (thr 𝔸).sem sc c τ (x, p))
    (mem : (x, p) ∈ Machine.namesPost J D) :
    (poolEqRuns 𝔸).Rel (Machine.namesPost Q) (fun _ => ∅) D
      (Tree.dagger c x) (Tree.dagger c' (τ x)) p :=
  equation_of_founded equivariantD16 noInventD16 Heap.w1 localActD16 finiteOutcomes
    sq base sx acc mem

include sq base sx sy mx my image ht hk hs in
/-- §4.15 (O) at a known, sound pool. Only the successful entry
needs the descent check. Peers may stay live forever. -/
theorem infs_same_image_of_founded (acc : Founded (model 𝔸).Mt (thr 𝔸).sem sc c τ (x, p))
    (yes : Infs (model 𝔸).Mt (thr 𝔸).sem E D σ q) :
    Infs (model 𝔸).Mt (thr 𝔸).sem E D (σ.setThr t (Tree.dagger c y) p) q :=
  founded_infs equivariantD16 noInventD16 Heap.w1 localActD16 finiteOutcomes
    sq base sx sy mx my image ht hk hs acc yes

include sq base sx sy mx my image ht hk hs in
/-- Necessary evidence against (O). At each stage one context works
for all sufficiently large batch lengths. The contexts at successive
stages and the observers testing the swaps can differ. -/
theorem infs_same_image_chain (yes : Infs (model 𝔸).Mt (thr 𝔸).sem E D σ q)
    (no : ¬ Infs (model 𝔸).Mt (thr 𝔸).sem E D (σ.setThr t (Tree.dagger c y) p) q) :
    ¬ Founded (model 𝔸).Mt (thr 𝔸).sem sc c τ (x, p) ∧ SeparatingChain (thr 𝔸) J sc c c' τ (x, p) :=
  failure_chain equivariantD16 noInventD16 Heap.w1 localActD16 finiteOutcomes
    sq base sx sy mx my image ht hk hs yes no

universe r

variable {α : Type r} [Preorder α] [WellFoundedLT α]
  {f : X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml → α} {s : X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml → Finset 𝔸}

include sq in
/-- Check the source at single-round returns. No termination,
join or finite-outcome assumption is needed for this implication. -/
theorem founded_of_contactRank (rank : Rank (model 𝔸).Mt (thr 𝔸).sem sc c τ J f s)
    (mem : (x, p) ∈ J) :
    Founded (model 𝔸).Mt (thr 𝔸).sem sc c τ (x, p) :=
  founded_of_rank equivariantD16 noInventD16 Heap.w1 localActD16
    sq rank mem

end SSA.Designated.SC.Std
