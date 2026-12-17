module

import Silmaril.SSA.KrishnaswamiRenameRun.Thms
import Silmaril.SSA.NamedRunScripts.Thms
import Silmaril.SSA.PoolScripts.Standard.Thms

/-!
# Clients of Neel Krishnaswami's run-renaming theorems

The first two clients work on arbitrary systems. The others use his
standard SC heap, including the independent Silmaril observer for (T1).
-/

namespace SSA.RenameRunClient

open Nom

section Systems

variable {A St : Type*} {S : Sys St} {act : FinPerm A → St → St}
  {nm : St → Finset A} {K : St → Prop} {s₀ : St} {F : Set A}

/-- Restricting marked progress in this way loses no witnesses of existence. -/
theorem marked_iff (r : S.Renames act nm K) (k : K s₀) (inf : F.Infinite) :
    (S.into (S.Renamed act nm s₀ F S.Inf)).Inf s₀ ↔ S.Inf s₀ :=
  ⟨Sys.Inf.of_into, Sys.Inf.rename r k inf⟩

/-- The source state needs its own argument because `into` restricts targets.
Every reachable state has the full statewise witness, even at zero steps. -/
theorem witness_at {good : St → Prop} (r : S.Renames act nm K) (k : K s₀) (g : good s₀)
    {u : St} (path : (S.into (S.Renamed act nm s₀ F good)).Reach s₀ u) :
    S.Reach s₀ u ∧ S.Renamed act nm s₀ F good u := by
  refine ⟨path.of_into, ?_⟩
  rcases path.into_mem with eq | h
  · subst u
    exact ⟨Set.subset_union_left, 1, s₀, fun _ _ => rfl, .refl _, g,
      (r.fixes 1 s₀ k fun _ _ => rfl).symm⟩
  · exact h

end Systems

open Pool Designated.SC.Std
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {D : Finset A} {F : Set A} {σ : Cfg A (model A).sig (Heap A) (thr A).Fml X}

local notation "M" => Designated.Ref.Model.Mt (model A)
local notation "sem" => Designated.Ref.ThrModel.sem (thr A)

/-- Divergence includes bottom. It takes no environment moves. -/
theorem pool_div_iff {E : Pool.Env A (Heap A) (thr A).Fml X}
    [MulAction (FinPerm A) E.Q] {q : E.Q} (k : Known E D σ q) (inf : F.Infinite) :
    let S := sys M sem E
    (S.into (S.Renamed stSmul Prod.fst (D, σ, q) F S.Div)).Div (D, σ, q) ↔ S.Div (D, σ, q) :=
  ⟨Sys.Div.of_into, SC.Pool.Div.rename_pool mt_equivariant (thr A).sem_smul Heap.w1 k inf⟩

/-- With an infinite complement there is a single infinite set missed
by the knowledge of every state reachable in the restricted system. -/
theorem infinite_reserve {E : Pool.Env A (Heap A) (thr A).Fml X}
    [MulAction (FinPerm A) E.Q] {q : E.Q} (k : Known E D σ q) (inf : F.Infinite)
    (spare : Fᶜ.Infinite) (h : Infs M sem E D σ q) :
    let S := sys M sem E
    let R := S.into (S.Renamed stSmul Prod.fst (D, σ, q) F S.Inf)
    R.Inf (D, σ, q) ∧ ∃ B : Set A, B.Infinite ∧
      ∀ u, R.Reach (D, σ, q) u → Disjoint B (↑u.1 : Set A) := by
  have r := SC.Pool.renames_sys (E := E) mt_equivariant (thr A).sem_smul Heap.w1
  refine ⟨SC.Pool.Infs.rename mt_equivariant (thr A).sem_smul Heap.w1 k inf h,
    Fᶜ \ ↑D, spare.sdiff D.finite_toSet, ?_⟩
  intro u path
  have bound := (witness_at r k h path).2.1
  exact Set.disjoint_left.mpr fun _ ha hb => (bound hb).elim ha.2 ha.1

open PoolScripts NamedRunScripts

/-- Apply (D4) beside the actual observer at any supported renamed cursor.
D bounds the pool and the images exposed so far. Future names can be unbounded. -/
theorem script_within {w : Script A (Heap A) (thr A).Fml X} {G : Finset A}
    (vis : Visible w G) {i : ℕ} (live : ∀ k < i, w.active k) (π : FinPerm A)
    (hp : Supports (↑D : Set A) σ) (seen : (w.seen G i).map π.toEmbedding ⊆ D)
    (inf : F.Infinite) (h : Infs M sem (observer w G) D σ (π • w.atPos G i)) :
    ((sys M sem (observer w G)).into fun u => (↑u.1 : Set A) ⊆ ↑D ∪ F).Inf
      (D, σ, π • w.atPos G i) := by
  have k : Known (observer w G) D σ (π • w.atPos G i) :=
    ⟨named_at vis D, hp, (cursor_support_iff vis live).mpr seen⟩
  exact h.within mt_equivariant (thr A).sem_smul Heap.w1 k inf

end SSA.RenameRunClient
