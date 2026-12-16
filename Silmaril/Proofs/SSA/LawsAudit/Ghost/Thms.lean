module

public import Silmaril.SSA.Krishnaswami.Ghost.Triples.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Mach.Thms
public import Silmaril.SSA.Krishnaswami.Std.Model.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Term.Thms
public import Silmaril.SSA.BaseObservations.Ghost.Thms

/-!
# Weakest preconditions for nominal ghost steps

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md` §3.8.
See `NOTICES/KrishnaswamiSSA`. We lift Silmaril’s `BaseObservations`
tests to the concurrent machine, including the impossible input.
-/

public section

namespace SSA.LawsAudit.Ghost.Proofs

open Nom SepAlg
open scoped Pointwise
open Silmaril.SSA.AssertionPowerset (wand)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  {J : Type} {El : J → Type} {W : Type}
  [∀ j, Nominal 𝔸 (El j)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {j : J} {F : Fam 𝔸 (El j) W}
  {P : Set W} {Q : Set (El j × W)} {D : Finset 𝔸}

open Machine in
/-- The single-step tests also apply to the restricted concurrent machine.
Inhale is admitted unconditionally, exhale under determinacy and observe under functionality. -/
theorem admitted {a : (ghostSig 𝔸 S El W).Act} (ha : TStep 𝔸 S El W a)
    (Q : Set ((ghostSig 𝔸 S El W).R a × W)) :
    (M.withGhostT El).Triple (Tree.op a) P Q ↔
      (M.withGhost El).Triple (Tree.op a) P Q := by
  refine ⟨fun h => (withGhostT_sub M).triple h, fun h => Triple.op ?_⟩
  intro x hx g w hj
  rw [withGhostT, only_step_of ha]
  exact h.of_op x hx g w hj

private theorem required {a : (ghostSig 𝔸 S El W).Act}
    {Q : Set ((ghostSig 𝔸 S El W).R a × W)}
    (h : (M.withGhostT El).Triple (Tree.op a) P Q) (hp : P.Nonempty) :
    Machine.TStep 𝔸 S El W a := by
  obtain ⟨w, hw⟩ := hp
  obtain ⟨O, he, _⟩ := h.of_op w hw emp w (join_emp w)
  exact Machine.only_mem (M := M.withGhost El) (w := w) (by rw [← Machine.withGhostT, he]; simp)

private theorem test {a : (ghostSig 𝔸 S El W).Act}
    {Q : Set ((ghostSig 𝔸 S El W).R a × W)} {R : Set W}
    (h : Machine.TStep 𝔸 S El W a → ((M.withGhost El).Triple (Tree.op a) P Q ↔ P ⊆ R)) :
    (M.withGhostT El).Triple (Tree.op a) P Q ↔
      (P.Nonempty → Machine.TStep 𝔸 S El W a) ∧ P ⊆ R := by
  by_cases hn : P.Nonempty
  · constructor
    · intro ht
      have ha := required ht hn
      exact ⟨fun _ => ha, ((admitted ha Q).trans (h ha)).mp ht⟩
    · rintro ⟨ha, hr⟩
      exact ((admitted (ha hn) Q).trans (h (ha hn))).mpr hr
  · exact ⟨fun _ => ⟨fun k => (hn k).elim, fun x hx => (hn ⟨x, hx⟩).elim⟩,
      fun _ x hx => (hn ⟨x, hx⟩).elim⟩

/-- Test compatible additions whose private names avoid the input and
a support of the post. There is no nonemptiness test. -/
theorem inhale_iff (hw : NomSepAlg.W1 𝔸 W) (hs : Supports (↑D : Set 𝔸) Q) :
    (M.withGhostT El).Triple (inhaleT S j F) P Q ↔ P ⊆ BaseObservations.inhalePre F Q D := by
  exact (admitted (a := inhA S j F) trivial Q).trans (BaseObservations.inhale_iff M F hw hs)

/-- The split test requires existence and excludes every bad remainder.
Any one inhabited input forces global determinacy. -/
theorem exhale_iff (hw : NomSepAlg.W1 𝔸 W) (hs : Supports (↑D : Set 𝔸) Q) :
    (M.withGhostT El).Triple (exhaleT S j F) P Q ↔
      (P.Nonempty → F.Determinate) ∧ P ⊆ BaseObservations.splitPre false F Q := by
  apply test (a := exhA S j F)
  intro ha
  rw [BaseObservations.split_exhale F ha]
  exact BaseObservations.exhale_iff M F hw ha hs

/-- Test the original state for every matching witness. An inhabited
input forces global functionality. -/
theorem observe_iff (hw : NomSepAlg.W1 𝔸 W) (hs : Supports (↑D : Set 𝔸) Q) :
    (M.withGhostT El).Triple (observeT S j F) P Q ↔
      (P.Nonempty → F.Functional) ∧ P ⊆ BaseObservations.splitPre true F Q := by
  apply test (a := obsA S j F)
  intro ha
  rw [BaseObservations.split_observe F ha]
  exact BaseObservations.observe_iff M F hw ha hs

/-- On the concurrent standard heap, an available location-valued inhale
can avoid any particular name, whereas the ordinary wand tests it. -/
theorem wand_not_necessary (k : 𝔸) :
    let I := Std.model 𝔸
    let F := (Ref.Assn.emp : Ref.Assn I [.base .loc]).fam PUnit.unit
    let Q := {v : 𝔸 × Heap 𝔸 | v.1 ≠ k}
    I.Mt.Triple (I.inhale (.base .loc) F) {emp} Q ∧
      (∀ w, (inhaleSet F w).Nonempty) ∧ emp ∉ wand (F.sat k) {w | (k, w) ∈ Q} := by
  let I := Std.model 𝔸
  let F : Fam 𝔸 𝔸 (Heap 𝔸) := (Ref.Assn.emp : Ref.Assn I [.base .loc]).fam PUnit.unit
  obtain ⟨hs, e, _⟩ := BaseObservations.wand_strict (W := Heap 𝔸) k
  constructor
  · apply (inhale_iff (M := Std.mach 𝔸) (El := Ref.TyDen I.base)
      (D := {k}) (j := .base .loc) Heap.w1 (by simpa using hs)).mpr
    exact (Set.subset_univ _).trans e.ge
  · exact ⟨fun w => inhaleSet_nonempty Std.w2 F (a := k) rfl ⟨w, join_emp w⟩,
      fun h => h emp rfl emp (join_emp emp) rfl⟩

end SSA.LawsAudit.Ghost.Proofs
