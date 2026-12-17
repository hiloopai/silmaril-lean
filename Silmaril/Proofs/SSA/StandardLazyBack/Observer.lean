module

public import Silmaril.SSA.StandardLazyBack.Quiet.Defs
import Silmaril.SSA.StandardLazyBack.Heap.Thms
import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBackHeap.Thms

/-! Shared facts about the quiet observer in Neel Krishnaswami's SC model.
Independent Silmaril proofs. -/

public section

namespace SSA.StandardLazyBack.Proofs.Quiet

open Pool Nom SepAlg StandardLazyBack.Quiet
open SC.Pool (LibSt stripTok_empty markHeld_empty)
open V292a0645.SC.Pool (LzSt BackHyp)
open scoped ProdAlg Pointwise

attribute [local instance] StandardLazyBack.Quiet.resourceAlg

theorem named (k : ℕ) (G : Finset ℕ) : (observer k).Named G where
  part π _ _ := (NomSepAlg.smul_emp π).symm
  move := by
    rintro π _ _ _ N _ _ _ ⟨rfl, card, rfl, rfl⟩
    exact ⟨Finset.map_empty _, (Finset.card_map _).trans card, rfl, rfl⟩
  known := by rintro _ _ _ _ _ _ ⟨rfl, _⟩; exact Finset.empty_subset _
  made := by
    rintro _ _ _ _ _ _ _ _ _ ⟨_, _, rfl, _⟩
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  fresh := by rintro _ _ _ _ _ _ ⟨_, _, rfl, _⟩; exact Finset.empty_subset _

theorem hypotheses (k : ℕ) : BackHyp M sem (observer k) id Heap.dom D :=
  StandardLazyBack.backHyp (named k D) (fun _ _ => rfl)

private theorem liberal_named (k : ℕ) : (liberal k).Named D := by
  have H := hypotheses k
  exact SC.Pool.Env.Named.liberal H.w1 H.pers H.equiv H.noInv H.semEq H.named (fun _ _ _ h => h)

theorem guarded_named (k : ℕ) : (guarded k).Named D := by
  have H := hypotheses k
  exact V292a0645.SC.Pool.Env.Named.lazy H.w1 H.pers H.equiv H.noInv H.semEq
    (fun _ _ _ _ _ h => h) (liberal_named k) (fun _ _ _ h => h) (fun _ _ _ => rfl)

theorem historical_named (k : ℕ) : (historical k).Named D := by
  have H := hypotheses k
  exact V2a3fbcd1.SC.Pool.Env.Named.lazy H.w1 H.pers H.equiv H.noInv H.semEq
    (fun _ _ _ _ _ h => h) (liberal_named k) (fun _ _ _ h => h) (fun _ _ _ => rfl)

theorem empty_supported : Supports (↑D : Set ℕ) empty :=
  Cfg.supports_iff.mpr ⟨Tbl.supports_nil, FMap.supports_empty, FMap.supports_empty,
    fun π _ => NomSepAlg.smul_emp π, FMap.supports_empty⟩

theorem base_supported : Supports (↑D : Set ℕ) base :=
  LibSt.supports_iff.mpr ⟨empty_supported, fun π _ => NomSepAlg.smul_emp π,
    fun _ _ => rfl, Finset.empty_subset _, Finset.empty_subset _⟩

theorem rest_supported : Supports (↑D : Set ℕ) rest :=
  LzSt.supports_iff.mpr ⟨empty_supported, fun π _ => NomSepAlg.smul_emp π, base_supported,
    Finset.empty_subset _, Finset.empty_subset _, by simp [rest, LzSt.start], subset_rfl,
    fun π _ => NomSepAlg.smul_emp π⟩

theorem base_part (k : ℕ) : (liberal k).part base = emp :=
  stripTok_empty _

theorem rest_part : rest.shown = emp := by
  change SC.Pool.markHeld (∅ \ ∅) (SC.Pool.stripTok ∅ (emp : Resource)) = emp
  rw [Finset.empty_sdiff, markHeld_empty, stripTok_empty]

theorem empty_fits : FitsAt sem empty emp emp := by
  refine ⟨?_, ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩,
    ⟨fun _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩,
    Finset.disjoint_empty_right _⟩
  refine V35c1ddb8.BigJoin.of_all_emp ?_
  intro i hi
  simp [empty, base, LibSt.start, Cfg.slots, Tbl.nil] at hi
  rcases hi with rfl | rfl <;> rfl

theorem permission (k : ℕ) {N : Finset ℕ} (card : N.card = k) :
    (historical k).move (.inl rest) ∅ N .quiet true (.inl rest) := by
  have per : (liberal k).move base ∅ N .quiet true base :=
    .inr ⟨.env ⟨rfl, card, rfl, rfl⟩ (fun _ e => nomatch e) rfl empty_fits.prod, rfl, rfl⟩
  refine ⟨.inr (.inr ⟨.quiet, .quiet, ?_, rfl, rfl, rfl, rfl, ?_, rfl⟩),
    Finset.disjoint_empty_right _, Finset.disjoint_empty_right _⟩
  · refine .env per (fun _ e => nomatch e) rfl ?_
    change BigJoin (empty.part ((liberal k).part base)) empty.slots emp
    rw [base_part]
    exact empty_fits.prod
  · simp [MvLbl.names]

-- An empty made set permits repetition even if the known domain grows.
theorem repeat_quiet {E : Pool.Env ℕ (Heap ℕ) (Std.Fml ℕ) Unit} {q : E.Q}
    {σ : Config} {N : Finset ℕ} (fit : Fits sem σ (E.part q))
    (per : E.move q ∅ N .quiet true q) : (sys M sem E).Inf (D, σ, q) := by
  obtain ⟨z, hz⟩ := fit
  refine ⟨fun s => ∃ d, s = (d, σ, q), ⟨D, rfl⟩, ?_⟩
  rintro _ ⟨d, rfl⟩
  exact ⟨_, _, .refl _, EMove.mk hz per (.quiet rfl) ⟨_, hz⟩ (Finset.disjoint_empty_left _),
    _, rfl⟩

end SSA.StandardLazyBack.Proofs.Quiet
