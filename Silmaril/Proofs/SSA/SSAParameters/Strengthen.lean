module

public import Silmaril.SSA.SSAParameters.Strengthen.Defs
import Silmaril.SSA.Krishnaswami.Ord.RegRen.Thms
import Silmaril.SSA.Krishnaswami.Lex.Back.Thms

/-! Extend Krishnaswami's two partial-inverse arguments to both region contexts. -/

public section

namespace SSA.Parameters.Proofs

variable {S : Sig} {Γ Δ K L N : Ctx S} {A : S.Ty}

theorem gather_iff (f : ∀ ⦃A⦄, Var N A → Option (Rgn S (A :: Γ) K))
    (W : Rgn.LSubst S Γ N K) :
    gather N f = some W ↔ ∀ ⦃A⦄ (x : Var N A), f x = some (W x) := by
  induction N with
  | nil =>
    constructor
    · intro _ _ x; nomatch x
    · intro _; unfold gather; congr 1; funext A x; nomatch x
  | cons B N ih =>
    simp only [gather, Option.bind_eq_some_iff, Option.map_eq_some_iff]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩ A x
      cases x with
      | z => exact ha
      | s y => exact (ih _ b).mp hb y
    · intro h
      refine ⟨W .z, h .z, fun _ x => W (.s x), (ih _ _).mpr (fun _ x => h (.s x)), ?_⟩
      funext A x
      cases x <;> rfl

private theorem inv_under (N : Ctx S) {κ : Ren K L} {μ : PRen L K} (h : PRen.Inv κ μ) :
    PRen.Inv (Ren.appLift N κ) (underLabels N μ) := by
  induction N with
  | nil => exact h
  | cons _ _ ih => exact ih.lift

private theorem sec_under (N : Ctx S) {κ : Ren K L} {μ : PRen L K} (h : PRen.Sec μ κ) :
    PRen.Sec (underLabels N μ) (Ren.appLift N κ) := by
  induction N with
  | nil => exact h
  | cons _ _ ih => exact ih.lift

theorem pull_ren (r : Rgn S Γ K) (ρ : Ren Γ Δ) (κ : Ren K L) (σ : PRen Δ Γ) (μ : PRen L K)
    (hv : PRen.Inv ρ σ) (hl : PRen.Inv κ μ) :
    pull ((r.ren ρ).lren κ) σ μ = some r := by
  induction r generalizing Δ L with
  | br x a => simp [Rgn.ren, Rgn.lren, pull, hl x, a.pren_ren _ _ hv]
  | let_ a _ ih =>
    simp [Rgn.ren, Rgn.lren, pull, a.pren_ren _ _ hv, ih _ _ _ _ hv.lift hl]
  | letpair a _ ih =>
    simp [Rgn.ren, Rgn.lren, pull, a.pren_ren _ _ hv, ih _ _ _ _ hv.lift.lift hl]
  | case a _ _ ih it =>
    simp [Rgn.ren, Rgn.lren, pull, a.pren_ren _ _ hv, ih _ _ _ _ hv.lift hl, it _ _ _ _ hv.lift hl]
  | wh N r W ih iw =>
    have hh := inv_under N hl
    simp only [Rgn.ren, Rgn.lren, pull, ih _ _ _ _ hv hh, Option.bind_some, Option.map_eq_some_iff]
    exact ⟨W, (gather_iff _ _).mpr (fun _ x => iw x _ _ _ _ hv.lift hh), rfl⟩

theorem ren_of_pull (r : Rgn S Δ L) (ρ : Ren Γ Δ) (κ : Ren K L) (σ : PRen Δ Γ) (μ : PRen L K)
    (hv : PRen.Sec σ ρ) (hl : PRen.Sec μ κ) (t : Rgn S Γ K) (h : pull r σ μ = some t) :
    (t.ren ρ).lren κ = r := by
  induction r generalizing Γ K <;>
    simp only [pull, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  case br x a =>
    obtain ⟨y, hy, v, ha, rfl⟩ := h
    simp only [Rgn.ren, Rgn.lren, hl _ _ hy, a.ren_of_pren _ _ hv _ ha]
  case let_ a _ ih =>
    obtain ⟨v, ha, s, hs, rfl⟩ := h
    simp only [Rgn.ren, Rgn.lren, a.ren_of_pren _ _ hv _ ha, ih _ _ _ _ hv.lift hl _ hs]
  case letpair a _ ih =>
    obtain ⟨v, ha, s, hs, rfl⟩ := h
    simp only [Rgn.ren, Rgn.lren, a.ren_of_pren _ _ hv _ ha, ih _ _ _ _ hv.lift.lift hl _ hs]
  case case a _ _ ih it =>
    obtain ⟨v, ha, s, hs, u, hu, rfl⟩ := h
    simp only [Rgn.ren, Rgn.lren, a.ren_of_pren _ _ hv _ ha,
      ih _ _ _ _ hv.lift hl _ hs, it _ _ _ _ hv.lift hl _ hu]
  case wh N r W ih iw =>
    obtain ⟨s, hs, V, hV, rfl⟩ := h
    have hh := sec_under N hl
    simp only [Rgn.ren, Rgn.lren, ih _ _ _ _ hv hh _ hs]
    congr 1
    funext A x
    exact iw x _ _ _ _ hv.lift hh _ ((gather_iff _ _).mp hV x)

theorem drop_iff (b : Rgn S (A :: Γ) K) (r : Rgn S Γ K) :
    drop? b = some r ↔ r.ren Ren.wk = b := by
  have hi : PRen.Inv (Ren.id K) (unchanged K) := fun _ _ => rfl
  have hs : PRen.Sec (unchanged K) (Ren.id K) := fun _ _ _ h => (Option.some.inj h).symm
  constructor
  · intro h
    simpa only [Rgn.lren_id] using ren_of_pull b _ _ _ _ PRen.sec_str hs r h
  · rintro rfl
    simpa only [drop?, Rgn.lren_id] using pull_ren r _ _ _ _ (PRen.inv_wk (A := A)) hi

private theorem select_before (b : Rgn S (A :: Γ) K) : (select b).2.before = b := by
  unfold select
  split
  · rfl
  · exact (drop_iff _ _).mp ‹_›

theorem detect_before (W : Rgn.LSubst S Γ N K) : (detect N W).2.before = W := by
  induction N with
  | nil => funext A x; nomatch x
  | cons B N ih =>
    funext A x
    cases x with
    | z => exact select_before (W .z)
    | s y => exact congrFun (congrFun (ih (fun _ x => W (.s x))) A) y

theorem detect_lookup (W : Rgn.LSubst S Γ N K) (x : Var N A) :
    let v := (detect N W).2.lookup x
    ⟨v.1, v.2.2⟩ = select (W x) := by
  induction N with
  | nil => nomatch x
  | cons B N ih => cases x with
    | z => rfl
    | s y => exact ih (fun _ z => W (.s z)) y

end SSA.Parameters.Proofs
