module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.SSA.StageOccupied.Frame.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyS4Inv.Defs

/-! Independent extension of Neel Krishnaswami's *ssa-v2* §4.15, clause (I4).
    A raw chain consults the tokens and the table. To replay it with
    a different heap, that heap must join with the heaps in the table. -/

public section
universe u
namespace SSA.Pool.StageOccupied.Proofs
open Nom SepAlg
open SSA.Vcf4d4394.SC.Pool (RawChain slotOwn)
open SSA.V79f482db.SC.Pool (IsTake)
open SSA.Ve2a996fe.SC.Pool (LzSt)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {σ σ₁ : Cfg 𝔸 S W Fml X} {g g₁ : Part 𝔸 W Fml}

private theorem extract {i : Slot 𝔸} {h : W} {r : Part 𝔸 W Fml}
    (src : Compatible σ h) (hi : i ∈ stock σ) (hr : σ.part emp i = r)
    (slots : stock σ₁ = (stock σ).erase i ∨ stock σ₁ = stock σ)
    (part : σ₁.part emp = Function.update (σ.part emp) i emp) :
    ∃ h₁, Join h r.1 h₁ ∧ Compatible σ₁ h₁ := by
  obtain ⟨u, w, bj, all⟩ := src
  obtain ⟨f, rest, each⟩ := bj.take hi
  change Join (σ.part emp i).1 f u at each
  rw [hr] at each
  obtain ⟨h₁, got, left⟩ := join_assoc' all each
  refine ⟨h₁, got, f, w, ?_, left⟩
  have same : BigJoin (fun i => (σ₁.part emp i).1) ((stock σ).erase i) f := by
    refine rest.congr fun j hj => ?_
    rw [part, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rcases slots with removed | held
  · rwa [removed]
  · rw [held, ← Finset.insert_erase hi]
    apply BigJoin.insert (Finset.notMem_erase _ _) same
    rw [part, Function.update_self]
    exact join_comm (join_emp f)

private theorem fromLock {ℓ : 𝔸} {φ : Fml} {r : Part 𝔸 W Fml} {h : W}
    (hc : Compatible σ h) (v : σ.lk.val ℓ = some (φ, .free r))
    (dst : σ₁ = σ.withTbl (σ.toTbl.lkDel ℓ) ∨ σ₁ = σ.withTbl (σ.toTbl.lkIns ℓ (φ, .held))) :
    ∃ h₁, Join h r.1 h₁ ∧ Compatible σ₁ h₁ := by
  have mem := Cfg.lock_mem_slots.mpr (FMap.mem_dom_of_eq_some v)
  apply extract (i := .lock ℓ) hc (Finset.mem_filter.mpr ⟨mem, rfl⟩) (Cfg.part_lock_of v)
  · rcases dst with rfl|rfl
    · left; unfold stock; rw [Cfg.slots_lkDel, Finset.filter_erase]
    · right; unfold stock; rw [Cfg.slots_lkIns, Finset.insert_eq_of_mem mem]
  · rcases dst with rfl|rfl
    · exact Cfg.part_lkDel σ emp ℓ
    · exact Cfg.part_lkIns σ emp ℓ (φ, .held)

private theorem fromThread {t : 𝔸} {φ : Fml} {r : Part 𝔸 W Fml} {h : W}
    (hc : Compatible σ h) (v : σ.th.val t = some (φ, .stopped r)) :
    ∃ h₁, Join h r.1 h₁ ∧ Compatible (σ.withTbl (σ.toTbl.thDel t)) h₁ := by
  have mem := Cfg.ent_mem_slots.mpr (FMap.mem_dom_of_eq_some v)
  apply extract (i := .ent t) hc (Finset.mem_filter.mpr ⟨mem, rfl⟩) (Cfg.part_ent_of v)
  · left; unfold stock; rw [Cfg.slots_thDel, Finset.filter_erase]
  · exact Cfg.part_thDel σ emp t

theorem retake {l : MvLbl 𝔸 W Fml X} {h : W}
    (take : IsTake l) (edge : Move sem σ g l σ₁ g₁) (hc : Compatible σ h) :
    ∃ h₁, Move sem σ (h, g.2) l σ₁ (h₁, g₁.2) ∧ Compatible σ₁ h₁ := by
  cases edge with
  | quiet _ | cont _ _ _ => cases take
  | node act fresh =>
    cases act with
    | fork | stop | gone => cases take
    | node plain node =>
      cases node with
      | fork | stop | detach | newlock | release => cases take
      | @join p₀ _ a Q r tok val got =>
        obtain ⟨h₁, j, c⟩ := fromThread hc val
        exact ⟨h₁, .node (.node plain (.join (p₀ := (h, p₀.2)) a Q r
          ⟨join_emp h, tok.2⟩ val ⟨j, got.2⟩)) fresh, c⟩
      | @destroy p₀ _ k R r tok val got =>
        obtain ⟨h₁, j, c⟩ := fromLock hc val (.inl rfl)
        exact ⟨h₁, .node (.node plain (.destroy (p₀ := (h, p₀.2)) k R r
          ⟨join_emp h, tok.2⟩ val ⟨j, got.2⟩)) fresh, c⟩
      | @acquire p₀ p₁ _ k cl r openCell tok val held got =>
        obtain ⟨h₁, j, c⟩ := fromLock hc val (.inr rfl)
        exact ⟨h₁, .node (.node plain (.acquire (p₀ := (h, p₀.2)) (p₁ := (h, p₁.2)) k cl r
          openCell ⟨join_emp h, tok.2⟩ val ⟨join_emp h, held.2⟩ ⟨j, got.2⟩)) fresh, c⟩

/-- Replay all takes on the same tables with the same token components. -/
theorem replay {h : W} (steps : RawChain sem σ g σ₁ g₁) (hc : Compatible σ h) :
    ∃ h₁, RawChain sem σ (h, g.2) σ₁ (h₁, g₁.2) ∧ Compatible σ₁ h₁ := by
  induction steps generalizing h with
  | nil => exact ⟨h, .nil, hc⟩
  | cons take edge _ ih =>
    obtain ⟨u, m, cu⟩ := retake take edge hc
    obtain ⟨v, t, cv⟩ := ih cu
    exact ⟨v, .cons take m t, cv⟩

end SSA.Pool.StageOccupied.Proofs
