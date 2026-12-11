module

public import Silmaril.Proofs.Calculi.ForspITree.Normalize

/-! # Relational adequacy for finite paths, returns and unanswered requests -/

public section
namespace Silmaril.Calculi.ForspITree.Proofs
open Forsp Elgot
open ForspTyped.Partial (result)

variable {S D P W : Type} [DecidableEq S] {g : Rules S W} {spec : PrimSpec S D P W}
variable {c : ListConfig S D P W} {r : ListResult S D P W} {t : Tree S D P W}
variable {v : Outcome S D P W} {n : Nat}

private theorem stepReaches (hs : Step g spec c r) :
    Reaches spec (denote g c) (residual g r) := by
  rcases layer g c with ⟨u, h⟩ | ⟨p, k, h⟩
  · rw [h.tree, (h.2 spec _).mp hs]
  · obtain ⟨a, ha, rfl⟩ := (h.2 spec _).mp hs
    rw [h.tree]
    exact .single (respondsVis.mpr ⟨a, ha, rfl⟩)

theorem runsReach (h : Runs g spec n c r) : Reaches spec (denote g c) (residual g r) := by
  induction h with
  | zero => exact .refl
  | done h | error h => exact stepReaches h
  | step h _ ih => exact (stepReaches h).trans ih

private theorem reachesResponse (h : Responds spec (denote g c) t) :
    ∃ n r, Runs g spec n c r ∧ residual g r = t := by
  have hv : denote g c ≠ ITree.diverge := by
    obtain ⟨_, _, _, _, he, _⟩ := h
    rw [he]
    exact ITree.vis_ne_diverge _ _
  obtain ⟨d, path, ready⟩ := front hv
  rw [path.tree] at h
  rcases ready with ⟨v, hv⟩ | ⟨p, k, hk⟩
  · rw [hv.tree, residualResult] at h
    exact (noRespondRet h).elim
  · rw [hk.tree, respondsVis] at h
    obtain ⟨a, ha, he⟩ := h
    obtain ⟨n, hn⟩ := path.runs spec
    exact ⟨_, _, hn.append ((hk.2 spec _).mpr ⟨a, ha, rfl⟩).single, he⟩

theorem pathIff :
    Reaches spec (denote g c) t ↔ ∃ n r, Runs g spec n c r ∧ residual g r = t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .more c, .zero, rfl⟩
    | tail _ hs ih =>
      obtain ⟨n, r, hr, rfl⟩ := ih
      cases r with
      | done | error => exact (noRespondRet hs).elim
      | more d =>
        obtain ⟨i, r, hi, he⟩ := reachesResponse hs
        exact ⟨n + i, r, hr.append hi, he⟩
  · rintro ⟨n, r, hr, rfl⟩
    exact runsReach hr

private theorem finalPrefix (he : denote g c = ITree.ret v) :
    ∃ n, Runs g spec n c (result v) := by
  obtain ⟨d, path, ready⟩ := front (he ▸ ITree.ret_ne_diverge v)
  rw [path.tree] at he
  rcases ready with ⟨w, hw⟩ | ⟨p, k, hk⟩
  · rw [hw.tree, residualResult, ITree.ret_inj] at he
    obtain ⟨n, hn⟩ := path.runs spec
    exact ⟨n + 1, hn.append ((hw.2 spec _).mpr (congrArg result he)).single⟩
  · rw [hk.tree] at he
    exact (ITree.ret_ne_vis _ _ _ he.symm).elim

theorem returnsIff : Returns spec (denote g c) v ↔ ∃ n, Runs g spec n c (result v) := by
  constructor
  · intro h
    obtain ⟨n, r, hr, he⟩ := pathIff.mp h
    cases r with
    | done | error => cases ITree.ret_inj.mp he; exact ⟨n, hr⟩
    | more d =>
      obtain ⟨i, hi⟩ := finalPrefix (spec := spec) he
      exact ⟨n + i, hr.append hi⟩
  · rintro ⟨n, hr⟩
    exact pathIff.mpr ⟨n, _, hr, residualResult g v⟩

theorem stuckIff : Blocked spec (body g c) ↔ Stuck g spec c := by
  rcases layer g c with ⟨r, hr⟩ | ⟨p, k, hk⟩
  · constructor
    · rintro ⟨_, _, _, he, _⟩
      exact (ITree.ret_ne_vis _ _ _ (hr.1.symm.trans he)).elim
    · intro h
      exact (h ⟨r, (hr.2 spec _).mpr rfl⟩).elim
  · constructor
    · rintro ⟨q, s, l, he, hn⟩ ⟨r, hs⟩
      obtain ⟨rfl, rfl, _⟩ := sameRequest (hk.1.symm.trans he)
      obtain ⟨a, ha, _⟩ := (hk.2 spec _).mp hs
      exact hn ⟨a, ha⟩
    · intro h
      refine ⟨_, _, _, hk.1, ?_⟩
      rintro ⟨a, ha⟩
      exact h ⟨_, (hk.2 spec _).mpr ⟨a, ha, rfl⟩⟩

private theorem blockedPrefix (h : Blocked spec (denote g c)) :
    ∃ d, Silent g c d ∧ Stuck g spec d := by
  obtain ⟨p, s, k, he, hn⟩ := h
  obtain ⟨d, path, ready⟩ := front (he ▸ ITree.vis_ne_diverge _ _)
  rw [path.tree] at he
  rcases ready with ⟨v, hv⟩ | ⟨q, l, hl⟩
  · rw [hv.tree, residualResult] at he
    exact (ITree.ret_ne_vis _ _ _ he).elim
  · rw [hl.tree] at he
    obtain ⟨rfl, rfl, _⟩ := sameRequest he
    refine ⟨d, path, ?_⟩
    rintro ⟨r, hr⟩
    obtain ⟨a, ha, _⟩ := (hl.2 spec _).mp hr
    exact hn ⟨a, ha⟩

theorem stuckBlocked (h : Stuck g spec c) : Blocked spec (denote g c) := by
  rcases layer g c with ⟨r, hr⟩ | ⟨p, k, hk⟩
  · exact (h ⟨r, (hr.2 spec _).mpr rfl⟩).elim
  · refine ⟨p, c.store, _, hk.tree, ?_⟩
    rintro ⟨a, ha⟩
    exact h ⟨k a, (hk.2 spec _).mpr ⟨a, ha, rfl⟩⟩

theorem blockIff :
    MayBlock spec (denote g c) ↔ ∃ n d, Runs g spec n c (.more d) ∧ Stuck g spec d := by
  constructor
  · rintro ⟨t, ht, hb⟩
    obtain ⟨n, r, hr, rfl⟩ := pathIff.mp ht
    cases r with
    | done | error =>
      obtain ⟨_, _, _, he, _⟩ := hb
      exact (ITree.ret_ne_vis _ _ _ he).elim
    | more d =>
      obtain ⟨e, path, he⟩ := blockedPrefix hb
      obtain ⟨i, hi⟩ := path.runs spec
      exact ⟨n + i, e, hr.append hi, he⟩
  · rintro ⟨n, d, hr, hb⟩
    exact ⟨denote g d, runsReach hr, stuckBlocked hb⟩

end Silmaril.Calculi.ForspITree.Proofs
