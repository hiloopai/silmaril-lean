module

public import Silmaril.Proofs.Calculi.Forth.Denotation.Paths.Normalize

/-! # Residual trees, returned values and unanswered requests -/

public section
namespace Silmaril.Calculi.Forth.Denotation.Proofs
open Effects Elgot

variable {A N P W : Type} {rules : Rules A N P} {spec : PrimSpec A P W}
variable {c d : Config A N P W} {r : Result A N P W} {n : Nat}
variable {t : ITree.Tree (Event A P W) (Reply A W)} {v : Reply A W}

private theorem Silent.runs (h : Silent rules c d) (spec : PrimSpec A P W) :
    ∃ n, Runs rules spec n c (.inr d) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .zero⟩
  | head hd _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .step ((allows hd).mpr rfl) hn⟩

private theorem stepReaches (h : Step rules spec c r) :
    Reaches spec (tree rules c) (residual rules r) := by
  cases hd : dispatch rules c with
  | step u =>
    obtain rfl := (allows hd).mp h
    rw [tree_step hd]
    exact .refl
  | request p rest =>
    obtain ⟨a, ha, rfl⟩ := (allows hd).mp h
    exact .single ⟨p, rest.store, _, a, tree_request hd, ha, rfl⟩

private theorem runsReach (h : Runs rules spec n c r) :
    Reaches spec (tree rules c) (residual rules r) := by
  induction h with
  | zero => exact .refl
  | halt hs => exact stepReaches hs
  | step hs _ ih => exact (stepReaches hs).trans ih

private theorem responseRun (h : Responds spec (tree rules c) t) :
    ∃ n r, Runs rules spec n c r ∧ residual rules r = t := by
  obtain ⟨p, st, k, a, he, ha, rfl⟩ := h
  obtain ⟨d, rest, path, hd, rfl, rfl⟩ := requestPrefix he
  obtain ⟨n, hn⟩ := path.runs spec
  have hs : Step rules spec d (resume rest a) := (allows hd).mpr ⟨a, ha, rfl⟩
  exact ⟨n + 1, _, hn.append hs.single, rfl⟩

theorem reachesIff :
    Reaches spec (tree rules c) t ↔ ∃ n r, Runs rules spec n c r ∧ residual rules r = t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .inr c, .zero, rfl⟩
    | tail _ hs ih =>
      obtain ⟨n, r, hn, rfl⟩ := ih
      cases r with
      | inl v => exact (noResponse hs).elim
      | inr d =>
        obtain ⟨m, r, hm, he⟩ := responseRun hs
        exact ⟨n + m, r, hn.append hm, he⟩
  · rintro ⟨_, _, h, rfl⟩
    exact runsReach h

private theorem returnRun (he : tree rules c = ITree.ret v) : Exec rules spec c v := by
  obtain ⟨d, path, hv⟩ := front (he ▸ ITree.ret_ne_diverge v)
  rw [path.tree] at he
  rcases hv with ⟨w, hd⟩ | ⟨p, rest, hd⟩
  · obtain rfl := ITree.ret_inj.mp ((tree_step hd).symm.trans he)
    obtain ⟨n, hn⟩ := path.runs spec
    exact ⟨n + 1, hn.append (.halt ((allows hd).mpr rfl))⟩
  · exact (ITree.ret_ne_vis _ _ _ (he.symm.trans (tree_request hd))).elim

theorem returnsIff : Returns spec (tree rules c) v ↔ Exec rules spec c v := by
  constructor
  · intro h
    obtain ⟨n, r, hn, he⟩ := reachesIff.mp h
    cases r with
    | inl w => cases ITree.ret_inj.mp he; exact ⟨n, hn⟩
    | inr d =>
      obtain ⟨m, hm⟩ := returnRun (spec := spec) he
      exact ⟨n + m, hn.append hm⟩
  · rintro ⟨_, h⟩
    exact runsReach h

theorem blockIff :
    MayBlock spec (tree rules c) ↔ ∃ n d, Runs rules spec n c (.inr d) ∧ Stuck rules spec d := by
  constructor
  · rintro ⟨t, ht, p, st, k, he, hb⟩
    obtain ⟨n, r, hn, rfl⟩ := reachesIff.mp ht
    cases r with
    | inl v => exact (ITree.ret_ne_vis _ _ _ he).elim
    | inr d =>
      obtain ⟨e, rest, path, hd, rfl, _⟩ := requestPrefix he
      obtain ⟨m, hm⟩ := path.runs spec
      exact ⟨n + m, e, hn.append hm, stuck_iff.mpr ⟨p, rest, hd, not_exists.mp hb⟩⟩
  · rintro ⟨n, d, hn, hb⟩
    obtain ⟨p, rest, hd, hb⟩ := stuck_iff.mp hb
    exact ⟨tree rules d, runsReach hn, p, rest.store, _, tree_request hd, not_exists.mpr hb⟩

end Silmaril.Calculi.Forth.Denotation.Proofs
