module

public import Silmaril.Proofs.SSA.PoolTraces.Uniformity.Steps

/-! Without environment moves a sequence of ranked rounds would give
an infinite descent in an inductively generated tree. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Uniformity.Proofs

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

abbrev still := Env.still Unit (emp : Share)
abbrev closed := sys machine sem still

variable {s : State still} {i : ℕ} {p z : Share}

theorem rankedFix (i : ℕ) :
    Tree.dagger ranked i = issue i (.inl ()) (fun _ => Tree.dagger ranked (i + 1)) := by
  rw [Tree.dagger_fix, ranked, bindIssue]
  simp only [Tree.ret_bind, Sum.elim_inr]

private theorem advance {s : State still} (hf : FitsAt sem s.2.1 emp z)
    (h : Active s.2.1 0 (Tree.dagger ranked i) p) (he : p.1 = emp) (hd : closed.Div s) :
    ∃ (s' : State still) (pp z' : Share) (k : ℤ) (r : Rank),
      FitsAt sem s'.2.1 emp z' ∧ Active s'.2.1 0 (Tree.dagger ranked (i + 1)) pp ∧
      pp.1 = emp ∧ Join (ticket k (i, .inl r)) z.1 z'.1 ∧ closed.Div s' := by
  rw [rankedFix] at h
  obtain ⟨u, hs, hu⟩ := hd.unfold.resolve_left (h.noBot (Ne.symm (Tree.bot_ne_node _ _)))
  cases hs with
  | mk _ hs _ =>
    obtain ⟨k, v, w, _, _, hv, hj, rfl, hf'⟩ := issueInv h he hf hs
    cases v with
    | inr _ => cases hv
    | inl r =>
      have hh := h.set (park k (Tree.dagger ranked (i + 1))) (ticket k (i, .inl r), p.2)
      obtain ⟨u, hs, hd⟩ := hu.unfold.resolve_left (hh.noBot (Ne.symm (Tree.bot_ne_node _ _)))
      cases hs with
      | mk _ hs _ =>
        obtain ⟨b, pp, z', _, _, _, _, _, _, hpp, rfl, hz, eq⟩ := parkInv hh rfl hf' hs
        exact ⟨_, pp, z', k, r, hz, hh.spawn _ _, emptyParent hpp, eq.symm ▸ hj, hd⟩

private theorem descent (r : Rank) {k : ℤ} (hf : FitsAt sem s.2.1 emp z)
    (h : Active s.2.1 0 (Tree.dagger ranked (i + 1)) p) (he : p.1 = emp)
    (hr : z.1.val.val k = some ⟨(i, .inl r)⟩) : ¬ closed.Div s := by
  have wf : WellFounded Rank.child := by
    constructor
    intro x
    induction x with
    | leaf => exact ⟨_, fun _ h => h.elim⟩
    | branch f ih => exact ⟨_, fun _ ⟨j, h⟩ => h ▸ ih j⟩
  induction r using wf.induction generalizing i k s p z with
  | h r ih =>
    intro hd
    obtain ⟨s', pp, z', k', r', hf', h', he', hj, hd'⟩ := advance hf h he hd
    have hi : r'.child r := z'.1.property _ _ i _ _
      (extendsMap (join_comm hj) hr) (ticketIn hj)
    exact ih r' hi hf' h' he' (ticketIn hj) hd'

theorem rankedNoDiv :
    ¬ DivAt machine sem still {0} (Cfg.one Tbl.nil 0 (Tree.dagger ranked 0) emp none) .unit .unit := by
  rintro ⟨_, _, hr, hd⟩
  have h := Sys.Div.of_sreach (sreach_of_stuck (E := still) (F := fun _ => True)
    (fun _ _ _ _ _ _ _ hh => hh) hr trivial).1 hd
  obtain ⟨s', pp, z', k', r', hf', h', he', hj, hd'⟩ :=
    advance (fitsAt_closed (join_emp emp)) Active.one rfl h
  exact descent r' hf' h' he' (ticketIn hj) hd'

end SSA.Pool.PoolTraces.Uniformity.Proofs
