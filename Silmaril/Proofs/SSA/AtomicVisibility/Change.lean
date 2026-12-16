module

public import Silmaril.SSA.AtomicVisibility.Defs

public section

namespace SSA.AtomicVisibility.Proofs

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

variable {p q w fl : APart A Fam Fml} {l k : A} {U V : RA.View A}
  {r : Reserve A Fam Fml} {h : Hist A}

theorem share_join (j : Join p q w) (l : A) :
    w.1.2.val l ≠ none ↔ p.1.2.val l ≠ none ∨ q.1.2.val l ≠ none := by
  rw [ne_eq, (j.1.2 l).eq_none_iff, not_and_or]

theorem share_token {c : ACell Fam} (j : Join q (acell Fml l c) p) :
    p.1.2.val l ≠ none :=
  (share_join j l).2 (.inr (by simp [acell]))

private theorem hist_eq (j : Join (hpt Fam Fml l h) q fl) {h' : Hist A}
    (e : fl.1.1.val l = some ⟨h'⟩) : h' = h :=
  congrArg Excl.val (Option.some.inj (e.symm.trans (hpt_sub ⟨_, join_comm j⟩)))

private theorem deposited {s : Finset A} (hl : l ∈ s)
    (j : Join (hpt Fam Fml l h) q fl) (share : q.1.2.val k ≠ none) (le : U ≤ h.lastVw) :
    (Reserve.mk s (Function.update r.part l fl)).Bears k U := by
  refine ⟨l, h, ⟨hl, ?_⟩, ?_, le⟩
  · simp only [Function.update_self]
    exact hpt_sub ⟨_, join_comm j⟩
  · simp only [Function.update_self]
    exact (share_join j k).2 (.inr share)

private theorem from_deposit (j : Join (hpt Fam Fml l h) q fl) (share : fl.1.2.val k ≠ none) :
    q.1.2.val k ≠ none :=
  ((share_join j k).1 share).resolve_left (by simp [hpt])

private theorem other_deposit {s : Finset A} {a : A} (ha : a ∈ s) (ne : a ≠ l)
    (e : r.Has a h) (b : Bears (r.part a) h.lastVw k U) :
    (Reserve.mk s (Function.update r.part l fl)).Bears k U := by
  refine ⟨a, h, ⟨ha, ?_⟩, ?_⟩ <;> simp only [Function.update_of_ne ne]
  · exact e.2
  · exact b

variable {p' : APart A Fam Fml} {r' : Reserve A Fam Fml} {V' : RA.View A}

/-- Both recipients of an update have the new view. It suffices to follow
one nonzero piece of a share, even if the new deposit keeps all of it. -/
private theorem redistribute {q' : APart A Fam Fml} {v : Val A}
    (hl : l ∈ r.locs) (give : Join q' p' w)
    (dep : Join (hpt Fam Fml l (h.add (h.lastTs + 1) (Nat.succ_pos _) (v, V'))) q' fl)
    (share : w.1.2.val k ≠ none) (le : U ≤ V') :
    Bears p' V' k U ∨ (Reserve.mk r.locs (Function.update r.part l fl)).Bears k U := by
  rcases (share_join give k).1 share with a | b
  · exact .inr (deposited hl dep a (by rw [Hist.lastVw_add _ _ _ (Nat.lt_succ_self _)]; exact le))
  · exact .inl ⟨b, le⟩

/-- Route an old witness, including a witness for *another* location that
had been deposited inside the location being changed. -/
theorem route (ch : Change r p V r' p' V') (grow : V ≤ V') (hk : k ∈ r'.locs)
    (b : Bears p V k U ∨ r.Bears k U) : Bears p' V' k U ∨ r'.Bears k U := by
  cases ch with
  | @alloc l Q t ht v ρ rest _ fl fresh split token dep =>
    rcases b with ⟨share, le⟩ | ⟨a, h, e, old⟩
    · rcases (share_join split k).1 share with s | s
      · exact .inr (deposited (Finset.mem_insert_self ..) dep s
          (by rw [Hist.lastVw_one]; exact le.trans grow))
      · exact .inl ⟨(share_join token k).2 (.inl s), le.trans grow⟩
    · exact .inr (other_deposit (Finset.mem_insert_of_mem e.1)
        (fun eq => fresh (eq ▸ e.1)) e old)
  | @update l h v ρ total ρ' _ fl live _ old take give dep =>
    rcases b with ⟨share, le⟩ | ⟨a, h', e, share, le⟩
    · exact redistribute live give dep ((share_join take k).2 (.inl share)) (le.trans grow)
    · by_cases eq : a = l
      · subst a
        obtain rfl := hist_eq old e.2
        exact redistribute live give dep ((share_join take k).2 (.inr (from_deposit old share)))
          ((le.trans (RA.View.le_sup_right V _)).trans (RA.View.le_sup_left _ _))
      · exact .inr (other_deposit e.1 eq e ⟨share, le⟩)
  | @retire l h ρ rest Q t total _ _ h' live old token take priv acquire =>
    have ne : k ≠ l := (Finset.mem_erase.1 hk).1
    rcases b with ⟨share, le⟩ | ⟨a, ha, e, share, le⟩
    · have s := ((share_join token k).1 share).resolve_right (by simp [acell, ne])
      exact .inl ⟨(share_join priv k).2 (.inl ((share_join take k).2 (.inl s))), le.trans grow⟩
    · by_cases eq : a = l
      · subst a
        obtain rfl := hist_eq old e.2
        exact .inl ⟨(share_join priv k).2 (.inl
          ((share_join take k).2 (.inr (from_deposit old share)))), le.trans acquire⟩
      · exact .inr ⟨a, ha, ⟨Finset.mem_erase.2 ⟨eq, e.1⟩, e.2⟩, share, le⟩

/-- A surviving message was already present or has just been published. -/
theorem messages (ch : Change r p V r' p' V') {t : ℕ} {e : Val A × RA.View A}
    (at' : r'.Has k h) (msg : h.msg t = some e) :
    (∃ h₀, r.Has k h₀ ∧ h₀.msg t = some e) ∨
      (t ≤ e.2.ts k ∧ (Bears p' V' k e.2 ∨ r'.Bears k e.2)) := by
  obtain ⟨hk, hh⟩ := at'
  cases ch with
  | @alloc l Q n hn v ρ rest _ fl fresh split token dep =>
    by_cases eq : k = l
    · subst k
      simp only [Function.update_self] at hh
      obtain rfl := hist_eq dep hh
      obtain rfl := Hist.one_msg_ne hn _ (by rw [msg]; exact Option.some_ne_none _)
      rw [Hist.one_msg_self] at msg
      obtain rfl := Option.some.inj msg
      exact .inr ⟨by simp, .inl ⟨share_token token, le_rfl⟩⟩
    · simp only [Function.update_of_ne eq] at hh
      exact .inl ⟨h, ⟨(Finset.mem_insert.1 hk).resolve_left eq, hh⟩, msg⟩
  | @update l h₀ v ρ total ρ' _ fl live share old take give dep =>
    by_cases eq : k = l
    · subst k
      simp only [Function.update_self] at hh
      obtain rfl := hist_eq dep hh
      rw [Hist.add_msg] at msg
      by_cases et : t = h₀.lastTs + 1
      · rw [RA.ifp et] at msg
        obtain rfl := Option.some.inj msg
        subst t
        exact .inr ⟨by rw [casVw_ts_self]; exact le_max_right ..,
          redistribute live give dep ((share_join take l).2 (.inl share)) le_rfl⟩
      · rw [RA.ifn et] at msg
        exact .inl ⟨h₀, ⟨live, hpt_sub ⟨_, join_comm old⟩⟩, msg⟩
    · simp only [Function.update_of_ne eq] at hh
      exact .inl ⟨h, ⟨hk, hh⟩, msg⟩
  | retire =>
    exact .inl ⟨h, ⟨(Finset.mem_erase.1 hk).2, hh⟩, msg⟩

end SSA.AtomicVisibility.Proofs
