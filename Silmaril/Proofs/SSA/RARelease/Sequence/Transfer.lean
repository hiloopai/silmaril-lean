module

public import Silmaril.Proofs.SSA.RARelease.Sequence.Clock

/-! Fix the clock of the closing snapshot before packing the initial part.
Inverting a numeric run uses persistence to choose the actual segment
of each write in the target. -/

@[expose] public section

namespace SSA.RARelease.Sequence.Proofs

open RADKL RARelease.Proofs Nom

variable {n : ℕ} {V X : Type} [Nominal ℕ V]
  {μ ρ : Mem n V} {a b w : View n} {c : Tick n} {m : Msg n V}
  {h k l : RA.WStore ℕ V} {p q : Prog n V X} {x : X}

theorem recover (sub : μ ⊆ ρ) (rep : Represents c μ a h) (post : Represents c ρ w l)
    (hit : m ∈ ρ) (add : Adds h (stamp c m) k) : Publishes μ a m := by
  have new : m ∉ μ := fun mem => new_event add ((has_iff rep).mpr ⟨m, mem, rfl⟩)
  obtain ⟨U, _, key, _, lt, _, upd, _⟩ := add
  cases key.symm.trans rep.reader
  have da := down_more sub rep.down
  have dm := post.valid.causal _ hit
  refine publish rep.valid rep.down (post.valid.segment _ hit) ?_ ?_
    (fun d hd loc => post.valid.apart d (sub hd) m hit loc (fun eq => new (eq ▸ hd)))
  · exact lt_of_not_ge fun le => lt.not_ge ((compare post.ranks dm da m.loc).mpr le)
  · funext j
    by_cases eq : j = m.loc
    · subst j; rw [Function.update_self]; rfl
    · rw [Function.update_of_ne eq]
      apply coord post.ranks dm da
      change (stamp c m).view.ts j.val = _
      rw [upd]; exact RA.View.set_ts_ne _ _ (fun e => eq (Fin.ext e))

variable [Finite V]

theorem realize_run (rep : Represents c μ a h) (r : Run p μ a ρ w x) (ord : Ranks c ρ) :
    ∃ l, Numeric p h x l ∧ Represents c ρ w l := by
  induction r generalizing h with
  | ret => exact ⟨h, ⟨rfl, rfl⟩, rep⟩
  | get rd tail ih =>
    obtain ⟨k, _, pre, same⟩ := RADKL.realize rep rd
    obtain ⟨l, run, done⟩ := ih pre ord
    exact ⟨l, ⟨_, k, (read_iff rep).mpr ⟨_, rd, pre, same⟩, run⟩, done⟩
  | put m wr tail ih =>
    obtain ⟨k, add, pre⟩ := reserve rep wr (restrict ord (growth tail))
    obtain ⟨l, run, done⟩ := ih pre ord
    exact ⟨l, ⟨_, k, add, run⟩, done⟩

theorem decode_run (rep : Represents c μ a h) (sub : μ ⊆ ρ) (post : Represents c ρ w l)
    (r : Numeric p h x l) : Run p μ a ρ w x := by
  induction p generalizing μ h a with
  | ret =>
    obtain ⟨rfl, rfl⟩ := r
    obtain ⟨rfl, rfl⟩ := endpoints sub rep post
    exact .ret
  | get i f ih =>
    obtain ⟨v, k, read, tail⟩ := r
    obtain ⟨b, rd, rb, _⟩ := (read_iff rep).mp read
    exact .get rd (ih v rb sub tail)
  | put i v p ih =>
    obtain ⟨M, k, add, tail⟩ := r
    obtain ⟨m, hit, eq⟩ := (has_iff post).mp (persists tail ((has_add add).mpr (.inr rfl)))
    rw [← eq] at add
    have wr := recover sub rep post hit add
    have sub' : extend μ m ⊆ ρ := fun _ hd => (mem_extend.mp hd).elim (· ▸ hit) (sub ·)
    have rk := after rep wr (restrict post.ranks sub') add
    have run := Run.put m wr (ih rk sub' tail)
    obtain ⟨rfl, rfl, _⟩ := Event.mk.inj eq
    exact run

variable [Nominal ℕ X]

theorem run_iff_exit (rep : Represents c μ a h) (ord : Ranks c ρ) (sub : μ ⊆ ρ) :
    Run p μ a ρ w x ↔ ∃ l, (raW ℕ V).Exits p.tree h ∅ x l ∧ Represents c ρ w l := by
  constructor
  · intro r
    obtain ⟨l, ex, post⟩ := realize_run rep r ord
    exact ⟨l, pack ex, post⟩
  · rintro ⟨l, ex, post⟩
    exact decode_run rep sub post (unpack ex).2

theorem transfer (ref : (raW ℕ V).Refines p.tree q.tree (compatible n V)) : Matches p q := by
  intro μ a ρ w x hm ha ev
  have ord := ranks_rank ρ
  obtain ⟨h, rep⟩ := represents_exists hm ha (restrict ord (growth ev))
  obtain ⟨l, run, post⟩ := realize_run rep ev ord
  have keep := ref h ⟨_, _, _, rep⟩ _ _ (SepAlg.join_emp h)
  exact decode_run rep (growth ev) post ((at_iff (owns rep)).mp keep _ _ run)

end SSA.RARelease.Sequence.Proofs
