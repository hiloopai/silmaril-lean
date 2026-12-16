module

public import Silmaril.Proofs.SSA.RARelease.Sequence.Steps

/-! The nominal observations are exactly finite numeric evaluations. -/

@[expose] public section

namespace SSA.RARelease.Sequence.Proofs

open RARelease.Proofs Nom Machine RADKL

variable {n : ℕ} {V X : Type} [Nominal ℕ V] {h l : RA.WStore ℕ V}
  {p q : Prog n V X} {x : X}

/-- Operational form of the pinned execution. -/
def Numeric : Prog n V X → RA.WStore ℕ V → X → RA.WStore ℕ V → Prop
  | .ret r, h, x, l => r = x ∧ h = l
  | .get i f, h, x, l => ∃ v k, Acquires i h v k ∧ Numeric (f v) k x l
  | .put i v p, h, x, l => ∃ M k, Adds h ⟨i, v, M⟩ k ∧ Numeric p k x l

theorem persists {e : Event n V} (r : Numeric p h x l) (hit : Has h e) : Has l e := by
  induction p generalizing h with
  | ret => exact r.2 ▸ hit
  | get i f ih =>
    obtain ⟨v, k, rd, tail⟩ := r
    apply ih v tail
    unfold Has
    rw [(read_keeps rd).2 _ (ne_of_lt e.loc.isLt)]
    exact hit
  | put i v p ih =>
    obtain ⟨_, _, wr, tail⟩ := r
    exact ih tail ((has_add wr).mpr (.inl hit))

variable [Nominal ℕ X]

theorem safety (p : Prog n V X) (pre : Owns n h) :
    ¬ (raW ℕ V).Faults p.tree h ∧ ¬ (raW ℕ V).Diverges p.tree h := by
  induction p generalizing h with
  | ret => exact ⟨(raW ℕ V).not_faults_ret, (raW ℕ V).not_diverges_ret⟩
  | get i f ih =>
    constructor
    · intro err
      rcases faults_node err with bad | ⟨_, _, _, st, tail⟩
      · obtain ⟨_, rd⟩ := pre.1
        obtain ⟨_, hist⟩ := pre.2 i
        exact sub_step_ne_none.mpr (RA.read_ne_none_of_wf h.wf rd hist) bad
      obtain ⟨_, v, rfl, rd⟩ := get_inv st
      exact (ih v (keeps_read pre rd)).1 tail
    · intro dv
      obtain ⟨_, _, _, st, tail⟩ := diverges_node dv
      obtain ⟨_, v, rfl, rd⟩ := get_inv st
      exact (ih v (keeps_read pre rd)).2 tail
  | put i v p ih =>
    constructor
    · intro err
      rcases faults_node err with bad | ⟨_, _, _, st, tail⟩
      · obtain ⟨U, key⟩ := pre.1
        obtain ⟨H, hist⟩ := pre.2 i
        exact sub_step_ne_none.mpr (RA.write_ne_none_iff.mpr ⟨U, H, key, hist⟩) bad
      obtain ⟨_, rfl, _, w⟩ := put_inv st
      exact (ih (keeps pre w)).1 tail
    · intro dv
      obtain ⟨_, _, _, st, tail⟩ := diverges_node dv
      obtain ⟨_, rfl, _, w⟩ := put_inv st
      exact (ih (keeps pre w)).2 tail

theorem unpack {B} (exit : (raW ℕ V).Exits p.tree h B x l) : B = ∅ ∧ Numeric p h x l := by
  induction p generalizing B h with
  | ret =>
    obtain ⟨rfl, rfl, rfl⟩ := (raW ℕ V).exits_ret_iff.mp exit
    exact ⟨rfl, rfl, rfl⟩
  | get i f ih =>
    obtain ⟨_, _, _, _, st, rest, rfl⟩ := exits_node exit
    obtain ⟨rfl, v, rfl, rd⟩ := get_inv st
    obtain ⟨rfl, tail⟩ := ih v rest
    exact ⟨Finset.empty_union _, v, _, rd, tail⟩
  | put i v p ih =>
    obtain ⟨_, _, _, _, st, rest, rfl⟩ := exits_node exit
    obtain ⟨rfl, rfl, M, wr⟩ := put_inv st
    obtain ⟨rfl, tail⟩ := ih rest
    exact ⟨Finset.empty_union _, M, _, wr, tail⟩

variable [Finite V]

theorem pack (r : Numeric p h x l) : (raW ℕ V).Exits p.tree h ∅ x l := by
  induction p generalizing h with
  | ret => obtain ⟨rfl, rfl⟩ := r; exact .ret ..
  | get i f ih =>
    obtain ⟨v, _, rd, tail⟩ := r
    exact Exits.step_empty (get_step rd f) (ih v tail)
  | put i v p ih =>
    obtain ⟨_, _, wr, tail⟩ := r
    exact Exits.step_empty (put_step wr p) (ih tail)

theorem at_iff (pre : Owns n h) :
    (raW ℕ V).RefAt p.tree q.tree h ↔ ∀ x l, Numeric p h x l → Numeric q h x l := by
  constructor
  · intro ref x l run
    obtain ⟨_, _, _, ex, eq⟩ := (ref.resolve_left (safety q pre).1).2.1 _ ⟨∅, x, l, pack run, rfl⟩
    obtain ⟨rfl, r⟩ := unpack ex
    cases (Res.eq_of_mk_eq_mk_empty eq).1
    exact r
  · intro sim
    refine .inr ⟨(safety p pre).1, ?_, fun dv => ((safety p pre).2 dv).elim⟩
    rintro _ ⟨_, x, l, ex, rfl⟩
    obtain ⟨rfl, run⟩ := unpack ex
    exact ⟨∅, x, l, pack (sim x l run), rfl⟩

theorem read_iff {c μ a} (rep : Represents (n := n) c μ a h) {i : Fin n} {v : V} :
    Acquires i h v l ↔ ∃ b, Eval μ (.load i) a b v ∧ Represents c μ b l ∧ Unchanged n h l := by
  constructor
  · intro r
    have run : Numeric (.get i Prog.ret) h v l := ⟨_, _, r, rfl, rfl⟩
    exact ((RADKL.exits_iff (p := .load i) rep).mp (pack run)).2
  · intro hit
    have ex : (raW ℕ V).Exits (Prog.get i Prog.ret).tree h ∅ v l :=
      (RADKL.exits_iff (p := .load i) rep).mpr ⟨rfl, hit⟩
    obtain ⟨_, _, rd, rfl, rfl⟩ := (unpack ex).2
    exact rd

end SSA.RARelease.Sequence.Proofs
