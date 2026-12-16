module

public import Silmaril.Proofs.SSA.RADKL.Step

/-! Read-only executions never bind names, fault or diverge on a
represented store. All cells except the reader's stay fixed. -/

@[expose] public section

namespace SSA.RADKL.Proofs

open Nom Machine

theorem lower_bind {n : ℕ} {V X Y : Type} (p : Code n V X) (k : X → Code n V Y) :
    lower (p.bind k) = Tree.bind (lower p) (fun x => lower (k x)) := by
  induction p with
  | ret x => exact (Tree.ret_bind x (fun y => lower (k y))).symm
  | ask i f ih =>
    simp only [Code.bind, lower, Tree.bind_node]
    exact congrArg _ (funext ih)

variable {n : ℕ} {V X : Type} [Nominal ℕ V] [Nominal ℕ X]
  {μ : Mem n V} {a b : View n} {c : Tick n} {h l u : RA.WStore ℕ V}
  {p : Code n V X} {B : Finset ℕ} {r : X}

theorem safe (p : Code n V X) (rep : Represents c μ a h) :
    ¬ (raW ℕ V).Faults (lower p) h ∧ ¬ (raW ℕ V).Diverges (lower p) h := by
  induction p generalizing h a with
  | ret x => exact ⟨(raW ℕ V).not_faults_ret, (raW ℕ V).not_diverges_ret⟩
  | ask i k ih =>
    constructor
    · intro err
      rcases faults_node err with bad | ⟨_, _, _, st, tail⟩
      · obtain ⟨H, key, _⟩ := rep.cells i
        exact sub_step_ne_none.mpr (RA.read_ne_none_of_wf h.wf rep.reader key) bad
      obtain ⟨_, m, _, _, _, rfl, rep', _⟩ := invert rep st
      exact (ih m.val rep').1 tail
    · intro dv
      obtain ⟨_, _, _, st, tail⟩ := diverges_node dv
      obtain ⟨_, m, _, _, _, rfl, rep', _⟩ := invert rep st
      exact (ih m.val rep').2 tail

theorem decode (rep : Represents c μ a h) (run : (raW ℕ V).Exits (lower p) h B r l) :
    B = ∅ ∧ ∃ b, Eval μ p a b r ∧ Represents c μ b l ∧ Unchanged n h l := by
  induction p generalizing h a B with
  | ret x =>
    obtain ⟨rfl, rfl, rfl⟩ := (raW ℕ V).exits_ret_iff.mp run
    exact ⟨rfl, _, .ret, rep, fun _ _ => rfl⟩
  | ask i k ih =>
    obtain ⟨_, _, _, _, st, tail, rfl⟩ := exits_node run
    obtain ⟨rfl, m, hit, key, can, rfl, rep', keep⟩ := invert rep st
    obtain ⟨rfl, b, ev, done, same⟩ := ih m.val rep' tail
    exact ⟨Finset.empty_union _, b, .ask m hit key can ev, done, fun j ne => (same j ne).trans (keep j ne)⟩

theorem realize [Finite V] (rep : Represents c μ a h) (ev : Eval μ p a b r) :
    ∃ l, (raW ℕ V).Exits (lower p) h ∅ r l ∧ Represents c μ b l ∧ Unchanged n h l := by
  induction ev generalizing h with
  | ret => exact ⟨h, .ret .., rep, fun _ _ => rfl⟩
  | @ask i a k b r m hit key can _ ih =>
    obtain ⟨l, st, rep', keep⟩ := advance (k := k) rep m hit key can
    obtain ⟨u, run, done, same⟩ := ih rep'
    exact ⟨u, Exits.step_empty st run, done, fun j ne => (same j ne).trans (keep j ne)⟩

theorem equal_store (r₁ : Represents c μ b l) (r₂ : Represents c μ b u)
    (k₁ : Unchanged n h l) (k₂ : Unchanged n h u) : l = u := by
  apply Subtype.ext
  apply RA.Store.ext_val
  funext j
  by_cases eq : j = n
  · subst j; exact r₁.reader.trans r₂.reader.symm
  · exact (k₁ j eq).trans (k₂ j eq).symm

theorem equal_view (r₁ : Represents c μ a l) (r₂ : Represents c μ b l) : a = b := by
  have eq : encodeView c a = encodeView c b :=
    RA.Cell.view.inj (Option.some.inj (r₁.reader.symm.trans r₂.reader))
  exact le_antisymm ((encode_le r₁.ranks r₁.down r₂.down).mp (by simp [eq]))
    ((encode_le r₁.ranks r₂.down r₁.down).mp (by simp [eq]))

theorem exits_iff [Finite V] (rep : Represents c μ a h) :
    (raW ℕ V).Exits (lower p) h B r l ↔
      B = ∅ ∧ ∃ b, Eval μ p a b r ∧ Represents c μ b l ∧ Unchanged n h l := by
  refine ⟨decode rep, ?_⟩
  rintro ⟨rfl, b, ev, rb, keep⟩
  obtain ⟨u, run, done, same⟩ := realize rep ev
  rwa [equal_store done rb same keep] at run

theorem trace_iff_exit [Finite V] {xs : List (Mem n V)} {w : View n} (rep : Represents c μ a h) :
    denote p a (xs ++ [μ]) w r ↔ Valid a (xs ++ [μ]) w ∧
      ∃ b l, (raW ℕ V).Exits (lower p) h ∅ r l ∧ Represents c μ b l ∧ b ≤ w := by
  rw [trace_iff]
  constructor
  · rintro ⟨ht, b, ev, le⟩
    obtain ⟨l, run, rb, _⟩ := realize rep ev
    exact ⟨ht, b, l, run, rb, le⟩
  · rintro ⟨ht, b, l, run, rb, le⟩
    obtain ⟨_, d, ev, rd, _⟩ := decode rep run
    exact ⟨ht, d, ev, (equal_view rd rb).trans_le le⟩

theorem frame (rep : Represents c μ a h) (j : SepAlg.Join h l u) : Represents c μ a u := by
  refine ⟨rep.valid, rep.down, rep.ranks, RA.Store.join_val j rep.reader, fun i => ?_⟩
  obtain ⟨H, hit, data⟩ := rep.cells i
  exact ⟨H, RA.Store.join_val j hit, data⟩

end SSA.RADKL.Proofs
