module

public import Silmaril.Proofs.SSA.RARelease.Sequence.Numeric
public import Silmaril.Proofs.SSA.RARelease.Sequence.Segments

/-! Use one clock for a whole execution, reserving slots for the local
messages. Segment starts are recovered from the specified target memory. -/

@[expose] public section

namespace SSA.RARelease.Sequence.Proofs

open RADKL RARelease.Proofs Nom

variable {n : ℕ} {V : Type} {μ ρ : Mem n V} {d m : Msg n V} {a b : View n} {c : Tick n}

theorem restrict (r : Ranks c ρ) (h : μ ⊆ ρ) : Ranks c μ :=
  fun _ x _ y => r _ (h x) _ (h y)

def stamp (c : Tick n) (m : Msg n V) : Event n V := ⟨m.loc, m.val, encodeView c m.view⟩

theorem clock_time : (stamp c m).time = c m.loc m.time := at_key m.loc

theorem occupied (ok : ValidMem ρ) (r : Ranks c ρ) (hd : d ∈ ρ) (hm : m ∈ ρ)
    (loc : d.loc = m.loc) (eq : c d.loc d.time = c m.loc m.time) : d = m :=
  uniq ok hd hm loc (le_antisymm ((r _ hd _ hm loc).mp eq.le) ((r _ hm _ hd loc.symm).mp eq.ge))

theorem coord (r : Ranks c ρ) (da : Down ρ a) (db : Down ρ b) {i : Fin n}
    (eq : (encodeView c a).ts i.val = (encodeView c b).ts i.val) : a i = b i :=
  le_antisymm ((compare r da db i).mp eq.le) ((compare r db da i).mp eq.ge)

theorem encode_update (upd : m.view = Function.update a m.loc m.time) :
    encodeView c m.view = (encodeView c a).set m.loc.val (c m.loc m.time) := by
  apply RA.View.ext_ts
  funext j
  by_cases eq : j = m.loc.val
  · subst j
    rw [RA.View.set_ts_self, at_key]
    rfl
  rw [RA.View.set_ts_ne _ _ eq]
  by_cases hj : j < n
  · have ne : (⟨j, hj⟩ : Fin n) ≠ m.loc := fun h => eq (congrArg Fin.val h)
    simp only [encodeView, dite_eq_left hj]
    rw [upd, Function.update_of_ne ne]
  · simp [encodeView, hj]

variable [Nominal ℕ V] {h k l : RA.WStore ℕ V} {e : Event n V}

theorem has_iff (rep : Represents c μ a h) : Has h e ↔ ∃ m ∈ μ, stamp c m = e := by
  obtain ⟨H, key, data⟩ := rep.cells e.loc
  constructor
  · rintro ⟨_, hk, hit⟩
    cases key.symm.trans hk
    obtain ⟨m, hm, loc, _, val, view⟩ := (data _ _ _).mp hit
    exact ⟨m, hm, by cases e; simp [stamp, loc, val, view]⟩
  · rintro ⟨m, hit, rfl⟩
    exact ⟨H, key, (data _ _ _).mpr ⟨m, hit, rfl, clock_time.symm, rfl, rfl⟩⟩

theorem endpoints (sub : μ ⊆ ρ) (pre : Represents c μ a h) (post : Represents c ρ b h) :
    μ = ρ ∧ a = b := by
  have view := RA.Cell.view.inj (Option.some.inj (pre.reader.symm.trans post.reader))
  refine ⟨le_antisymm sub ?_, funext fun i => coord post.ranks (down_more sub pre.down) post.down
    (congrArg (fun U : RA.View ℕ => U.ts i.val) view)⟩
  intro m hm
  obtain ⟨d, hd, eq⟩ := (has_iff pre).mp ((has_iff post).mpr ⟨m, hm, rfl⟩)
  have time := congrArg Event.time eq
  rw [clock_time, clock_time] at time
  exact occupied post.valid post.ranks (sub hd) hm (congrArg Event.loc eq) time ▸ hd

theorem after (rep : Represents c μ a h) (wr : Publishes μ a m) (r : Ranks c (extend μ m))
    (add : Adds h (stamp c m) k) : Represents c (extend μ m) m.view k := by
  refine ⟨wr.valid, wr.valid.causal _ in_extend, r, reader add, fun i => ?_⟩
  obtain ⟨_, H, _, hk, _, free, _, eq⟩ := add
  obtain ⟨K, key, data⟩ := rep.cells i
  rw [eq, RA.Store.put_val_ne _ _ (ne_of_lt i.isLt)]
  simp only [clock_time] at free ⊢
  simp only [stamp] at hk ⊢
  by_cases same : i = m.loc
  · subst i
    cases key.symm.trans hk
    rw [RA.Store.put_val_self]
    refine ⟨_, rfl, fun t v U => ?_⟩
    by_cases ts : t = c m.loc m.time
    · subst t
      rw [RA.Hist.add_msg_self]
      constructor
      · intro hit
        exact ⟨m, in_extend, rfl, rfl, Prod.mk.inj (Option.some.inj hit)⟩
      · rintro ⟨d, hit, loc, time, val, view⟩
        have same := occupied wr.valid r hit in_extend loc (by rwa [loc])
        subst d
        rw [val, view]
    · rw [RA.Hist.add_msg_ne _ _ ts, data]
      refine ⟨fun ⟨d, hit, rest⟩ => ⟨d, subset_extend hit, rest⟩, ?_⟩
      rintro ⟨d, hit, rest⟩
      exact ⟨d, (mem_extend.mp hit).resolve_left (fun eq => ts (eq ▸ rest.2.1.symm)), rest⟩
  · rw [RA.Store.put_val_ne _ _ (fun eq => same (Fin.ext eq))]
    refine ⟨K, key, fun t v U => ?_⟩
    rw [data]
    refine ⟨fun ⟨d, hit, rest⟩ => ⟨d, subset_extend hit, rest⟩, ?_⟩
    rintro ⟨d, hit, rest⟩
    exact ⟨d, (mem_extend.mp hit).resolve_left (fun eq => same (eq ▸ rest.1.symm)), rest⟩

theorem reserve (rep : Represents c μ a h) (wr : Publishes μ a m) (r : Ranks c (extend μ m)) :
    ∃ k, Adds h (stamp c m) k ∧ Represents c (extend μ m) m.view k := by
  obtain ⟨H, key, data⟩ := rep.cells m.loc
  have free : H.msg (c m.loc m.time) = none := by
    cases eq : H.msg (c m.loc m.time) with
    | none => rfl
    | some pair =>
      obtain ⟨d, hit, loc, time, _⟩ := (data _ _ _).mp eq
      have same := occupied wr.valid r (subset_extend hit) in_extend loc (by rwa [loc])
      exact (wr.new (same ▸ hit)).elim
  have lt : (encodeView c a).ts m.loc.val < c m.loc m.time := by
    apply lt_of_not_ge
    rw [← clock_time (c := c) (m := m)]
    intro le
    exact wr.advance.not_ge ((compare r (wr.valid.causal _ in_extend)
      (down_more subset_extend rep.down) m.loc).mp le)
  obtain ⟨k, add⟩ := issue rep.reader key lt free m.val
  rw [← encode_update wr.update] at add
  exact ⟨k, add, after rep wr r add⟩

end SSA.RARelease.Sequence.Proofs
