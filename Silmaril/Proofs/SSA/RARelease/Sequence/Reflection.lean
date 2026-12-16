module

public import Silmaril.Proofs.SSA.RARelease.Sequence.Grid
public import Silmaril.Proofs.SSA.RARelease.Sequence.Transfer

/-! Reverse inclusion by testing rational evaluations on unit segments.
Cells outside the footprint are preserved literally. -/

@[expose] public section

namespace SSA.RARelease.Sequence.Proofs

open RADKL RARelease.Proofs Nom

variable {n : ℕ} {V X : Type} [Nominal ℕ V] {μ : Mem n V} {a : View n}
  {h k l : RA.WStore ℕ V} {p q : Prog n V X} {x : X}

private theorem lift_write {e : Event n V} (ints : Integral μ) (rep : Represents slot μ a h)
    (add : Adds h e k) :
    ∃ m, Publishes μ a m ∧ stamp slot m = e ∧ Integral (extend μ m) := by
  obtain ⟨_, H, key, hist, lt, free, upd, _⟩ := add
  cases key.symm.trans rep.reader
  obtain ⟨_, hk, data⟩ := rep.cells e.loc
  cases hist.symm.trans hk
  let m : Msg n V := ⟨e.loc, e.value, (e.time : ℚ) - 1, Function.update a e.loc (e.time : ℚ)⟩
  have tm : m.time = e.time := Function.update_self ..
  have pub : m.view = Function.update a m.loc m.time := by rw [tm]
  have seg : m.start < m.time := by rw [tm]; exact sub_lt_self _ zero_lt_one
  have adv : a m.loc < m.time := by
    obtain ⟨d, hd, _, eq, _⟩ := rep.down e.loc
    obtain ⟨s, hs, _⟩ := ints d hd
    rw [at_key, ← eq, hs, slot_nat] at lt
    rw [tm, show m.loc = e.loc from rfl, ← eq, hs]
    exact_mod_cast lt
  have gap (d : Msg n V) (hd : d ∈ μ) (loc : d.loc = m.loc) :
      d.time ≤ m.start ∨ m.time ≤ d.start := by
    obtain ⟨s, hs, start⟩ := ints d hd
    rw [tm, hs, start]
    apply apart_nat
    intro same
    have hit := (data e.time _ _).mpr ⟨d, hd, loc, by rw [hs, slot_nat, same], rfl, rfl⟩
    rw [free] at hit
    cases hit
  refine ⟨m, publish rep.valid rep.down seg adv pub gap, ?_, fun d hit => ?_⟩
  · have eq := encode_update (c := slot) pub
    rw [tm, slot_nat] at eq
    unfold stamp
    rw [eq, show m.loc = e.loc from rfl, ← upd]
  · rcases mem_extend.mp hit with rfl | old
    · exact ⟨e.time, tm, rfl⟩
    · exact ints d old

theorem lift_run [Finite V] (rep : Represents slot μ a h) (ints : Integral μ)
    (run : Numeric p h x l) : ∃ ρ w, Run p μ a ρ w x ∧ Represents slot ρ w l := by
  induction p generalizing μ a h with
  | ret => obtain ⟨rfl, rfl⟩ := run; exact ⟨_, _, .ret, rep⟩
  | get i f ih =>
    obtain ⟨v, k, rd, tail⟩ := run
    obtain ⟨b, ev, rb, _⟩ := (read_iff rep).mp rd
    obtain ⟨ρ, w, next, done⟩ := ih v rb ints tail
    exact ⟨ρ, w, .get ev next, done⟩
  | put i v p ih =>
    obtain ⟨M, k, add, tail⟩ := run
    obtain ⟨m, wr, eq, more⟩ := lift_write ints rep add
    rw [← eq] at add
    obtain ⟨ρ, w, next, done⟩ := ih (after rep wr (grid_ranks more) add) more tail
    obtain ⟨rfl, rfl, _⟩ := Event.mk.inj eq
    exact ⟨ρ, w, .put m wr next, done⟩

theorem outside (run : Numeric p h x l) {j : ℕ} (gt : n < j) : l.val.val j = h.val.val j := by
  induction p generalizing h with
  | ret => rw [run.2]
  | get i f ih =>
    obtain ⟨v, _, rd, tail⟩ := run
    exact (ih v tail).trans ((read_keeps rd).2 _ gt.ne')
  | put i v p ih =>
    obtain ⟨_, _, ⟨_, _, _, _, _, _, _, post⟩, tail⟩ := run
    rw [ih tail, post, RA.Store.put_val_ne _ _ gt.ne']
    exact RA.Store.put_val_ne _ _ (i.isLt.trans gt).ne'

theorem same_store {c} (pre : Represents c μ a h) (post : Represents c μ a k)
    (other : ∀ j, n < j → h.val.val j = k.val.val j) : h = k := by
  apply Subtype.ext
  apply RA.Store.ext_val
  funext j
  rcases lt_trichotomy j n with lt | rfl | gt
  · let i : Fin n := ⟨j, lt⟩
    obtain ⟨H, key, data⟩ := pre.cells i
    obtain ⟨K, key', data'⟩ := post.cells i
    change h.val.val i.val = k.val.val i.val
    rw [key, key']
    congr 2
    apply RA.Hist.ext_msg
    funext t
    cases hit : H.msg t with
    | some pair => exact ((data' _ _ _).mpr ((data _ _ _).mp hit)).symm
    | none =>
      cases ok : K.msg t with
      | none => rfl
      | some pair => cases hit.symm.trans ((data _ _ _).mpr ((data' _ _ _).mp ok))
  · rw [pre.reader, post.reader]
  · exact other _ gt

theorem reflect [Finite V] [Nominal ℕ X] (inc : Matches p q) :
    (raW ℕ V).Refines p.tree q.tree (compatible n V) := by
  rintro h ⟨c, μ, a, rep⟩ _ k frame
  have rk := to_integral (rep.frame frame)
  apply (at_iff (owns rk)).mpr
  intro x l run
  obtain ⟨ρ, w, r, done⟩ := lift_run rk unit_cell run
  obtain ⟨u, r', done'⟩ := realize_run rk (inc _ _ _ _ _ rk.valid rk.down r) done.ranks
  have eq := same_store done' done fun _ gt => (outside r' gt).trans (outside run gt).symm
  exact eq ▸ r'

end SSA.RARelease.Sequence.Proofs
