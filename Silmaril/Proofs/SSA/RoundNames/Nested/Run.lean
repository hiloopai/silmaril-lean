module

public import Silmaril.SSA.RoundNames.Nested.Defs
import Silmaril.SSA.RoundNames.Access.Thms
import Silmaril.Proofs.SSA.RoundNames.Nested.Order
import Silmaril.SSA.Krishnaswami.Std.Specs.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolClosed5.Thms

namespace SSA.Pool.RoundNames.Nested.Proofs
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open PoolTraces.History Designated.SC.Std

variable {E : Env 𝔸 (Heap 𝔸) (Formula 𝔸) PUnit} {q : E.Q} {t x w a b : 𝔸} {D : Finset 𝔸}

/-- Empty frame, no table or token. -/
public theorem initial_fit (t x w : 𝔸) :
    Fits meaning (Cfg.one Tbl.nil t (hide x w) (point x (.num 0)) none) emp :=
  ⟨_, fitsAt_closed (join_emp _)⟩

private theorem one_step {T T' : Tbl 𝔸 (Heap 𝔸) (Formula 𝔸)} {c c' : Code 𝔸} {p p' : Resource 𝔸} :
    ((Cfg.one T t c p none).withTbl T').setThr t c' p' = Cfg.one T' t c' p' none :=
  one_setThr _ _ _ _ _ _ _ _ _

private theorem store (fit : Fits meaning (Cfg.one Tbl.nil t (hide x w) (point x (.num 0)) none) (E.part q)) :
    ∃ D', EStep (machine 𝔸) meaning E.part (D, Cfg.one Tbl.nil t (hide x w) (point x (.num 0)) none, q)
      (D', Cfg.one Tbl.nil t (wrap x) (point x (.name w)) none, q) ∧
      Fits meaning (Cfg.one Tbl.nil t (wrap x) (point x (.name w)) none) (E.part q) := by
  obtain ⟨z, hz⟩ := fit
  let σ := Cfg.one Tbl.nil t (hide x w) (point x (.num 0)) none
  have atT : σ.pool.val t = some (hide x w, point x (.num 0)) := FMap.val_single_self _ _
  obtain ⟨e, rest, j⟩ := hz.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some atT))
  rw [Cfg.part_thr_of atT] at j
  have owned : x ∈ (point x (.num 0)).1.dom := Std.mem_dom_single x _
  have act : (machine 𝔸).ActStep (writeA x (.name w)) z.1 ∅ PUnit.unit (z.1.set x (.name w)) := by
    have here := mem_dom_left j.1 owned
    refine ⟨{Res.mk ∅ (PUnit.unit, z.1.set x (.name w))}, ?_, rfl, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩
    erw [mt_step, Std.step_writeD16, ite_eq_left here]
    rfl
  have write := Heap.join_set j.1 (Heap.not_mem_right j.1 owned) (Val.name w)
  erw [Std.set_single] at write
  have step := Step.base (sem := meaning) (κ := fun _ => wrap x) atT rest j act write
  have update : σ.setThr t (wrap x) (point x (.name w)) =
      Cfg.one Tbl.nil t (wrap x) (point x (.name w)) none := one_step (T := Tbl.nil) (T' := Tbl.nil)
  erw [update] at step
  exact ⟨_, .mk hz step (Finset.disjoint_empty_left _), step.fits ⟨_, hz⟩⟩

private theorem create {T : Tbl 𝔸 (Heap 𝔸) (Formula 𝔸)} {R : Formula 𝔸} {p : Resource 𝔸}
    {f : 𝔸 → Code 𝔸} (fit : Fits meaning (Cfg.one T t (newlockN R f) p none) (E.part q))
    (ok : p ∈ meaning R) :
    ∃ a D', a ∉ T.lk.dom ∧
      EStep (machine 𝔸) meaning E.part (D, Cfg.one T t (newlockN R f) p none, q)
        (D', Cfg.one (T.lkIns a (R, .free p)) t (f a) (key a R) none, q) ∧
      Fits meaning (Cfg.one (T.lkIns a (R, .free p)) t (f a) (key a R) none) (E.part q) := by
  obtain ⟨z, hz⟩ := fit
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (T.lk.dom ∪ (D ∪ supp z.1))
  rw [Finset.mem_union, not_or] at ha
  have absent : T.lk.val a = none := not_not.mp (mt (T.lk.hdom a).mpr ha.1)
  let σ := Cfg.one T t (newlockN R f) p none
  have act : TAct meaning T p (.newlock a R p) (T.lkIns a (R, .free p)) (key a R) :=
    .newlock a R p (precise R) absent ok (join_emp _) (join_comm (join_emp _))
  have atT : σ.pool.val t = some (newlockN R f, p) := FMap.val_single_self _ _
  have step := Step.newlock (M := machine 𝔸) (g := E.part q) (κ := f) atT act
  erw [one_step] at step
  exact ⟨a, _, ha.1, .mk hz step (Finset.disjoint_singleton_left.mpr ha.2), step.fits ⟨_, hz⟩⟩

/-- An ordinary write and two fresh pool steps, without a move by the
outside. This prefix exists beside any initially fitting observer. -/
public theorem reached (fit : Fits meaning (Cfg.one Tbl.nil t (hide x w) (point x (.num 0)) none) (E.part q)) :
    ∃ a b D', a ≠ b ∧
      Along (machine 𝔸) meaning E [] (D, Cfg.one Tbl.nil t (hide x w) (point x (.num 0)) none, q)
        (D', buried t x w a b, q) ∧ Fits meaning (buried t x w a b) (E.part q) := by
  obtain ⟨d, first, hf⟩ := store (D := D) fit
  obtain ⟨a, d', _, second, hf'⟩ := create (D := d) (f := outer x) hf ⟨_, rfl⟩
  obtain ⟨b, _, fresh, third, hf''⟩ := create (D := d') (f := fun b => destroyN b (destroyN a (clear x))) hf' rfl
  have ne : a ≠ b := by rintro rfl; simp [Tbl.lkIns] at fresh
  exact ⟨a, b, _, ne, .step (.step (.step (.refl _) first) second) third, hf''⟩

/-- Despite the order, a free lock can hold w with no cell in *any*
live thread or in the outside part. No such actor can acquire it now. -/
public theorem buried_secret {g : Resource 𝔸} (ne : a ≠ b) (fit : Fits meaning (buried t x w a b) g) :
    (table x w a b).lk.val a = some (.inl x, .free (point x (.name w))) ∧
      w ∈ supp (point x (.name w)) ∧
      ∀ i ∈ (buried t x w a b).slots, i ≠ .lock b →
        a ∉ ((buried t x w a b).part g i).2.2.1.dom := by
  refine ⟨by simp [table, Tbl.lkIns, ne], by simp [point_names], ?_⟩
  have keep : (buried t x w a b).lk.val b = some (.inr (a, x), .free (key a (.inl x))) :=
    FMap.val_insert_self _ _ _
  intro i hi diff
  apply exclusive_slot (Q := .inl x) (b := false) fit
    (Cfg.lock_mem_slots.mpr (FMap.mem_dom_of_eq_some keep)) hi diff.symm
  rw [Cfg.part_lock_of keep]
  exact Sub.of_join_left (join_emp _)

/-- A full run-equivalence counterexample to immediate availability.
The target omits w; neither the initial table nor the history supplies w. -/
public theorem counterexample (hx : x ∈ D) (hw : w ∈ D) (addr : w ≠ x) (id : w ≠ t)
    (fit : Fits meaning (Cfg.one Tbl.nil t (hide x w) (point x (.num 0)) none) (E.part q)) :
    EquivRet (machine 𝔸) meaning D (hide x w) (clear x) (point x (.num 0)) ∧
      Apart w (Cfg.one Tbl.nil t (clear x) (point x (.num 0)) none) ∧
      ¬ Supplied (E := E) w Tbl.nil [] ∧
      ∃ a b D', a ≠ b ∧
        Along (machine 𝔸) meaning E [] (D, Cfg.one Tbl.nil t (hide x w) (point x (.num 0)) none, q)
          (D', buried t x w a b, q) ∧ Fits meaning (buried t x w a b) (E.part q) ∧
        (table x w a b).lk.val a = some (.inl x, .free (point x (.name w))) ∧
        w ∈ supp (point x (.name w)) ∧
        ∀ i ∈ (buried t x w a b).slots, i ≠ .lock b →
          a ∉ ((buried t x w a b).part (E.part q) i).2.2.1.dom := by
  obtain ⟨a, b, d, ne, path, hf⟩ := reached (D := D) fit
  refine ⟨equivalent hx hw, target_apart addr id, ?_, a, b, d, ne, path, hf, buried_secret ne hf⟩
  simp [Supplied, Stored, Tbl.nil]

end SSA.Pool.RoundNames.Nested.Proofs
