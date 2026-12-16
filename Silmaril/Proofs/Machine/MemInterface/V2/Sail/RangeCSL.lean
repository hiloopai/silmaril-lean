module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Proofs

open Silmaril.SSA.RangeCSL _root_.SSA.SepAlg

variable {V T S : Type} {h f w : Heap V} {c : Bulk.Call} {d a n : Nat}
variable (fresh : BitVec 8 → V)

theorem owns_join (j : Join h f w) (o : OwnsCall h c) : OwnsCall w c := by
  exact ⟨writes_join j o.dst, fun x e => reads_join j (o.src x e)⟩

theorem view_agrees (v : V) (h : Heap V) : Agrees h (view v h) := by
  intro x b e
  simp [view, e]

theorem written_eq (o : OwnsCall h c) {u : Nat → V} (hv : Agrees h u)
    {x : Nat} (hx : In c.dst c.count x) :
    written fresh c h x = (c.op.input fresh).get u (x - c.dst) := by
  have eq (s : Nat) (hs : c.op.source = some s) :
      view (fresh 0) h (s + (x - c.dst)) = u (s + (x - c.dst)) := by
    obtain ⟨b, hb⟩ := o.src s hs (s + (x - c.dst)) (by unfold In at *; omega)
    exact ((view_agrees _ h) _ b hb).symm.trans (hv _ _ hb)
  unfold written
  cases e : c.op with
  | memset _ => rfl
  | memcpy s | memmove s => exact eq s (by rw [e]; rfl)

theorem after_frame (j : Join h f w) (o : OwnsCall h c) :
    Join (after fresh c h) f (after fresh c w) := by
  have hv := agrees_part j (view_agrees (fresh 0) w)
  have k := patch_frame j o.dst (written fresh c h)
  intro x
  by_cases hx : In c.dst c.count x
  · have eq : written fresh c h x = written fresh c w x := written_eq fresh o hv hx
    simpa only [after, patch, ite_eq_left hx, eq] using k x
  · simpa only [after, patch, ite_eq_right hx] using j x

theorem after_agrees (o : OwnsCall h c) {u : Nat → V} (hv : Agrees h u) :
    Agrees (after fresh c h) (Bulk.paint (c.op.input fresh) c.dst 0 c.count u) := by
  intro x b hb
  by_cases hx : In c.dst c.count x
  · simp only [after, patch, ite_eq_left hx, Option.some.injEq] at hb
    subst b
    simpa only [byte, Bulk.paint, Nat.add_zero, ite_eq_left hx] using written_eq fresh o hv hx
  · simp only [after, patch, ite_eq_right hx] at hb
    rw [Bulk.outside _ _ _ _ _ (by unfold In at hx; omega)]
    exact hv x b hb

theorem after_empty (op : Bulk.Op) (d : Nat) (h : Heap V) :
    after fresh ⟨d, op, 0⟩ h = h := by
  apply Heap.ext
  funext x
  exact ite_eq_right (show ¬ In d 0 x by unfold In; omega)

theorem after_commute (j : Join h f w) (o : OwnsCall h c) {b : Bulk.Call} (k : OwnsCall f b) :
    after fresh b (after fresh c w) = after fresh c (after fresh b w) := by
  exact join_func (join_comm (after_frame fresh (join_comm (after_frame fresh j o)) k))
    (after_frame fresh (join_comm (after_frame fresh (join_comm j) k)) o)

theorem port_rule (p : Bulk.Port T S V) (t : T) (s : S)
    (ok : Bulk.Allowed (p.policy t s) c) (o : OwnsCall h c) (j : Join h f w)
    (hv : Agrees w (p.view s)) :
    p.spec t c s = some (.ok c.dst, endpoint p c s) ∧
    p.loop t c s = some (.ok c.dst, endpoint p c s) ∧
    Join (after p.fresh c h) f (after p.fresh c w) ∧
    Agrees (after p.fresh c w) (p.view (endpoint p c s)) := by
  have spec := (Bulk.spec_ok p t c s (endpoint p c s) c.dst).mpr ⟨ok, rfl, rfl⟩
  rw [Bulk.loop_eq_spec]
  refine ⟨spec, spec, after_frame p.fresh j o, ?_⟩
  rw [endpoint, p.readback]
  exact after_agrees p.fresh (owns_join j o) hv

theorem memset (d n : Nat) (v : Int) (old : Nat → V) :
    OwnsCall (slice whole d n old) ⟨d, .memset v, n⟩ ∧
    after fresh ⟨d, .memset v, n⟩ (slice whole d n old) =
      slice whole d n (fun _ => fresh (BitVec.ofInt 8 v)) := by
  exact ⟨⟨writes_slice d n old, fun _ e => nomatch e⟩, patch_slice d n old _⟩

theorem memcpy {q : Share} {old src : Nat → V}
    (j : Join (slice whole d n old) (slice q a n src) h) :
    Bulk.disjoint d a n = true ∧ OwnsCall h ⟨d, .memcpy a, n⟩ ∧
    Join (slice whole d n (fun x => src (a + (x-d)))) (slice q a n src)
      (after fresh ⟨d, .memcpy a, n⟩ h) := by
  have dst := writes_slice d n old
  have rd := reads_slice q a n src
  have sep := nonalias j dst rd
  have no : Bulk.disjoint d a n = true := by unfold Bulk.disjoint; apply decide_eq_true; omega
  let c : Bulk.Call := ⟨d, .memcpy a, n⟩
  have o : OwnsCall h c := ⟨writes_join j dst, fun _ e => by
    cases Option.some.inj e
    exact reads_join (join_comm j) rd⟩
  refine ⟨no, o, ?_⟩
  have hv := agrees_part (join_comm j) (view_agrees (fresh 0) h)
  have eq : slice whole d n (written fresh c h) =
      slice whole d n (fun x => src (a + (x-d))) := by
    apply slice_congr
    intro x hx
    have hy : In a n (a + (x-d)) := by unfold In at *; omega
    exact (hv _ (byte q _) (ite_eq_left hy)).symm
  have k := patch_frame j dst (written fresh c h)
  rw [patch_slice, eq] at k
  exact k

theorem memmove (lo len : Nat) (old : Nat → V)
    (hd : lo ≤ d ∧ d+n ≤ lo+len) (hs : lo ≤ a ∧ a+n ≤ lo+len) :
    OwnsCall (slice whole lo len old) ⟨d, .memmove a, n⟩ ∧
    after fresh ⟨d, .memmove a, n⟩ (slice whole lo len old) =
      slice whole lo len (fun x => if In d n x then old (a + (x-d)) else old x) := by
  have dst := writes_slice lo len old
  let c : Bulk.Call := ⟨d, .memmove a, n⟩
  have o : OwnsCall (slice whole lo len old) c :=
    ⟨writes_subrange dst hd.1 hd.2, fun _ e => by
      cases Option.some.inj e
      exact reads_of_writes (writes_subrange dst hs.1 hs.2)⟩
  refine ⟨o, ?_⟩
  change patch _ d n _ = _
  rw [patch_subrange hd.1 hd.2]
  apply slice_congr
  intro x _
  by_cases hx : In d n x
  · have hy : In lo len (a + (x-d)) := by unfold In at *; omega
    simp only [ite_eq_left hx, written, Bulk.Op.input, Bulk.Input.get, view, slice,
      ite_eq_left hy, Option.elim_some, byte]
  · simp only [ite_eq_right hx]

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Proofs
