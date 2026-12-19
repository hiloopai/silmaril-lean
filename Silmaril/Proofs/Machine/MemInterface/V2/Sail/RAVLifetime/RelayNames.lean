module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.RelayContracts
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.RelayBridge
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.RelayRaw

/-! What the ordered binders can witness, including repetitions that
disappear from a union of nominal names. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Proofs
open Silmaril.X86.MemoryModel.Tso (Byte Execution)
open _root_.SSA.Nom
open LifetimeOwnership
variable {V : View} {g : History} {a : Nat} {h : Alloc.Heap} {c : Cell}
    {b v : Byte} {ps : List Job}

theorem last_eq (b : Byte) (ps : List Job) : last b ps = result b (ps.map Prod.snd) := by
  induction ps generalizing b with
  | nil => rfl
  | cons p _ ih => exact ih p.2

theorem reserve_exists (s : Data) (ha : Fresh s c.addr) (ds : List Byte) :
    ∃ ps : List Job, ps.map Prod.snd = ds ∧ Reserve s c ps := by
  induction ds with
  | nil => exact ⟨[], rfl, ha, by simp [Available], by simp⟩
  | cons d ds ih =>
    obtain ⟨ps, e, ns⟩ := ih
    let old := (ps.map Prod.fst).toFinset
    obtain ⟨j, out⟩ := Finset.exists_notMem (insert 0 (insert c.addr (old ∪ (supp s.views ∪ supp s.mem))))
    simp only [Finset.mem_insert, Finset.mem_union, not_or, old, List.mem_toFinset] at out
    obtain ⟨nz, ne, unused, views, mem⟩ := out
    refine ⟨(j, d) :: ps, congrArg (d :: ·) e, ha, ?_, List.nodup_cons.2 ⟨unused, ns.distinct⟩⟩
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨nz, ne, views, mem⟩
    · exact ns.workers p hp

theorem relay_binders (c : Cell) (b v : Byte) (ps : List Job) :
    binders (relay c b v ps) = {c.addr} :: (ps.flatMap (fun p => [{p.1}, ∅, ∅]) ++ [∅, ∅]) := by
  suffices h : binders (suffix c v ps) = ps.flatMap (fun p => [{p.1}, ∅, ∅]) ++ [∅, ∅] by
    change ({c.addr} : Finset Nat) :: binders (suffix c v ps) = _
    rw [h]
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (fun xs : List (Finset Nat) => {p.1} :: ∅ :: ∅ :: xs) ih

theorem sizes (c : Cell) (b v : Byte) (ps : List Job) :
    (relay c b v ps).length = 4 * ps.length + 4 ∧
      (binders (relay c b v ps)).length = 3 * ps.length + 3 := by
  induction ps with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    change (relay c b v ps).length + 4 = _ ∧ (binders (relay c b v ps)).length + 3 = _
    rw [ih.1, ih.2, List.length_cons]
    omega

private theorem names (es : List Event) :
    (binders es).flatMap Finset.toList = es.filterMap Event.binder := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have empty : ((∅ : Finset Nat) :: binders es).flatMap Finset.toList =
        es.filterMap Event.binder := by simp [ih]
    have bind (i : Nat) : (({i} : Finset Nat) :: binders es).flatMap Finset.toList =
        i :: es.filterMap Event.binder := by simp [ih]
    cases e with
    | alloc _ x _ => exact bind x.addr
    | sync _ op =>
      cases op with
      | finish => exact ih
      | spawn j => exact bind j
      | _ => exact empty
    | _ => exact empty

private theorem names_relay (ps : List Job) :
    (relay c b v ps).filterMap Event.binder = c.addr :: ps.map Prod.fst := by
  suffices h : (suffix c v ps).filterMap Event.binder = ps.map Prod.fst from congrArg (c.addr :: ·) h
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (p.1 :: ·) ih

/-- Even a different event word or program cannot reproduce the ordered
binder list with repeated worker IDs in a continuous Sail reserve. -/
theorem distinct_of_binders {X : Type} [Nominal Nat X] {q r : Cut X} {es : List Event}
    (o : Execution (Offer 0) q es r) (eq : binders es = binders (relay c b v ps)) :
    (ps.map Prod.fst).Nodup := by
  have nd := (fresh_binders o).1
  rw [← names, eq, names, names_relay] at nd
  exact (List.nodup_cons.1 nd).2

theorem admits_iff_distinct (ok : Handoff.Compatible (SSA.RAV.erase g) h a)
    (ha : Fresh (initial V g) a) (av : Available (initial V g) ⟨a, h.table.next⟩ ps) (b : Byte) :
    (∃ es k, binders es = binders (relay ⟨a, h.table.next⟩ b (last b ps) ps) ∧
      Checked b (ps.map Prod.snd) g h es k) ↔ (ps.map Prod.fst).Nodup := by
  constructor
  · rintro ⟨_, _, eq, _, go, _⟩
    exact distinct_of_binders go eq
  · intro nd
    exact ⟨_, _, rfl, (checked_iff ok ⟨ha, av, nd⟩ (last b ps)).2 ⟨rfl, rfl⟩⟩

/-- Compare a tentative Sail load with the returned value of a raw scheduler
run. Choose any of the possible RAV timestamps independently. -/
theorem correspondence {k : Alloc.Heap} (ok : Handoff.Compatible (SSA.RAV.erase g) h a)
    (ns : Reserve (initial V g) ⟨a, h.table.next⟩ ps) (w : Nat) (gt : ps.length < w) :
    Checked b (ps.map Prod.snd) g h (relay ⟨a, h.table.next⟩ b v ps) k ↔
      k = Handoff.result h ∧ ∃ τ,
        Execution Step ((target b (ps.map Prod.snd), SSA.RAV.Views.init V), g)
          (binders (relay ⟨a, h.table.next⟩ b v ps)) ((τ, SSA.RAV.Views.init (V.set a w)), g) ∧
        τ.Done (SchedulerRA.value v) := by
  let z := initial (V.set a w) g
  rw [checked_iff ok ns]
  constructor
  · rintro ⟨rfl, eq⟩
    obtain ⟨τ, raw⟩ := (raw_iff (b := b) (z := z) ns.address ns.workers).2 ⟨⟨w, by omega⟩, gt, rfl⟩
    exact ⟨eq, τ, raw, (recover ns.workers raw).2⟩
  · rintro ⟨eq, τ, raw, done⟩
    rw [relay_binders, ← relay_binders _ b (last b ps) ps] at raw
    have ret := (recover (z := z) ns.workers raw).2
    exact ⟨BitVec.eq_of_toNat_eq (SSA.Val.num.inj (done.unique ret)), eq⟩
end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Proofs
