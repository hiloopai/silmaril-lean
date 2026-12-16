module

public import Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.DialectBridge.Program
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.DialectBridge.Race
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.DialectBridge.History
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.DialectBridge.Fifo

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Proofs

open Silmaril.X86.MemoryModel.Tso Silmaril.SSA
open MemoryDialects (sc tso ra)

open RaceLadder (Model)
open RaceUB (Policy Action)
open Control (Program)

variable {Q : Type} {P : Program V2.X86.x86Interface Nat Q} {q q' : Q}
  {w : World} {es : List Cell} {u : Mem} {b : Model} {p : Policy}

private theorem offer {S : Type} {step : S → XEvent Nat → S → Prop} {s : S}
    (cov : covered P q w) (hit : RaceUB.Fault P.schedule Action.mem p step q s) :
    ∃ (pre : List Cell) (e : Cell) (d : Q) (v : S), Visible.Runs P.schedule q (pre.map sail ++ [sail e]) d ∧
      Execution step s (pre.map sail) v ∧ (∀ f ∈ pre ++ [e], ready w f) ∧
      MemoryDialects.FirstRace (policy p) (pre.map ssa) (ssa e) := by
  obtain ⟨xs, x, d, v, ctrl, mem, safe, clash⟩ := hit
  obtain ⟨ys, eq, ok⟩ := cov _ _ ctrl
  obtain ⟨pre, last, rfl, rfl, he⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨e, rfl, rfl⟩ := List.map_eq_singleton_iff.mp he
  exact ⟨pre, e, d, v, ctrl, mem, ok, (first_iff p pre e).mpr ⟨safe, clash⟩⟩

private theorem bad_of {e : Cell} (ctrl : Visible.Runs P.schedule q (es.map sail ++ [sail e]) q')
    (mem : (observations b w).feasible ((es ++ [e]).map ssa))
    (first : MemoryDialects.FirstRace (policy p) (es.map ssa) (ssa e)) : bad P q b p w :=
  ⟨_, ⟨es ++ [e], q', rfl, by simpa using ctrl⟩, mem, by simpa using first.2⟩

private theorem first_store {e : Cell}
    (first : MemoryDialects.FirstRace (policy .writesOnly) (es.map ssa) (ssa e)) :
    ∃ t a v, e = .store t a v := by
  have det := ((first_iff ..).mp first).2
  cases e with
  | store t a v => exact ⟨t, a, v, rfl⟩
  | load | fence =>
    simp [RaceUB.detects, RaceUB.conflicts, RaceUB.Policy.matches, RaceUB.writes, sail] at det

private theorem mapped {m : Mem} {xs : List (XEvent Nat)} {a : Nat}
    (mem : Execution SCStep m xs u) (ok : (m a).isSome) : (u a).isSome := by
  induction mem with
  | nil => exact ok
  | cons st _ ih =>
    apply ih
    cases st <;> first | exact ok | simp [writeMem, ok]

private theorem sc_bad (cov : covered P q w) (adm : p = .conflict → receptive P q)
    (hit : RaceLadder.Fault .sc p P q w.heap) : bad P q .sc p w := by
  obtain ⟨pre, e, d, m, ctrl, mem, ok, first⟩ := offer cov hit
  cases e with
  | fence =>
    have det := ((first_iff ..).mp first).2
    simp [RaceUB.detects, RaceUB.conflicts, RaceUB.span, sail] at det
  | store t a v =>
    apply bad_of ctrl _ first
    refine ⟨_, sc_path (u := writeMem m a [v]) ?_ ok⟩
    simp only [List.map_append, List.map_singleton]
    exact mem.append (.cons (.store _ _ _ _) (.nil _))
  | load t a v =>
    cases p with
    | writesOnly => obtain ⟨_, _, _, impossible⟩ := first_store first; cases impossible
    | conflict =>
      obtain ⟨c, eq⟩ := Option.isSome_iff_exists.mp (mapped mem (ok (.load t a v) (by simp)).2.2)
      obtain ⟨d', ctrl'⟩ := adm rfl pre t a v d ctrl c
      have ok' : ∀ f ∈ pre ++ [.load t a c], ready w f := by
        intro f hf
        rcases List.mem_append.mp hf with h | h
        · exact ok f (List.mem_append_left _ h)
        · cases List.mem_singleton.mp h
          exact ok (.load t a v) (by simp)
      have first' : MemoryDialects.FirstRace (policy .conflict) (pre.map ssa) (ssa (.load t a c)) :=
        (first_iff ..).mpr ((first_iff .conflict pre (.load t a v)).mp first)
      apply bad_of (e := .load t a c) ctrl' _ first'
      refine ⟨_, sc_path (u := m) ?_ ok'⟩
      simp only [List.map_append, List.map_singleton]
      exact mem.append (.cons (.load _ _ _ _ ((read_one ..).mpr eq)) (.nil _))

private theorem bounded {r v : RA.State Nat} {xs : List (XEvent Nat)}
    (mem : Execution RA.Step r xs v) (bound : ∃ k, ∀ n > k, r.history n = none) :
    ∃ k, ∀ n > k, v.history n = none := by
  induction mem with
  | nil => exact bound
  | cons st _ ih =>
    apply ih
    cases st with
    | load | fence => exact bound
    | store _ _ _ k _ _ _ =>
      obtain ⟨j, hb⟩ := bound
      refine ⟨max j k, fun n hn => ?_⟩
      simp [RA.store, show n ≠ k by omega, hb n (by omega)]

theorem fault_bad (cov : covered P q w) (adm : p = .conflict → receptive P q)
    (hit : RaceLadder.Fault b p P q w.heap) : bad P q b p w := by
  cases p with
  | conflict =>
    obtain ⟨xs, ctrl, path, race⟩ := sc_bad cov adm (RaceLadder.fault_to_conflict hit)
    refine ⟨xs, ctrl, ?_, race⟩
    cases b with
    | sc => exact path
    | tso => exact (MemoryDialects.sc_le_tso w).1 xs path
    | ra => exact (MemoryDialects.tso_le_ra w).1 xs ((MemoryDialects.sc_le_tso w).1 xs path)
  | writesOnly =>
    cases b with
    | sc => exact sc_bad cov adm hit
    | tso =>
      obtain ⟨pre, e, d, v, ctrl, mem, ok, first⟩ := offer cov hit
      obtain ⟨t, a, c, rfl⟩ := first_store first
      apply bad_of ctrl _ first
      have full : Execution XWeakStep (xembed w.heap) ((pre ++ [Memory.Event.store t a c]).map sail)
          (enqueue v t a [c]) := by
        simp only [List.map_append, List.map_singleton]
        exact mem.append (.cons ⟨_, _, .refl, .store _ _ _ _, .refl⟩ (.nil _))
      obtain ⟨z, path, _⟩ := tso_path (b := w.embed) full ok
      exact ⟨z, path⟩
    | ra =>
      obtain ⟨pre, e, d, v, ctrl, mem, ok, first⟩ := offer cov hit
      obtain ⟨t, a, c, rfl⟩ := first_store first
      apply bad_of ctrl _ first
      obtain ⟨k, hb⟩ := bounded mem ⟨0, fun n hn => by simp [RA.initial, Nat.ne_of_gt hn]⟩
      let n := max k (v.view t a) + 1
      have full : Execution RA.Step (RA.initial w.heap) ((pre ++ [Memory.Event.store t a c]).map sail)
          (RA.store v t a [c] n) := by
        simp only [List.map_append, List.map_singleton]
        refine mem.append (.cons (.store _ _ _ _ _ (by omega) (hb n (by omega)) ?_) (.nil _))
        intro x hx
        have : x = a := by simp [RA.InSpan] at hx; omega
        subst x; omega
      obtain ⟨z, path, _⟩ := ra_result full ok
      exact ⟨z, path⟩

private theorem ra_prefix {r r' : MemoryDialects.History.State Byte} {xs ys : List (MemoryDialects.Event Byte)}
    (path : (ra Byte).Path r (xs ++ ys) r') : ∃ z, (ra Byte).Path r xs z := by
  induction xs generalizing r with
  | nil => exact ⟨r, .nil _⟩
  | cons e xs ih =>
    cases path with
    | silent h _ => exact False.elim h
    | visible st rest =>
      obtain ⟨z, hz⟩ := ih rest
      exact ⟨z, .visible st hz⟩

/-- For full UB only the prefix before the first conflict needs to replay. -/
private theorem conflict_back {r : MemoryDialects.History.State Byte}
    (ctrl : Visible.Runs P.schedule q (es.map sail) q')
    (path : (ra Byte).Path (MemoryDialects.History.initial w) (es.map ssa) r)
    (race : MemoryDialects.Race .conflicts (es.map ssa)) : RaceLadder.Fault .sc .conflict P q w.heap := by
  obtain ⟨xs, x, ys, he, first⟩ := MemoryDialects.firstRace_iff.mp race
  obtain ⟨pre, rest, rfl, rfl, hr⟩ := List.map_eq_append_iff.mp he
  obtain ⟨e, tail, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hr
  rw [List.map_append] at path
  obtain ⟨_, hp⟩ := ra_prefix path
  obtain ⟨_, sc, _⟩ := MemoryDialects.raceFree_ra hp first.1
  obtain ⟨d, hc⟩ := RaceUB.visible_prefix (xs := pre.map sail ++ [sail e])
    (ys := tail.map sail) (by simpa using ctrl)
  exact ⟨_, _, d, _, hc, sc_recover sc, (first_iff .conflict pre e).mp first⟩

theorem bad_fault (hit : bad P q b p w)
    (no : p = .writesOnly → ∀ (xs : List Cell) d, Visible.Runs P.schedule q (xs.map sail) d → reflects b xs) :
    RaceLadder.Fault b p P q w.heap := by
  obtain ⟨_, ⟨xs, d, rfl, ctrl⟩, mem, race⟩ := hit
  have unclean : ¬ RaceUB.clean p [] ((xs.map sail).map Action.mem) :=
    fun h => (MemoryDialects.raceFree_iff ..).mp ((clean_iff ..).mp h) race
  cases b with
  | sc =>
    obtain ⟨_, path⟩ := mem
    exact (RaceUB.clean_or_fault ctrl (sc_recover path) (fun _ _ h _ => ⟨_, h⟩)).resolve_left unclean
  | tso =>
    obtain ⟨_, path⟩ := mem
    exact (RaceUB.clean_or_fault ctrl (tso_recover path) (fun _ _ h _ => ⟨_, h⟩)).resolve_left unclean
  | ra =>
    obtain ⟨r, path⟩ := mem
    cases p with
    | conflict => exact RaceLadder.fault_conflict_iff.mpr (conflict_back ctrl path race)
    | writesOnly =>
      obtain ⟨_, endpt⟩ := MemoryDialects.History.endpoint_exists (MemoryDialects.History.reachable_finite path)
      obtain ⟨_, run, _⟩ := ra_recover ⟨r, path, endpt⟩ (no rfl xs d ctrl rfl)
      exact (RaceUB.clean_or_fault ctrl run (fun _ _ h _ => ⟨_, h⟩)).resolve_left unclean

private theorem feasible {xs : List (MemoryDialects.Event Byte)} {v : World}
    (h : (observations b w).result xs v) : (observations b w).feasible xs := by
  cases b with
  | sc => exact ⟨_, h⟩
  | tso | ra => obtain ⟨x, hx, _⟩ := h; exact ⟨x, hx⟩

theorem sail_injective : Function.Injective sail := by
  intro x y eq; cases x <;> cases y <;> simp_all [sail]

theorem checked_iff (cov : covered P q w) (adm : p = .conflict → receptive P q)
    (no : p = .writesOnly → ∀ (xs : List Cell) d, Visible.Runs P.schedule q (xs.map sail) d → reflects b xs) :
    RaceLadder.Checked b p P q q' w.heap (es.map sail) u ↔ bad P q b p w ∨
      (Visible.Runs P.schedule q (es.map sail) q' ∧
        (observations b w).result (es.map ssa) { w with heap := u }) := by
  constructor
  · rintro (hit | ⟨_, run⟩)
    · exact .inl (fault_bad cov adm hit)
    have ctrl := ((RA.runs_iff ..).mp (RaceLadder.base_to_ra run)).1
    obtain ⟨xs, eq, ok⟩ := cov _ _ ctrl
    have : xs = es := sail_injective.list_map eq
    subst xs
    exact .inr (runs run ok)
  · rintro (hit | ⟨ctrl, result⟩)
    · exact .inl (bad_fault hit no)
    by_cases race : MemoryDialects.Race (policy p) (es.map ssa)
    · exact .inl (bad_fault ⟨_, ⟨es, q', rfl, ctrl⟩, feasible result, race⟩ no)
    apply RaceLadder.base_to_checked
    cases p with
    | writesOnly => exact reflect ctrl result (no rfl es q' ctrl)
    | conflict =>
      cases b with
      | sc | tso => exact reflect ctrl result (by simp [reflects])
      | ra =>
        obtain ⟨r, path, endpt⟩ := result
        obtain ⟨v, sc, hv⟩ := MemoryDialects.raceFree_ra path race
        have eq := MemoryDialects.History.Endpoint.unique (MemoryDialects.History.reachable_valid path) hv endpt
        subst v
        exact RaceLadder.sc_to_base ((Visible.sc_iff ..).mpr ⟨ctrl, sc_recover sc⟩)

end Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Proofs
