module

public import Silmaril.Process.Mt.MaurerSqlite.Defs
import Silmaril.Process.Mt.MaurerPGA.Thms
import Silmaril.Proofs.Process.Mt.MaurerSqlite.Protocol
import Silmaril.Proofs.Process.Mt.MaurerSqlite.Safety

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.MaurerSqlite

open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.MaurerPGA Silmaril.Process.Mt.MaurerSqlite
open Silmaril.Process.Mt.Drf (Cfg Lab Own Cert ScStep ScReach BReach BCfg Model)

variable {p : Layout} {locks : Mutexes} {n : Nat} {m₀ : Memory}
  {C : Config} {D : Cfg (system p n)}

private theorem initial_rep :
    Represents p locks n (initial p locks n m₀) (bufferStart p n m₀) := by
  refine ⟨fun t => ?_, rfl⟩
  by_cases h : t < n <;> simp [initial, bufferStart, recordAt, h]

theorem initial_certificate :
    CertificateInvariant p locks n m₀ (bufferStart p n m₀) (ownership (bufferStart p n m₀)) :=
  ⟨rfl, _, Relation.ReflTransGen.refl, initial_rep⟩

private theorem at_represented (h : Represents p locks n C D) {t : Nat} (ht : t < n) :
    C.th t = some (recordAt p locks (D.ts t)) := by
  rw [h.1, ite_eq_left ht]

private theorem inside_represented (h : Represents p locks n C D) {t : Nat} (ht : t < n)
    (hi : (D.ts t).1.inside) : InCriticalSection p locks C t :=
  ⟨_, hi, _, at_represented h ht⟩

private theorem free_represented (hi : ProtocolInvariant p locks m₀ C)
    (h : Represents p locks n C D) (free : ∀ u < n, ¬ (D.ts u).1.inside) :
    owner locks C = none := by
  cases e : owner locks C with
  | none => rfl
  | some pair =>
    obtain ⟨t, d⟩ := pair
    obtain ⟨phase, hp, regs, here⟩ := hi.occupant t d e
    by_cases ht : t < n
    · have same := at_represented h ht
      rw [here] at same
      have es := congrArg TRec.st (Option.some.inj same)
      have eq := phase_unique (TSt.run.inj es)
      exact (free t ht (eq ▸ hp)).elim
    · rw [h.1, ite_eq_right ht] at here
      cases here

private theorem rep_update {C' : Config} (h : Represents p locks n C D)
    {t : Nat} {phase : Phase} {regs : Registers} (ht : t < n)
    (th : C'.th = (advance p locks C t phase regs).th) {m : Drf.Mem}
    (mem : byteView C'.ms = m) :
    Represents p locks n C' ⟨Drf.upd D.ts t (phase, regs), m⟩ := by
  refine ⟨fun u => ?_, mem⟩
  rw [th]
  by_cases hu : u = t
  · subst u
    simp [advance, setTh, Mt.upd, Drf.upd, ht, recordAt]
  · simp [advance, setTh, Mt.upd, Drf.upd, hu, h.1]

private theorem tag_read (h : Represents p locks n C D) (hi : ProtocolInvariant p locks m₀ C)
    {tag : Byte} (read : D.mem (p.address lifecycle.start) = tag.toNat) :
    C.ms.readBytes (p.address lifecycle.start) 1 = some [tag] := by
  obtain ⟨value, e, hr⟩ := guard_read hi.db
  have : byteView C.ms (p.address lifecycle.start) = value.toNat := by
    change C.ms.bytes.get? (p.address lifecycle.start) = some value at e
    unfold byteView
    rw [e]
    rfl
  rw [h.2, read] at this
  have eq : tag = value := BitVec.eq_of_toNat_eq this
  simpa [eq] using hr

private def setCount (p : Layout) (m : Memory) (count : Byte) : Memory :=
  { m with bytes := m.bytes.insert (p.address active.start) count }

private theorem count_get (p : Layout) (m : Memory) (count : Byte) (a : Nat) :
    (setCount p m count).bytes.get? a =
      if p.address active.start = a then some count else m.bytes.get? a := by
  simp [setCount, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]

private theorem count_view (p : Layout) (m : Memory) (count : Byte) :
    byteView (setCount p m count) =
      (byteView m).write [(p.address active.start, count.toNat)] := by
  funext a
  by_cases he : a = p.address active.start
  · subst a
    unfold byteView
    rw [count_get, ite_eq_left rfl]
    simp [Drf.Mem.write, Drf.Mem.set]
  · unfold byteView
    rw [count_get, ite_eq_right (Ne.symm he)]
    simp [Drf.Mem.write, Drf.Mem.set, he]

private theorem count_body (ht : DbOpen p C.ms) (t : Nat) (regs : Registers) (count : Byte) :
    dbBody.effect t (atPhase p locks .body regs) C.ms (setCount p C.ms count) () () true := by
  refine ⟨⟨rfl, ?_⟩, ht, ?_, count, ?_⟩
  · intro a outside
    rw [count_get, ite_eq_right]
    intro e
    exact outside ⟨active.start, rfl, e⟩
  · change (setCount p C.ms count).bytes.get? (p.address lifecycle.start) = some 1
    rw [count_get, ite_eq_right (lifecycle_ne_active p).symm]
    exact ht
  · change (setCount p C.ms count).bytes.get? (p.address active.start) = some count
    rw [count_get, ite_eq_left rfl]

/-- Replay a byte-labelled SC step as a process run with the same observation. -/
theorem replay (h : Represents p locks n C D) (hi : ProtocolInvariant p locks m₀ C)
    {D' : Cfg (system p n)} (step : ScStep (system p n) n D D') :
    ∃ C', MtReach (isa size Unit) sc Prim.table base C C' ∧ Represents p locks n C' D' := by
  cases step
  case plain t rs ws w s' ht loc reads =>
    have current := at_represented h ht
    change BufferedLocal p (D.ts t) (.plain rs ws w) s' at loc
    cases loc
    case guard phase tag =>
      have cur : C.th t = some ⟨.run (atPhase p locks .guard (D.ts t).2), none⟩ := by
        simpa [recordAt, phase] using current
      have r := tag_read h hi (reads (p.address lifecycle.start, tag.toNat) (by simp))
      exact ⟨_, phase_replay hi.live (.guard cur r), rep_update h ht rfl h.2⟩
    case idle phase =>
      refine ⟨C, Relation.ReflTransGen.refl, ?_⟩
      have e : Drf.upd D.ts t (D.ts t) = D.ts := by
        funext u
        by_cases hu : u = t
        · subst u
          simp [Drf.upd]
        · simp [Drf.upd, hu]
      rw [e]
      exact h
  case sfence t s' ht loc =>
    change BufferedLocal p (D.ts t) .sfence s' at loc
    cases loc
  case sync t rs ws ts' ht sync reads =>
    have current := at_represented h ht
    change BufferedSync p n t D.ts rs ws ts' at sync
    cases sync
    case enter phase free =>
      have cur : C.th t = some ⟨.run (atPhase p locks .enter (D.ts t).2), none⟩ := by
        simpa [recordAt, phase] using current
      exact ⟨_, phase_replay hi.live (.enter cur (free_represented hi h free)), rep_update h ht rfl h.2⟩
    case body phase count =>
      have cur : C.th t = some ⟨.run (atPhase p locks .body (D.ts t).2), none⟩ := by
        simpa [recordAt, phase] using current
      have cut := count_body (locks := locks) (hi.openBody t ⟨_, cur⟩) t (D.ts t).2 count
      let next := { advance p locks C t .leave (D.ts t).2 with ms := setCount p C.ms count }
      refine ⟨next, phase_replay hi.live (.body cur cut), rep_update (C' := next) h ht rfl ?_⟩
      change byteView (setCount p C.ms count) = _
      rw [count_view, h.2]
    case leave phase =>
      have cur : C.th t = some ⟨.run (atPhase p locks .leave (D.ts t).2), none⟩ := by
        simpa [recordAt, phase] using current
      have held := (hi.held t .leave ⟨_, cur⟩).mp trivial
      exact ⟨_, phase_replay hi.live (.leave cur held), rep_update h ht rfl h.2⟩

private theorem exclusive (h : Represents p locks n C D) (hi : ProtocolInvariant p locks m₀ C)
    {t u : Nat} (ht : t < n) (hu : u < n) (it : (D.ts t).1.inside) (iu : (D.ts u).1.inside) :
    t = u :=
  (protocol_safety hi).2.2.2 _ _ (inside_represented h ht it) (inside_represented h hu iu)

theorem certificate (initialMem : InitialMemory p m₀) :
    Cert (system p n) n (CertificateInvariant p locks n m₀) := by
  constructor
  · rintro D o ⟨rfl, C, run, h⟩ t u a ne ⟨ht, it, _⟩ ⟨hu, iu, _⟩
    exact ne (exclusive h (protocol_reachable initialMem run) ht hu it iu)
  · rintro D o ⟨rfl, C, run, h⟩ t ht rs ws w s' loc x hx
    change BufferedLocal p (D.ts t) (.plain rs ws w) s' at loc
    cases loc
    case guard phase tag =>
      simp only [List.mem_singleton] at hx
      subst x
      exact Or.inl ⟨ht, by rw [phase]; trivial, Or.inl rfl⟩
    case idle => cases hx
  · rintro D o ⟨rfl, _, _, _⟩ t ht rs ws w s' loc x hx
    change BufferedLocal p (D.ts t) (.plain rs ws w) s' at loc
    cases loc <;> cases hx
  · rintro D o ⟨rfl, C, run, h⟩ t ht rs ws ts' sync x hx u ne ⟨hu, iu, _⟩
    change BufferedSync p n t D.ts rs ws ts' at sync
    cases sync
    case enter => cases hx
    case leave => cases hx
    case body phase count =>
      have it : (D.ts t).1.inside := by rw [phase]; trivial
      exact ne (exclusive h (protocol_reachable initialMem run) ht hu it iu).symm
  · rintro D o ⟨rfl, C, run, h⟩ t ht rs ws w s' loc reads
    obtain ⟨C', reach, h'⟩ := replay h (protocol_reachable initialMem run) (.plain ht loc reads)
    refine ⟨_, ⟨rfl, _, run.trans reach, h'⟩, ?_⟩
    rintro u a ⟨hu, inside, ha⟩
    refine ⟨hu, ?_, ha⟩
    by_cases eq : u = t
    · subst u
      change BufferedLocal p (D.ts t) (.plain rs ws w) s' at loc
      cases loc
      case guard phase tag =>
        change (Drf.upd D.ts t (checked [tag], loaded (D.ts t).2 [tag]) t).1.inside
        have toInside : (checked [tag]).inside := by rw [checked_tag]; split <;> trivial
        have eq : @Drf.upd Control D.ts t (checked [tag], loaded (D.ts t).2 [tag]) t =
            (checked [tag], loaded (D.ts t).2 [tag]) := by simp [Drf.upd]
        exact (congrArg (fun ctl : Control => ctl.1.inside) eq).mpr toInside
      case idle =>
        simpa [Drf.upd] using inside
    · simpa [Drf.upd, eq] using inside
  · rintro D o _ t _ s' loc
    change BufferedLocal p (D.ts t) .sfence s' at loc
    cases loc
  · rintro D o ⟨rfl, C, run, h⟩ t ht rs ws ts' sync reads
    obtain ⟨C', reach, h'⟩ := replay h (protocol_reachable initialMem run) (.sync ht sync reads)
    refine ⟨_, ⟨rfl, _, run.trans reach, h'⟩, ?_⟩
    rintro u a ne ⟨hu, inside, ha⟩
    refine ⟨hu, ?_, ha⟩
    change BufferedSync p n t D.ts rs ws ts' at sync
    cases sync <;> simpa [Drf.upd, ne] using inside

private def projection (initialMem : InitialMemory p m₀) :
    DrfProjection (initial p locks n m₀) base (system p n) n (bufferStart p n m₀) where
  relates := fun C D => Represents p locks n C D
  initial := by exact initial_rep
  replay := by
    intro _ _ _ run rep step
    exact replay rep (protocol_reachable initialMem run) step

theorem sc_projection (initialMem : InitialMemory p m₀)
    (run : ScReach (system p n) n (bufferStart p n m₀) D) :
    ∃ C, MtReach (isa size Unit) sc Prim.table base (initial p locks n m₀) C ∧
      Represents p locks n C D :=
  sc_replay (projection (locks := locks) initialMem) run

theorem drained_transfer (initialMem : InitialMemory p m₀)
    {P : Config → Prop}
    (safe : ∀ C, MtReach (isa size Unit) sc Prim.table base (initial p locks n m₀) C → P C)
    {model : Model} {final : BCfg (system p n)}
    (run : BReach model (system p n) n (bufferStart p n m₀).toB final) (drained : final.Drained) :
    ∃ C, Represents p locks n C ⟨final.ts, final.mem⟩ ∧ P C :=
  drained_replay (projection (locks := locks) initialMem) (certificate (locks := locks) initialMem) initial_certificate safe run drained

end Silmaril.Proofs.Process.Mt.MaurerSqlite
