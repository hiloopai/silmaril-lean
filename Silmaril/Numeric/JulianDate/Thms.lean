module

public import Silmaril.Numeric.JulianDate.Defs
public import Silmaril.Semantics.CallSpec.Thms
import Silmaril.Numeric.Julian.Thms
import Silmaril.Proofs.Numeric.JulianDate.Conversion

/-! # Julian Date conversion, clock replies and framed split outputs -/

public section

namespace Silmaril.Numeric.JulianDate

open Semantics.CallSpec

theorem encode?_eq_none_iff (x : Stamp) : encode? x = none ↔ ¬x.Valid :=
  Proofs.Numeric.JulianDate.none_iff x

theorem decode_valid (t : Int) : (decode t).Valid := by
  refine ⟨Julian.CivilDate.ofEpochDay_valid _, ?_⟩
  dsimp [decode]
  omega

@[simp] theorem encode?_decode (t : Int) : encode? (decode t) = some t :=
  Proofs.Numeric.JulianDate.encode_decode t

/-- Every valid stamp has exactly one tick value. No tick decodes to an invalid stamp. -/
theorem encode?_eq_some_iff (x : Stamp) (t : Int) : encode? x = some t ↔ decode t = x :=
  Proofs.Numeric.JulianDate.some_iff x t

/-- The inverse covers precisely the admitted calendar fields. -/
theorem valid_iff_exists (x : Stamp) : x.Valid ↔ ∃ t, decode t = x := by
  simp only [← encode?_eq_some_iff, ← Option.isSome_iff_exists, Option.isSome_iff_ne_none,
    ne_eq, encode?_eq_none_iff, not_not]

/-- At civil noon, the tick count is the integral Julian day number times 86400. -/
theorem gregorian_noon (g : Gregorian.CivilDate) (h : g.Valid) :
    (Julian.CivilDate.ofGregorian? g).bind (fun j => encode? ⟨j, 43200⟩) =
      some (Gregorian.DateConversionReferences.Boost.julianDay g * 86400) :=
  Proofs.Numeric.JulianDate.gregorian_noon g h

theorem encode_correct : (spec Operation.encode).Holds encode? :=
  fun x _ => ⟨encode?_eq_none_iff x, encode?_eq_some_iff x⟩

theorem fromUnix_correct : (spec Operation.fromUnix).Holds fromUnix :=
  fun seconds _ => ⟨decode_valid (epoch + seconds), encode?_decode (epoch + seconds)⟩

theorem now_correct : (spec Operation.now).Holds now :=
  fromUnix_correct.record (fun seconds _ => [Event.clock seconds])

/-- The observed contract identifies one trace and stamp for each supplied second. -/
theorem now_post_iff (s : Int) (r : List Event × Stamp) :
    (spec Operation.now).post s r ↔ r = now s :=
  ⟨fun h => Prod.ext h.2 ((encode?_eq_some_iff _ _).mp h.1.2).symm,
    fun e => e.symm ▸ now_correct s trivial⟩

variable {L : Type _} [DecidableEq L] (p : Split L) (d : Julian.CivilDate) (m : Store L Int)

theorem split_correct : ((spec Operation.encode).out p).Holds (split p) :=
  encode_correct.out p

theorem split_invalid (h : ¬(Stamp.mk d (m p.input)).Valid) :
    split p (d, m) = (false, m) := by
  simp [split, runOut, OutParams.read, (encode?_eq_none_iff _).mpr h, OutParams.writes,
    OutParams.result, commit]

theorem split_success {t : Int} (h : encode? ⟨d, m p.input⟩ = some t) :
    split p (d, m) = (true, commit m [(p.day, t / 86400), (p.remainder, t % 86400)]) := by
  simp [split, runOut, OutParams.read, h, OutParams.writes, OutParams.result]

/-- The input may alias either output. The only obstruction is conflicting output values. -/
theorem split_readback_iff {t : Int} (h : encode? ⟨d, m p.input⟩ = some t) :
    ((split p (d, m)).2 p.day = t / 86400 ∧ (split p (d, m)).2 p.remainder = t % 86400) ↔
      (p.day = p.remainder → t / 86400 = t % 86400) := by
  rw [split_success p d m h]
  exact commit_two_iff _ _ _ _ _

theorem split_frame {k : L} (hd : k ≠ p.day) (hr : k ≠ p.remainder) :
    (split p (d, m)).2 k = m k := by
  obtain ⟨b, step, _⟩ := split_correct p (d, m) trivial
  apply Spec.resource_frames p (spec Operation.encode) step k
  cases b <;> simp [Spec.resource, OutParams.writes, hd, hr]

/-- With distinct output cells, the pair reconstructs the signed tick
exactly, including times before Julian Date zero. -/
theorem split_reconstruct {t : Int} (h : encode? ⟨d, m p.input⟩ = some t)
    (distinct : p.day ≠ p.remainder) :
    let n := (split p (d, m)).2
    0 ≤ n p.remainder ∧ n p.remainder < 86400 ∧ n p.day * 86400 + n p.remainder = t := by
  obtain ⟨hd, hr⟩ := (split_readback_iff p d m h).mpr (fun e => (distinct e).elim)
  simp only [hd, hr]
  omega

theorem nowInto_correct (q : ClockOutput L) :
    ((spec Operation.now).out q).Holds (nowInto q) :=
  now_correct.out q

theorem nowInto_reply (q : ClockOutput L) (s : Int) :
    (nowInto q (s, m)).1 = now s := rfl

/-- Covers no destination, readback at the destination and the frame elsewhere. -/
theorem nowInto_cell (q : ClockOutput L) (s : Int) (k : L) :
    (nowInto q (s, m)).2 k = if q.dest = some k then s else m k := by
  cases q with
  | mk dest => cases dest <;> simp [nowInto, runOut, OutParams.writes, commit, eq_comm]

end Silmaril.Numeric.JulianDate
