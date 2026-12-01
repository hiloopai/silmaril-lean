module

public import Silmaril.Formats.Email.IMF.Wire.Body
public import Silmaril.Formats.Email.IMF.Wire.Framing

public section

namespace Silmaril.Proofs.Formats.Email.IMF.Wire

open Silmaril.Formats.Email.IMF
open FieldValues _root_.Silmaril.Formats.Email.IMF.Wire

private theorem breaks_ascii {b : UInt8} {l r : Nat} (h : b ∈ bareBreaks l r) : b ≤ 127 := by
  simp [bareBreaks] at h
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide

private theorem run_ascii {b : UInt8} {x : BodyRun} (hv : x.valid) (h : b ∈ x.source) : b ≤ 127 := by
  cases x with
  | crlf => simp [BodyRun.source] at h; rcases h with rfl | rfl <;> decide
  | run lf cr xs =>
    simp only [BodyRun.source, List.mem_append, List.mem_flatMap] at h
    rcases h with hb | ⟨⟨c, l, r⟩, hm, hc⟩
    · exact breaks_ascii hb
    · rcases List.mem_cons.mp hc with rfl | hb
      · have ok := List.all_eq_true.mp hv _ hm
        change (b == 0 || asciiChar .text b) = true at ok
        simp [asciiChar] at ok
        rcases ok with rfl | ⟨⟨⟨_, hb⟩, _⟩, _⟩
        · decide
        · exact hb
      · exact breaks_ascii hb

private theorem singleton_run (b : UInt8) (h : b ≤ 127) :
    ∃ r : BodyRun, r.source = [b] ∧ r.valid := by
  by_cases lf : b = 10
  · subst b; exact ⟨.run 1 0 [], rfl, rfl⟩
  by_cases cr : b = 13
  · subst b; exact ⟨.run 0 1 [], rfl, rfl⟩
  refine ⟨.run 0 0 [(b, 0, 0)], rfl, ?_⟩
  simp [BodyRun.valid, asciiChar, lf, cr, h]
  exact (em (b = 0)).imp_right UInt8.pos_iff_ne_zero.mpr

theorem obsBody_iff {s : Octets} : ObsBody s ↔ encoded .ascii s := by
  constructor
  · rintro ⟨rs, rfl, hv⟩
    apply List.all_eq_true.mpr
    intro b hb
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hb
    exact decide_eq_true (run_ascii (List.all_eq_true.mp hv _ hx) hm)
  · intro h
    induction s with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons b s ih =>
      obtain ⟨hb, hs⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨r, he, hv⟩ := singleton_run b (of_decide_eq_true hb)
      obtain ⟨rs, hrest, hvalid⟩ := ih hs
      exact ⟨r :: rs, by simp [he, hrest], by simp [hv, hvalid]⟩

end Silmaril.Proofs.Formats.Email.IMF.Wire
