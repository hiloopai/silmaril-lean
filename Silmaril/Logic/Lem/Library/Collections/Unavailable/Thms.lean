module

public import Silmaril.Logic.Lem.Library.Collections.Unavailable.Extrema
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Thms
public import Silmaril.Logic.Lem.Library.Collections.Catalog.Logical

/-! # Coverage and non-interference of unbound collection specifications -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Unavailable
open Elaboration

variable {t : Surface.Target}

/-- The original policy covers unqualified comparisons only. Unavailable
extrema have a separate policy, guarded by their complete class prefix. -/
theorem eligible_iff (o : Op) (prover : t = .hol ∨ t = .isabelle) :
    eligible t o = true ↔ o.needs t = .foreign ∧ o ≠ .findMin ∧ o ≠ .findMax ∧ o ≠ .ordered := by
  rcases prover with rfl | rfl <;> cases o <;> decide +kernel

theorem count (prover : t = .hol ∨ t = .isabelle) :
    (catalog.filter (eligible t)).length = 24 := by
  rcases prover with rfl | rfl <;> decide +kernel

theorem candidate_missing {D} {lib : Supply D} {s d o} (h : candidate lib t s d = some o) :
    eligible t o = true ∧ lib o = none := by
  unfold candidate at h
  split at h <;> simp_all [Option.bind_eq_some_iff, guard]

theorem preserves {w v s d p} (h : (rules t).declaration w s d p v) :
    v = w ∧ p.values = [] ∧ p.families = [] ∧ Elaboration.Unavailable.Effect t s d.val p := by
  obtain ⟨record, eq⟩ := h
  cases d; cases record; exact ⟨eq, rfl, rfl, .spec (by assumption)⟩

theorem checked {w v s span x ascii ty p}
    (h : (rules t).declaration w s ⟨span, .spec x ascii ty⟩ p v) :
    ascii = none ∧ ∃ o sig, eligible t o = true ∧ s.key x.val = o.slot.key ∧
      SpecifiesIn s.visible ty sig ∧ sig.scheme = o.slot.profile.plain ∧
      p = Elaboration.Unavailable.specPub x.val none sig ∧
      v.lookup o.slot.key = none ∧ v.familyAt o.slot.key = none := by
  obtain ⟨record, rfl⟩ := h
  cases record with
  | spec o on key _ _ src eq hv hf => exact ⟨rfl, o, _, on, key, src, eq, rfl, hv, hf⟩

/-- For any combined policy and checked chain, an unavailable publication
excludes both constants and numeric specializations in every prior world. -/
theorem absent {w v reg fs} (b : Build t reg w fs) {s d sig x} {o : Op}
    (job : Job.install s d (Elaboration.Unavailable.specPub x none sig) ∈ b.files.jobs)
    (key : s.key x = o.slot.key) (separated : b.separated) (prior : Extension v b.world) :
    v.lookup o.slot.key = none ∧ v.familyAt o.slot.key = none := by
  obtain ⟨_, _, _, _, _, _, mem⟩ := b.unavailableSpec job (x := x) (ascii := none) (sig := sig) rfl
  exact b.noImplementation separated (key ▸ mem) prior

/-- Recover the exact class profile and the parameter names. The
independent origin rule checks the source and projected requirements. -/
theorem Extrema.checked {w s x ascii ty p}
    (h : Extrema t w s (.spec x ascii ty) p) :
    ascii = none ∧ ∃ o info sig, extremum t o = true ∧ Origin t s info o (.spec x none ty) ∧
      sig.scheme = o.slot.profile.plain ∧ p = Elaboration.Unavailable.qualifiedPub x.val sig ∧
      w.lookup o.slot.key = none ∧ w.familyAt o.slot.key = none := by
  cases h with
  | spec o on src _ eq hv hf => exact ⟨rfl, o, _, _, on, src, eq, rfl, hv, hf⟩

theorem Extrema.retained {w s dst id xs rhs p}
    (h : Extrema t w s (.directive (.termRep dst .function id xs rhs)) p) :
    ∃ o pr, extremum t o = true ∧ s.visible.Resolves (components id) o.slot.key ∧
      s.exports.unavailable o.slot.key = some o.slot.profile.plain ∧
      printer? t o.slot.key = some pr ∧ matchesSite t s id xs rhs o.slot pr = true ∧
      p = Lists.publication o.slot.key ∧ w.lookup o.slot.key = none ∧ w.familyAt o.slot.key = none := by
  cases h with
  | printer o on _ key sig rep shape _ hv hf => exact ⟨o, _, on, key, sig, rep, shape, rfl, hv, hf⟩

end Silmaril.Logic.Lem.Library.Collections.Unavailable
