module

public import Silmaril.Proofs.SSA.BasePreservation.ProducerTest.Caller

/-! Reduce unrestricted S2 to single-exit, unframed comparisons.
The failure form records the ordinary weakened typing as well. -/

public section
namespace SSA.BasePreservation.ProducerTest.Proofs
open Ref Nom SSA.Std BaseStructure Escape Parameters
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {p : Code N Γ}
  {j : Site.J N} {A : sig.Ty}

theorem fresh_iff (d : Proven p.typing) :
    Proven (wk Addr (equation p)) ↔ Proven (fresh p) :=
  AddressTest.fresh_eq (before d)

theorem failure (d : Proven j) (bad : ¬ Proven (wk A j)) :
    ∃ (Γ : Ctx sig) (p : Code N Γ), Escaping p ∧ Proven p.typing ∧ Proven (wk Addr p.typing) ∧
      Proven (equation p) ∧ ¬ Proven (fresh p) := by
  obtain ⟨s, h, inh, c, l, r, _, _, no⟩ := AddressTest.failure d bad
  obtain ⟨x⟩ := Infinite.nonempty N
  have a : Proven s.produce := .conseq (.exReg c) (fun _ _ g => ⟨x, g⟩)
  have v : s.produce.Valid := Der.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ e => e.elim) a
  have esc : Escaping (code s) := by
    refine ⟨inh, ?_⟩
    rintro γ ⟨w, hw⟩ y b z hy hb
    exact Classical.byContradiction fun hn => (h γ w hw).2 ((Live.unbound_iff s v hw hy hb).mpr hn)
  refine ⟨s.Γ, code s, esc, a, c, before a, ?_⟩
  exact fun e => no (weaken s Addr ((fresh_iff (p := code s) a).mpr e) l r)

theorem weakening_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
      ∀ Γ (p : Code N Γ), Proven p.typing → Proven (wk Addr (equation p)) := by
  constructor
  · exact fun all _ _ d => all _ _ (before d)
  · intro test j A d
    by_contra bad
    obtain ⟨Γ, p, _, h, _, _, hn⟩ := failure d bad
    exact hn ((fresh_iff h).mp (test Γ p h))

theorem escaping_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
      ∀ Γ (p : Code N Γ), Escaping p → Proven p.typing → Proven (wk Addr p.typing) → Proven (fresh p) := by
  constructor
  · exact fun all _ _ _ d _ => (fresh_iff d).mp (all _ _ (before d))
  · intro test j A d
    by_contra bad
    obtain ⟨Γ, p, esc, h, c, _, hn⟩ := failure d bad
    exact hn (test Γ p esc h c)

theorem conservative_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
      ∀ j : Site.J N, Parameters.Checked j → Proven j := by
  constructor
  · intro all j h
    induction h with
    | infer _ hs _ ih => exact toDer (stepOn trivial (step_mono (fun _ h => toOn (ih _ h)) hs))
    | applyCode u _ _ _ _ _ c l r => exact call u (subst_of_weaken (fun B => all _ B (before c)) u.args) l r
  · exact fun eliminate _ A h => eliminate _ ((Checked.of_base h).weaken A)

end SSA.BasePreservation.ProducerTest.Proofs
