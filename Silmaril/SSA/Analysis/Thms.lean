module

public import Silmaril.SSA.Analysis.Defs

/-! # From checked local entailments to all reachable prefixes -/

@[expose] public section

namespace Silmaril.SSA.Analysis

variable {P : Type} {F : Flow P} {I J : Predicate F} {p : P} {s : F.State p}

/-- Each finite prefix ends in the certified invariant, including prefixes of
nonterminating executions. No solver or iteration hypothesis appears here. -/
theorem reachable_sound (h : Checked F I) (r : Reachable F p s) : I p s := by
  induction r with
  | start hs => exact h.entry hs
  | next e _ st ih => exact h.edge e ih st

/-- Apply a local query to a certified fact at a reachable point. -/
theorem Checked.query (h : Checked F I) {Q : F.State p → Prop}
    (entails : ∀ s, I p s → Q s) (r : Reachable F p s) : Q s :=
  entails s (reachable_sound h r)

/-- Independently checked analyses of the same execution accumulate by
conjunction. Both premises remain visible to downstream queries. -/
theorem Checked.and (a : Checked F I) (b : Checked F J) :
    Checked F (fun p s => I p s ∧ J p s) where
  entry h := ⟨a.entry h, b.entry h⟩
  edge e {_ _} h st := ⟨a.edge e h.1 st, b.edge e h.2 st⟩

variable {A : P → Type} [Domain F.State A] {T : Transfer F A} {x : Assignment A}

/-- Reusable semantic evidence discharges the concrete proof obligations. -/
theorem Postfixed.checked [OrderSound F.State A] (h : Postfixed T x) (valid : T.Sound) :
    Checked F (meaning F x) where
  entry hs := OrderSound.weaken h.entry (valid.seed hs)
  edge e {_ _} hs st := OrderSound.weaken (h.edge e) (valid.next e _ hs st)

variable [∀ p, DecidableRel (Domain.le (S := F.State) (A := A) p)]

/-- Exact reflection of the inequalities, including edges into joins and loops. -/
theorem check_iff (es : Edges F) (T : Transfer F A) (x : Assignment A) :
    check es T x = true ↔ Postfixed T x := by
  rw [check, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1, fun e => h.2 e (es.complete e)⟩,
    fun h => ⟨h.entry, fun e _ => h.edge e⟩⟩

/-- The convenient entry point for executable analyses. -/
theorem check_sound [OrderSound F.State A] {es : Edges F} (valid : T.Sound)
    (ok : check es T x = true) : Checked F (meaning F x) :=
  ((check_iff es T x).mp ok).checked valid

/-- Return the unchanged proposal with a kernel-checkable certificate, or reject it. -/
def validate? [OrderSound F.State A] (es : Edges F) (valid : T.Sound) (x : Assignment A) :
    Option {y : Assignment A // Checked F (meaning F y)} :=
  if h : check es T x = true then some ⟨x, check_sound valid h⟩ else none

namespace Values

variable {α β : Type} {a b : Values α} {v : α}

theorem weaken (h : a.le b) (hv : a.allows v) : b.allows v := by
  cases a <;> cases b <;> simp_all [le, allows]

theorem join_allows : (a.join b).allows v ↔ a.allows v ∨ b.allows v := by
  cases a <;> cases b <;> simp [join, allows]

theorem map_allows (f : α → β) (h : a.allows v) : (a.map f).allows (f v) := by
  cases a with
  | unknown => trivial
  | known xs => exact List.mem_map.mpr ⟨v, h, rfl⟩

end Values

instance {S V : P → Type} {read : (p : P) → S p → V p} : OrderSound S (Observed read) where
  weaken h hv := Values.weaken h hv

end Silmaril.SSA.Analysis
