module

public import Silmaril.SSA.WitnessCuts.Defs

@[expose] public section
namespace SSA.WitnessCuts.Proofs
open Ref SSA.Std BaseStructure BasePreservation.Escape RecordDerivations RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u v : RTm (model N) Γ l (.lab k)} {p q : Spine}

/-- Invert a constructor of an omitted term, including erased label
types that are existentially bound by a projection, let or loop. -/
local macro "invertOmission " a:ident : tactic => `(tactic|
  (obtain ⟨z, hz⟩ := $a:ident
   cases z <;> simp only [RTm.wk, RTm.ren] at hz <;> injection hz <;> subst_vars
   try simp only [heq_eq_eq] at *
   try subst_vars))

theorem of_fst {w : RTm (model N) Γ l (.lab (.prod k j))} (a : Omits (.fst w)) : Omits w := by
  cases Γ
  · trivial
  · invertOmission a
    exact ⟨_, rfl⟩

theorem of_snd {w : RTm (model N) Γ l (.lab (.prod k j))} (a : Omits (.snd w)) : Omits w := by
  cases Γ
  · trivial
  · invertOmission a
    exact ⟨_, rfl⟩

theorem of_pair {s : RTm (model N) Γ l (.lab j)} (a : Omits (.pair t s)) : Omits t ∧ Omits s := by
  cases Γ
  · exact ⟨trivial, trivial⟩
  · invertOmission a
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem of_slet {s : RTm (model N) Γ k (.lab j)} (a : Omits (.slet t s)) : Omits t ∧ Omits s := by
  cases Γ
  · exact ⟨trivial, trivial⟩
  · invertOmission a
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem of_fix {s : RTm (model N) Γ (.prod k j) (.lab j)} (a : Omits (.fix t s)) :
    Omits t ∧ Omits s := by
  cases Γ
  · exact ⟨trivial, trivial⟩
  · invertOmission a
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem clients_ren {Δ : Ctx sig} (ρ : Ren Γ Δ) (a : p.clients t) : p.clients (t.ren ρ) := by
  induction p generalizing l k with
  | leaf | independent => cases t <;> trivial
  | fst _ i | snd _ i => cases t <;> first | trivial | exact i a
  | pair _ _ i h => cases t <;> first | trivial | exact ⟨i a.1, h a.2⟩
  | slet _ _ i h | fix _ _ i h =>
    cases t <;> first | trivial | exact ⟨i a.1, h a.2.1, a.2.2.ren ρ⟩

theorem clients_of_nonallocating (p : Spine) (h : Nonallocating t) : p.clients t := by
  induction p generalizing l k with
  | leaf | independent => cases t <;> trivial
  | fst _ a | snd _ a =>
    obtain ⟨s, ok, rfl⟩ := h
    cases s <;> first | trivial | exact a ⟨_, ok, rfl⟩
  | pair _ _ a b =>
    obtain ⟨s, ok, rfl⟩ := h
    cases s <;> first | trivial | exact ⟨a ⟨_, ok.1, rfl⟩, b ⟨_, ok.2, rfl⟩⟩
  | fix _ _ a b | slet _ _ a b =>
    obtain ⟨s, ok, rfl⟩ := h
    cases s <;> first | trivial | exact ⟨a ⟨_, ok.1, rfl⟩, b ⟨_, ok.2, rfl⟩, ⟨_, ok.2, rfl⟩⟩

theorem spine_ren {Δ : Ctx sig} {i : sig.CTy} (t : RTm (model N) Γ l i) (ρ : Ren Γ Δ) :
    spine (t.ren ρ) = spine t := by
  induction t generalizing Δ <;> simp only [spine, RTm.ren, *]
  cases ‹sig.CTy› <;> simp only [spine, *]

end SSA.WitnessCuts.Proofs
