module

public import Silmaril.Proofs.SSA.RecordDerivations.Inputs

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref BasePreservation.Escape BaseStructure RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}

variable {Δ : Ctx sig} {ρ : Ren Γ Δ} {p : sig.CTy}

local macro "invertTerm " h:ident : tactic => `(tactic|
  (obtain ⟨g, e⟩ := $h
   cases g <;> simp only [RTm.ren, RTm.ssubst] at e <;> injection e <;> subst_vars
   try simp only [heq_eq_eq] at *
   try subst_vars))

def Image (ρ : Ren Γ Δ) (r : RTm (model N) Δ l p) := ∃ s : RTm (model N) Γ l p, s.ren ρ = r

/-- Stoup substitution preserves all the data-variable occurrences of its receiver. -/
theorem unplug (r : RTm (model N) Δ l p) (h : RTm (model N) Δ k (.lab l))
    (e : Image ρ (r.ssubst h)) : Image ρ r := by
  induction r generalizing Γ k with
  | stoup => exact ⟨.stoup, rfl⟩
  | top => exact ⟨.top, rfl⟩
  | fst _ ih =>
    invertTerm e
    obtain ⟨a, rfl⟩ := ih (ρ := ρ) h ⟨_, by assumption⟩
    exact ⟨.fst a, rfl⟩
  | snd _ ih =>
    invertTerm e
    obtain ⟨a, rfl⟩ := ih (ρ := ρ) h ⟨_, by assumption⟩
    exact ⟨.snd a, rfl⟩
  | pair _ _ ih ig =>
    invertTerm e
    obtain ⟨a, rfl⟩ := ih (ρ := ρ) h ⟨_, by assumption⟩
    obtain ⟨b, rfl⟩ := ig (ρ := ρ) h ⟨_, by assumption⟩
    exact ⟨.pair a b, rfl⟩
  | lam _ ih =>
    invertTerm e
    obtain ⟨a, rfl⟩ := ih (ρ := ρ.lift) h.wk ⟨_, by assumption⟩
    exact ⟨.lam a, rfl⟩
  | fix _ _ ih _ =>
    invertTerm e
    obtain ⟨a, rfl⟩ := ih (ρ := ρ) h ⟨_, by assumption⟩
    exact ⟨.fix a (by assumption), rfl⟩
  | app _ _ ih =>
    invertTerm e
    obtain ⟨a, rfl⟩ := ih (ρ := ρ) h ⟨_, by assumption⟩
    exact ⟨.app a (by assumption), rfl⟩
  | let_ _ _ ih =>
    invertTerm e
    obtain ⟨a, rfl⟩ := ih (ρ := ρ.lift) h.wk ⟨_, by assumption⟩
    exact ⟨.let_ (by assumption) a, rfl⟩
  | op _ _ _ ih =>
    invertTerm e
    obtain ⟨a, rfl⟩ := ih (ρ := ρ.lift) h.wk ⟨_, by assumption⟩
    exact ⟨.op (by assumption) (by assumption) a, rfl⟩
  | letpair _ _ ih =>
    invertTerm e
    obtain ⟨a, rfl⟩ := ih (ρ := ρ.lift.lift) h.wk.wk ⟨_, by assumption⟩
    exact ⟨.letpair (by assumption) a, rfl⟩
  | case _ _ _ ih ig =>
    invertTerm e
    obtain ⟨a, rfl⟩ := ih (ρ := ρ.lift) h.wk ⟨_, by assumption⟩
    obtain ⟨b, rfl⟩ := ig (ρ := ρ.lift) h.wk ⟨_, by assumption⟩
    exact ⟨.case (by assumption) a b, rfl⟩
  | abort _ =>
    invertTerm e
    exact ⟨.abort (by assumption), rfl⟩
  | slet _ _ ih _ =>
    invertTerm e
    obtain ⟨a, rfl⟩ := ih (ρ := ρ) h ⟨_, by assumption⟩
    exact ⟨.slet a (by assumption), rfl⟩
  | inhale _ _ _ ih =>
    invertTerm e
    obtain ⟨a, rfl⟩ := ih (ρ := ρ.lift) h.wk ⟨_, by assumption⟩
    exact ⟨.inhale (by assumption) (by assumption) a, rfl⟩
  | exhale _ _ _ ih =>
    invertTerm e
    obtain ⟨a, rfl⟩ := ih (ρ := ρ.lift) h.wk ⟨_, by assumption⟩
    exact ⟨.exhale (by assumption) (by assumption) a, rfl⟩
  | observe _ _ _ ih =>
    invertTerm e
    obtain ⟨a, rfl⟩ := ih (ρ := ρ.lift) h.wk ⟨_, by assumption⟩
    exact ⟨.observe (by assumption) (by assumption) a, rfl⟩
  | new _ ih =>
    invertTerm e
    obtain ⟨a, rfl⟩ := ih (ρ := ρ.lift) h.wk ⟨_, by assumption⟩
    exact ⟨.new a, rfl⟩
  | par _ _ _ _ _ ih =>
    invertTerm e
    obtain ⟨a, rfl⟩ := ih (ρ := ρ.lift.lift) h.wk.wk ⟨_, by assumption⟩
    exact ⟨.par (by assumption) (by assumption) a, rfl⟩

end SSA.RecordDerivations.Proofs
