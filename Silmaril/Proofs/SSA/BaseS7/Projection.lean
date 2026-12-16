module

public import Silmaril.SSA.BaseS7.Defs

/-! One-sided typing in Neel Krishnaswami's *ssa-v2*, base assertion calculus.
New Silmaril proofs for S7. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.BaseS7.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard RuleCorrespondence SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {m : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}

local notation "E" => HeapTypicality.effects N
local notation "G" => baseSpecs N
local macro "ok" : term => `(by unfold Regular; decide)

variable {T : Specs (model N)}

private abbrev Core (c : Rule) := Regular c ∧ c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .thenReg ∧ c ≠ .thenLab

private theorem reduce {j : Judg (model N) E} (s : Structural E) (d : On T E Regular j) : On T E Core j := by
  refine mono (noThen s.sequencing (fun _ => s.represents) (noFrame s.frame d)) ?_
  rintro c (h | rfl | ⟨h, _⟩)
  · exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩
  · unfold Core Regular; decide
  · exact (h.elim (fun a => a.1.2.1 rfl) (fun a => a.1.2.2 rfl)).elim

private theorem keep {j : Judg (model N) E} (d : On T E Core j) : On T E Regular j :=
  mono d (fun _ h => h.1)

private def Projects (T : Specs (model N)) : Judg (model N) E → Prop
  | .lab (Γ := C) μ U t V => ∀ {k} (K : LTyR (model N) C k),
      On T E Regular (.lab μ (.prod U K) (t.ssubst (.fst .stoup)) V)
  | .reg (Γ := C) μ U r Q δ => ∀ {k} (K : LTyR (model N) C k),
      On T E Regular (.reg μ (.prod U K) (r.ssubst (.fst .stoup)) Q δ)
  | _ => True

private theorem projects {j : Judg (model N) E} (d : On T E Core j) : Projects T j := by
  induction d with
  | frameReg h | frameLab h | thenReg h | thenLab h | eqEffectReg h | eqEffectLab h | roInv h =>
    exact absurd h (by unfold Core Regular; decide)
  | stoup => exact fun K => .fst ok (.stoup ok)
  | narrowReg _ _ h ih => exact fun K => .narrowReg ok (ih K) (.prod h (SubD.refl K))
  | narrowLab _ _ h ih => exact fun K => .narrowLab ok (ih K) (.prod h (SubD.refl K))
  | exReg _ _ ih | exLab _ _ ih =>
    intro k K
    rule_by_tag SSA.BaseStructure.On
    · exact ok
    · rw [ssubst_wk]; exact ih K.wk
  | _ =>
    first
    | exact trivial
    | intro k K
      rule_by_tag SSA.BaseStructure.On <;>
        first | assumption | exact ok | apply keep; assumption |
          apply_assumption

theorem project (s : Structural E) {q : sig.LTy} (K : LTyR (model N) Γ q)
    {t : RTm (model N) Γ l (.lab k)} {M : LTyR (model N) Γ k}
    (d : On T E Regular (.lab m L t M)) :
    On T E Regular (.lab m (.prod L K) (t.ssubst (.fst .stoup)) M) :=
  projects (reduce s d) K

private abbrev Safe (c : Rule) := Regular c ∧ NoReplace c

/-- Retain regularity in the typing-only argument of typing_noReplace. -/
private theorem safe {j : Judg (model N) E} (d : On T E Regular j) : IsTyping j → On T E Safe j := by
  induction d with
  | eqEffectReg h => exact (h.2.1 rfl).elim
  | eqEffectLab h => exact (h.2.2 rfl).elim
  | _ =>
    intro ht
    first
    | exact False.elim ht
    | rule_by_tag SSA.BaseStructure.On <;> first
      | assumption
      | exact (show True → _ from by assumption) trivial
      | exact ⟨by assumption, by unfold NoReplace; decide⟩

theorem regular_wk (s : Structural E) {j : Judg (model N) E} (d : On T E Regular j)
    (ht : IsTyping j) (A : sig.Ty) : On T E Regular (wk A j) :=
  mono (weaken s.values (R := Safe) (by unfold Safe Regular NoReplace; decide)
    (fun _ => by unfold Safe Regular NoReplace; decide) (fun h => h.2 rfl) (safe d ht) A) (fun _ h => h.1)

end SSA.BaseS7.Proofs
