module

public import Silmaril.SSA.CalculiTranslations.Defs
public import Silmaril.SSA.Krishnaswami.EEC.DualEqv.Thms

import Silmaril.Proofs.SSA.CalculiTranslations.Purity

/-! # Pure syntax and substitution
New proofs for Neel Krishnaswami’s *ssa-v2* sequential calculi. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.CalculiTranslations

variable {S : Sig} {ε : Eff} {Γ : Ctx S} {A : S.Ty}

/-- Syntactic purity is exactly retypability at the pure effect, with literal subsumption. -/
theorem effectFree_iff (a : Tm S ε Γ A) :
    effectFree a = true ↔ ∃ v : Tm S .pure Γ A, a = v.up :=
  Proofs.effectFree_iff a

/-- The call-by-value embedding preserves and reflects the structural test. -/
theorem embedding_purity (a : Tm S ε Γ A) : a.E.isPure = effectFree a :=
  Proofs.embedding_purity a

/-- The first-order types are precisely the image of the data embedding. -/
theorem isData_iff {B : Type} (a : EEC.VTy B) :
    isData a = true ↔ ∃ d, EEC.ofTy d = a :=
  Proofs.isData_iff a

/-- Proofs §7.2. Substitution destroys purity even though let-β still discards the value. -/
theorem substitution_breaks_purity (S : Sig) (P : EEC.CTy S.Base) :
    (ignoreMap S P).isPure = true ∧
      ((ignoreMap S P).subst₁ (expandMap S P)).isPure = false ∧
      EEC.CEq EEC.Side.pure ((ignoreMap S P).subst₁ (expandMap S P)) .stoup :=
  Proofs.substitution_breaks_purity S P

open EEC in
/-- Krishnaswami's counterexample in `EEC/DualEqv` (proofs §7.5).
Linear application fails the syntactic purity test. After dualization the
aborting argument discards the application by stoup substitution. -/
theorem dual_does_not_reflect_purity (S : Sig) (P : EEC.CTy S.Base) :
    ∃ t : Cmp S [.zero] (some P) P, t.isPure = false ∧ t.dc.isPure = true := by
  let t : Cmp S [.zero] (some P) P := .lapp (.llam (.stoup (P := P))) (.abort (.var .z))
  exact ⟨t, rfl, by simp [t, Cmp.dc, Cmp.ssubst, Cmp.isPure, EEC.Val.dv, EEC.Val.isPure]⟩

end SSA.CalculiTranslations
