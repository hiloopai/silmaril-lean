module

public import Silmaril.SSA.BaseRuleRepair.Arrow.Thms
public import Silmaril.SSA.BaseRuleRepair.Variant.Thms
public import Silmaril.SSA.BaseRuleRepair.Reset.Thms
public import Silmaril.SSA.BasePreservation.Endpoints.Thms

/-!
# Exact criteria at standard heap effects

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.5, 4.9, 4.11 and proof §§1.8–1.9.
See `NOTICES/KrishnaswamiSSA`. Assume an empty region axiom table.
-/

public section

namespace SSA.BaseRuleRepair.Proofs

open Ref Nom BaseStructure BasePreservation Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Sg : Specs (Std.model 𝔸)}
  {Γ : Ctx Std.sig} {l k j j' : Std.sig.LTy} {A : Std.sig.Ty}
  {L : LTyR (Std.model 𝔸) Γ l} {K : LTyR (Std.model 𝔸) Γ k} {J' : LTyR (Std.model 𝔸) Γ j'}
  {P Q Q' : Assn (Std.model 𝔸) (A :: Γ)} {v w : RTm (Std.model 𝔸) Γ l (.lab (.arr A))}
  {s : RTm (Std.model 𝔸) Γ l (.lab k)} {t : RTm (Std.model 𝔸) Γ (.prod k j) (.lab j)}
  {t' : RTm (Std.model 𝔸) Γ (.prod k j') (.lab j')} {h : RTm (Std.model 𝔸) Γ j' (.lab j)}
  (ha : ∀ {Δ b} X (x y : RTm (Std.model 𝔸) Δ b .reg) U, ¬ Sg.ax X x y U)

local notation "D" => Der Sg (HeapTypicality.effects 𝔸)
include ha

/-- Given the pointwise equation, only the two label typings remain. -/
theorem arrow_iff (φ : Fx)
    (eq : D (.eqReg L.wk (.app v.wk (.var .z)) (.app w.wk (.var .z)) P)) :
    D (.eqLab L v w (.arr A P φ)) ↔
    D (.lab .part L v (.arr A P .none)) ∧ D (.lab .part L w (.arr A P .none)) := by
  refine ⟨fun d => Endpoints.label ha d, ?_⟩
  rintro ⟨ht, hu⟩
  obtain ⟨a, b⟩ := Endpoints.region ha eq
  exact .effEqLab (arrow_ext ht hu a b eq) rfl rfl

/-- The reset equation at the stronger assertion is derivable exactly
when the new reset is partially typable. -/
theorem ignores_iff (hq : Silmaril.SSA.FixIgnores.Precise Q) (e : Q'.Entails Q)
    (eq : D (.eqLab L v (hv Q v) (inv P Q))) :
    D (.eqLab L v (hv Q' v) (inv P Q')) ↔ D (.lab .part L (hv Q' v) (inv P Q')) := by
  obtain ⟨a, b⟩ := Endpoints.label ha eq
  exact ⟨fun d => (Endpoints.label ha d).2, fun c => ignores_weaken (heapSubst 𝔸) hq e a b c eq⟩

/-- Given the decreasing body, other three typings and contracted square,
the right endpoint typing is necessary and sufficient for simulation. -/
theorem variant_iff {O : Std.sig.Ty} {N : LTyR (Std.model 𝔸) (O :: Γ) j}
    (ρ : (Std.model 𝔸).ty O → (Std.model 𝔸).ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (wf : WellFounded ρ)
    (smaller : D (.lab .part (.prod K.wk (N.lower ρ hρ)) t.wk N))
    (hs : D (.lab .part L s K)) (ht' : D (.lab .part (.prod K J') t' J'))
    (hh : D (.lab .part J' h N.ex))
    (square : D (.eqLab (.prod K J')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') N.ex)) :
    D (.eqLab L (.fix s t) (h.ssubst (.fix s t')) N.ex) ↔
    D (.lab .part L (h.ssubst (.fix s t')) (N.ex.set .none)) := by
  refine ⟨fun d => (Endpoints.label ha d).2, fun hu => ?_⟩
  obtain ⟨hx, hz⟩ := Endpoints.label ha square
  apply variant_ungraded ρ hρ wf (erase smaller) (erase hs) (erase ht') (erase hh) _ _ _ square
  · simpa only [LTyR.set_set] using erase hx
  · simpa only [LTyR.set_set] using erase hz
  · simpa only [LTyR.set_set] using erase hu

end SSA.BaseRuleRepair.Proofs
