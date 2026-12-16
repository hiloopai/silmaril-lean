module

public import Silmaril.SSA.BasePreservation.AddressTest.Defs
import Silmaril.Proofs.SSA.BasePreservation.AddressTest.Reduction

/-!
# Testing unrestricted base weakening with one location

New proofs for Neel Krishnaswami's *ssa-v2*, base S2. See
`docs/projects/compilers/ssa-v2/comparisons/base-address-test.md`.
-/

public section

namespace SSA.BasePreservation.AddressTest

open Ref Nom SSA.Std SepAlg BaseStructure Escape CallDomain

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty} {l b : sig.LTy}
  {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ b}
  {r t : RTm (model N) Γ l .reg} {u v : RTm (model N) Γ l (.lab b)} {ε : Fx} {μ : Mode}
  {σ : Subst Γ Δ} {D U : Assn (model N) Δ} {Y : LTyR (model N) Δ b} {j : Site.J N}

/-! ## No new names on enabled environments -/

/-- No restriction on the proof, including each replacement nested in an effect change. -/
theorem transport (d : Proven j) (τ : Subst (ctx j) Δ) (h : Within 0 τ U) :
    Proven (restrict j τ U) :=
  Proofs.transport d τ U h

theorem within_zero_iff (he : U.Entails .emp) :
    Within 0 σ U ↔ ∀ δ, emp ∈ U.sat δ → supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ) :=
  Proofs.within_zero_iff he

/-- Test only environments inhabited at the desired input. Keep the original mode, exit and grade. -/
theorem point_reg (h : Proven (.reg μ L r P ε)) (hp : D.Entails (P.substS σ))
    (hs : ∀ δ, (D.sat δ).Nonempty → supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ)) :
    Proven (.reg μ (L.substS σ) (r.subst σ) D ε) :=
  Proofs.point_reg (Proofs.transport h) hp hs

/-- The region equation at the substituted stoup, even if substitution loses support elsewhere. -/
theorem point_eq (h : Proven (.eqReg L r t P)) (hp : D.Entails (P.substS σ))
    (hs : ∀ δ, (D.sat δ).Nonempty → supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ)) :
    Proven (.eqReg (L.substS σ) (r.subst σ) (t.subst σ) D) :=
  Proofs.point_eq (Proofs.transport h) hp hs

/-- Test only inhabited entries of the desired label type. -/
theorem point_lab (h : Proven (.lab μ L u M)) (hp : SubD (M.substS σ) Y)
    (hs : ∀ δ x, (Y.at δ x).Nonempty → supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ)) :
    Proven (.lab μ (L.substS σ) (u.subst σ) Y) :=
  Proofs.point_lab (Proofs.transport h) hp hs

/-- The pointwise guarantee includes label equations. -/
theorem point_eqLab (h : Proven (.eqLab L u v M)) (hp : SubD (M.substS σ) Y)
    (hs : ∀ δ x, (Y.at δ x).Nonempty → supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ)) :
    Proven (.eqLab (L.substS σ) (u.subst σ) (v.subst σ) Y) :=
  Proofs.point_eqLab (Proofs.transport h) hp hs

/-! ## Substitution using an unused argument -/

/-- One proof with an unused argument of sort A suffices. No pure term for the witness is needed. -/
theorem carry_reg (h : Proven (wk A (.reg μ L r P ε))) (hp : D.Entails (P.substS σ))
    (hs : ∀ δ, (D.sat δ).Nonempty → ∃ a : (model N).ty A, extra σ δ ⊆ supp a) :
    Proven (.reg μ (L.substS σ) (r.subst σ) D ε) :=
  Proofs.carry_reg (Proofs.transport h) hp hs

/-- Hide the support witness by the region equation existential rule. -/
theorem carry_eq (h : Proven (wk A (.eqReg L r t P))) (hp : D.Entails (P.substS σ))
    (hs : ∀ δ, (D.sat δ).Nonempty → ∃ a : (model N).ty A, extra σ δ ⊆ supp a) :
    Proven (.eqReg (L.substS σ) (r.subst σ) (t.subst σ) D) :=
  Proofs.carry_eq (Proofs.transport h) hp hs

/-- The witness can depend on the label entry. -/
theorem carry_lab (h : Proven (wk A (.lab μ L u M))) (hp : SubD (M.substS σ) Y)
    (hs : ∀ δ x, (Y.at δ x).Nonempty → ∃ a : (model N).ty A, extra σ δ ⊆ supp a) :
    Proven (.lab μ (L.substS σ) (u.subst σ) Y) :=
  Proofs.carry_lab (Proofs.transport h) hp hs

/-! ## Equivalent tests for individual judgments -/

theorem slot_reg :
    Proven (wk Endpoints.slot (.reg μ L r P ε)) ↔ Proven (wk Addr (.reg μ L r P ε)) :=
  Proofs.slot_reg

theorem slot_eq :
    Proven (wk Endpoints.slot (.eqReg L r t P)) ↔ Proven (wk Addr (.eqReg L r t P)) :=
  Proofs.slot_eq

theorem slot_lab :
    Proven (wk Endpoints.slot (.lab μ L u M)) ↔ Proven (wk Addr (.lab μ L u M)) :=
  Proofs.slot_lab

/-- Only the case of an address fresh for the old environment remains. -/
theorem fresh_eq (d : Proven (.eqReg L r t P)) :
    Proven (wk Addr (.eqReg L r t P)) ↔
      Proven (.eqReg (L.wk (A := Addr)) r.wk t.wk (P.wk.and Assn.fresh)) :=
  Proofs.fresh_eq d

/-- Only the case of an address fresh for the old environment remains. -/
theorem fresh_reg (d : Proven (.reg μ L r P ε)) :
    Proven (wk Addr (.reg μ L r P ε)) ↔
      Proven (.reg μ (L.wk (A := Addr)) r.wk (P.wk.and Assn.fresh) ε) :=
  Proofs.fresh_reg d

/-! ## Equivalent tests for unrestricted S2 -/

/-- It suffices to add one bare location to region equations. -/
theorem single_address :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
      (∀ {Γ l} {L : LTyR (model N) Γ l} {r t : RTm (model N) Γ l .reg} {P : Assn (model N) Γ},
        Proven (.eqReg L r t P) → Proven (wk Addr (.eqReg L r t P))) :=
  Proofs.single_address (N := N)

/-- The three ordinary weakened typings already imply the original comparison. -/
theorem before (s : Site N) (c : Proven (wk Addr s.produce)) (l : Proven (wk Addr s.left))
    (r : Proven (wk Addr s.right)) : Proven s.equation :=
  Proofs.before s c l r

/-- For one site, recheck only the fresh part of its live and callable core. -/
theorem core_iff (s : Site N) (c : Proven (wk Addr s.produce)) (l : Proven (wk Addr s.left))
    (r : Proven (wk Addr s.right)) :
    AlwaysLive (core s) ∧ Proven (wk Addr (core s).produce) ∧ Proven (wk Addr (core s).left) ∧
      Proven (wk Addr (core s).right) ∧
      (Proven (wk Addr s.equation) ↔ Proven (freshComparison (core s))) :=
  Proofs.withCore s c l r

/-- Quantify over the single-location test at live, callable replacement sites. -/
theorem weakening_iff : (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔ AddressComparisons N :=
  Proofs.weakening_iff (N := N)

/-- Every failure yields a failing site at the fixed location sort, even when the original sort was larger. -/
theorem failure (d : Proven j) {A : sig.Ty} (bad : ¬ Proven (wk A j)) :
    ∃ s : Site N, AlwaysLive s ∧ (∃ γ, (s.P.sat γ).Nonempty) ∧
      Proven (wk Addr s.produce) ∧ Proven (wk Addr s.left) ∧ Proven (wk Addr s.right) ∧
      Proven s.equation ∧ ¬ Proven (freshComparison s) ∧ ¬ Proven (wk Addr s.equation) :=
  Proofs.failure d bad

end SSA.BasePreservation.AddressTest
