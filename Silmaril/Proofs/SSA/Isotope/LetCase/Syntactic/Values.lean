module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Values.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Associator

/-! # Proofs: products of pure terms

Projections of a pure pair compute (`pair_fst`, `pair_snd`), and a pure term
of product type is the pair of its projections (`pure_eta`). The latter rests
on `surjective_pairing`, proved with pure `letBeta`, `pairBeta`, `pairEta`
and `bindLetPair` only: a variable of product type equals the pair of its
projections.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.ValueProofs

open Silmaril.Isotope.LetCase.LocallyNameless (HasType Tm Pure)
open AssociatorProofs (pair_subst pair_as_let_left)

local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- Type a concrete structural term by its constructors. -/
local macro "tc" : tactic => `(tactic| repeat (first | exact HasType.bv | exact HasType.unit | apply HasType.pair | apply HasType.let₁ | apply HasType.let₂))

theorem pair_fst {T X Y : τ} {a b : Tm Empty Φ 1}
    (ha : HasType Φ Γ₀ (.snoc .nil T) a X) (hb : HasType Φ Γ₀ (.snoc .nil T) b Y)
    (hpa : Pure pe a) (hpb : Pure pe b) :
    Eqv pe Γ₀ (.snoc .nil T) (.let₁ (.pair a b) (Tm.underBinder fstTm)) a X := by
  have e1 : Eqv pe Γ₀ (.snoc .nil T) (.let₁ (.pair a b) (Tm.underBinder fstTm))
      (.let₂ (.pair a b) (.bv 1)) X :=
    .ax (.structural (.letBeta (.pair hpa hpb)))
      (.let₁ (.pair ha hb) (HasType.underBinder fstTm_hasType)) (.let₂ (.pair ha hb) (.bv (ι := 1)))
  exact e1.trans (pair_subst pe ha hb (.bv (ι := 1)) hpa hpb)

theorem pair_snd {T X Y : τ} {a b : Tm Empty Φ 1}
    (ha : HasType Φ Γ₀ (.snoc .nil T) a X) (hb : HasType Φ Γ₀ (.snoc .nil T) b Y)
    (hpa : Pure pe a) (hpb : Pure pe b) :
    Eqv pe Γ₀ (.snoc .nil T) (.let₁ (.pair a b) (Tm.underBinder sndTm)) b Y := by
  have e1 : Eqv pe Γ₀ (.snoc .nil T) (.let₁ (.pair a b) (Tm.underBinder sndTm))
      (.let₂ (.pair a b) (.bv 0)) Y :=
    .ax (.structural (.letBeta (.pair hpa hpb)))
      (.let₁ (.pair ha hb) (HasType.underBinder sndTm_hasType)) (.let₂ (.pair ha hb) .bv)
  have e2 : Eqv pe Γ₀ (.snoc .nil T) (.let₂ (.pair a b) (.bv 0)) (Tm.instantiate (Tm.lift b) a) Y :=
    pair_subst pe ha hb (.bv (ι := 0)) hpa hpb
  rw [InitialProofs.instantiate_lift] at e2
  exact e1.trans e2

/-- **Surjective pairing for variables.** -/
theorem surjective_pairing {n : Nat} {β : BoundCtx τ n} {X Y : τ} :
    Eqv pe Γ₀ (β.snoc (product X Y)) (.bv 0)
      (.pair (.let₂ (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.bv 0)) : Tm Empty Φ (n + 1)) (product X Y) := by
  let P := product X Y
  let Γ1 := β.snoc P
  let Γ3 := (Γ1.snoc X).snoc Y
  -- the pair of projections, sequenced
  have r1 : Eqv pe Γ₀ Γ1 (.pair (.let₂ (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.bv 0)) : Tm Empty Φ (n + 1))
      (.let₁ (.let₂ (.bv 0) (.bv 1)) (.pair (.bv 0) (.let₂ (.bv 1) (.bv 0)))) P :=
    pair_as_let_left pe (by tc) (by tc) (.let₂ .bv .bv)
  have r2 : Eqv pe Γ₀ Γ1
      (.let₁ (.let₂ (.bv 0) (.bv 1)) (.pair (.bv 0) (.let₂ (.bv 1) (.bv 0))) : Tm Empty Φ (n + 1))
      (.let₂ (.bv 0) (.let₁ (.bv 1) (.pair (.bv 0) (.let₂ (.bv 3) (.bv 0))))) P :=
    .ax (.sequencing (.bindLetPair _ _ _)) (by tc) (by tc)
  have r3 : Eqv pe Γ₀ Γ3 (.let₁ (.bv 1) (.pair (.bv 0) (.let₂ (.bv 3) (.bv 0))) : Tm Empty Φ (n + 3))
      (.pair (.bv 1) (.let₂ (.bv 2) (.bv 0))) P :=
    .ax (.structural (.letBeta .bv)) (by tc) (by tc)
  -- the duplicate destructuring is eliminated through a fresh pure binder
  let D : Tm Empty Φ (n + 2) := .let₂ (.bv 0) (.pair (.bv 1) (.let₂ (.bv 2) (.bv 0)))
  have hD : HasType Φ Γ₀ (Γ1.snoc P) D P := by tc
  have s1 : Eqv pe Γ₀ Γ1 (.let₁ (.bv 0) D)
      (.let₂ (.bv 0) (.pair (.bv 1) (.let₂ (.bv 2) (.bv 0)))) P :=
    .ax (.structural (.letBeta .bv)) (.let₁ .bv hD) (by tc)
  have s2 : Eqv pe Γ₀ Γ1 (.let₁ (.let₂ (.bv 0) (.pair (.bv 1) (.bv 0))) D) (.let₁ (.bv 0) D) P :=
    .let₁ (.ax (.structural (.pairEta _)) (.let₂ .bv (.pair (.bv (ι := 1)) .bv)) .bv) (.refl hD)
  let D' : Tm Empty Φ (n + 4) := .let₂ (.bv 0) (.pair (.bv 1) (.let₂ (.bv 2) (.bv 0)))
  have hD' : HasType Φ Γ₀ (Γ3.snoc P) D' P := by tc
  have hpXY : HasType Φ Γ₀ Γ3 (.pair (.bv 1) (.bv 0)) P := .pair (.bv (ι := 1)) .bv
  have s3 : Eqv pe Γ₀ Γ1 (.let₁ (.let₂ (.bv 0) (.pair (.bv 1) (.bv 0))) D)
      (.let₂ (.bv 0) (.let₁ (.pair (.bv 1) (.bv 0)) D')) P :=
    .ax (.sequencing (.bindLetPair _ _ _)) (.let₁ (.let₂ .bv hpXY) hD) (.let₂ .bv (.let₁ hpXY hD'))
  have s4 : Eqv pe Γ₀ Γ3 (.let₁ (.pair (.bv 1) (.bv 0)) D')
      (.let₂ (.pair (.bv 1) (.bv 0)) (.pair (.bv 1) (.let₂ (.pair (.bv 3) (.bv 2)) (.bv 0)))) P :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ hpXY hD') (by tc)
  have s5 : Eqv pe Γ₀ ((Γ3.snoc X).snoc Y)
      (.let₂ (.pair (.bv 3) (.bv 2)) (.bv 0) : Tm Empty Φ (n + 5)) (.bv 2) Y :=
    pair_subst pe (A := X) (B := Y) (by tc) (by tc) (by tc) .bv .bv
  have s6 : Eqv pe Γ₀ Γ3
      (.let₂ (.pair (.bv 1) (.bv 0)) (.pair (.bv 1) (.bv 2)) : Tm Empty Φ (n + 3))
      (.pair (.bv 1) (.bv 0)) P :=
    pair_subst pe (A := X) (B := Y) (by tc) (by tc) (by tc) .bv .bv
  have s7 : Eqv pe Γ₀ Γ1 (.let₂ (.bv 0) (.pair (.bv 1) (.bv 0)) : Tm Empty Φ (n + 1)) (.bv 0) P :=
    .ax (.structural (.pairEta _)) (by tc) .bv
  have inner : Eqv pe Γ₀ Γ3 (.let₁ (.pair (.bv 1) (.bv 0)) D') (.pair (.bv 1) (.bv 0)) P :=
    s4.trans ((LocallyNameless.Equiv.let₂ (.refl (by tc))
      (.pair (.refl .bv) s5)).trans s6)
  have back : Eqv pe Γ₀ Γ1 (.bv 0) (.let₂ (.bv 0) (.pair (.bv 1) (.let₂ (.bv 2) (.bv 0)))) P :=
    s7.symm.trans ((LocallyNameless.Equiv.let₂ (.refl .bv) inner).symm.trans
      (s3.symm.trans (s2.trans s1)))
  exact back.trans (r1.trans (r2.trans (LocallyNameless.Equiv.let₂ (.refl .bv) r3))).symm

/-- **Product eta for pure terms.** A pure term of product type is the pair of
its projections. -/
theorem pure_eta {T X Y : τ} {c : Tm Empty Φ 1}
    (hc : HasType Φ Γ₀ (.snoc .nil T) c (product X Y)) (hpc : Pure pe c) :
    Eqv pe Γ₀ (.snoc .nil T) c
      (.pair (.let₁ c (Tm.underBinder fstTm)) (.let₁ c (Tm.underBinder sndTm))) (product X Y) := by
  have k1 : Eqv pe Γ₀ (.snoc .nil T) (.let₁ c (.bv 0)) c (product X Y) :=
    .ax (.structural (.letEta _)) (.let₁ hc .bv) hc
  have k2 : Eqv pe Γ₀ (.snoc .nil T) (.let₁ c (.bv 0))
      (.let₁ c (.pair (.let₂ (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.bv 0)))) (product X Y) :=
    .let₁ (.refl hc) (surjective_pairing pe)
  have hpr : HasType Φ Γ₀ ((BoundCtx.nil.snoc T).snoc (product X Y))
      (.pair (.let₂ (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.bv 0))) (product X Y) := by tc
  have k3 : Eqv pe Γ₀ (.snoc .nil T)
      (.let₁ c (.pair (.let₂ (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.bv 0))))
      (.pair (.let₂ c (.bv 1)) (.let₂ c (.bv 0))) (product X Y) :=
    .ax (.structural (.letBeta hpc)) (.let₁ hc hpr) (.pair (.let₂ hc (.bv (ι := 1))) (.let₂ hc .bv))
  have k4 : Eqv pe Γ₀ (.snoc .nil T) (.let₁ c (Tm.underBinder fstTm)) (.let₂ c (.bv 1)) X :=
    .ax (.structural (.letBeta hpc)) (.let₁ hc (HasType.underBinder fstTm_hasType))
      (.let₂ hc (.bv (ι := 1)))
  have k5 : Eqv pe Γ₀ (.snoc .nil T) (.let₁ c (Tm.underBinder sndTm)) (.let₂ c (.bv 0)) Y :=
    .ax (.structural (.letBeta hpc)) (.let₁ hc (HasType.underBinder sndTm_hasType)) (.let₂ hc .bv)
  exact k1.symm.trans (k2.trans (k3.trans (.pair k4.symm k5.symm)))

end Silmaril.Isotope.LetCase.Syntactic.ValueProofs
