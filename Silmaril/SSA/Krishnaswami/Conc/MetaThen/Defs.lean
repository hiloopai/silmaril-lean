module

public import Silmaril.SSA.Krishnaswami.Conc.MetaStoup.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaThen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (S13) `then` is admissible (notes/concurrent/theorems.md 6.1, proofs-syntax.md)

A judgement derivable with the rules `then` is derivable without them: for every set of rules `R`,

```
CDerOn Sg 𝓔 Ax R j   →   CDerOn Sg 𝓔 Ax (R without thenReg and thenLab, with sub-effect) j
```

* `CRule.NoThen R`: the rules of `R` other than the two rules `then`, with `sub-effect`; where `R`
  has `eq-effect`, with the rules `eff` of equations.
* `CJudg.ThenOK`: what the induction proves of a judgement: it is derivable, and, for a typing, it
  is derivable with `δ` after the effects of the stoup, of the type and of the region.  At
  `eq-effect` the equation of the premise is needed at the stoup type `L · δ`: it is the equation at
  `L`, by the rule `eff`.
* `CDerOn.thenOK`: the induction.  `CDerOn.then_reg`, `CDerOn.then_lab`: `then`, as an admissible rule of
  the system without it.
* `CDerOn.noThen`: **(S13)**.  `cDer_iff_noThen`: for all the rules.
* `CDerOn.ssubst_reg_of_noRoInv`, `CDerOn.ssubst_lab_of_noRoInv`: **(S4)** with (S13) first, as the notes
  have it: substitution for the stoup, for a derivation without `ro-inv`.
  `CDerOn.ssubst_eqReg_of_noRoInv`, `CDerOn.ssubst_eqLab_of_noRoInv`: for equations.

**What it uses of the effect algebra.**  With (S2):

```
(F2)        1 ≤ ε                                        at abort and at ⊥
(F2)        g · (ε · δ) ≤ (g · ε) · δ                    at each rule with a generator, at then and
                                                         at ro-inv
(F2)        ε · δ ∨ ε' · δ ≤ (ε ∨ ε') · δ                at case
(F2)        · is monotone                                at sub-effect
(F2), (F7)  ⟨fork⟩ · (ε_c ∥ ε · δ) ≤ (⟨fork⟩ · (ε_c ∥ ε)) · δ    at fork
(F5)        π(ε · δ) iff π(ε) and π(δ)                   at ⇒-intro, at then and at ro-inv
```

(F5) is used in both directions because the effect of a label is its meaning, an `Fx`, and the
effect of a region is an element of the algebra: the type of `λx. r` has the meaning of `ε · δ`,
where `then` asks the meaning of `ε` and that of `δ`.  So the only rule added is `sub-effect`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

theorem _root_.SSA.Fx.both_le_both {φ φ' : Fx} (h : φ.le φ') (δ : Fx) :
    (φ.both δ).le (φ'.both δ) :=
  Fx.le_iff.2 fun _ hπ => Fx.has_both.2 ⟨h.has (Fx.has_both.1 hπ).1, (Fx.has_both.1 hπ).2⟩

theorem _root_.SSA.Fx.both_assoc (a b c : Fx) : (a.both b).both c = a.both (b.both c) := by
  simp only [Fx.both, and_assoc]

theorem _root_.SSA.Fx.both_both_right (a b c : Fx) :
    (a.both b).both c = (a.both c).both (b.both c) := by
  show Fx.mk _ _ _ = Fx.mk _ _ _
  congr 1 <;> exact propext and_and_right

namespace LTyR

@[simp] theorem seq_prod {l m : S.LTy} (L : LTyR I Γ l) (M : LTyR I Γ m) (φ : Fx) :
    (LTyR.prod L M).seq φ = .prod (L.seq φ) (M.seq φ) := rfl

end LTyR

variable {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

/-- The rules of `R` other than the two rules `then`, with `sub-effect`; and, where `R` has a rule
`eq-effect`, with the two rules `eff` of equations. -/
def CRule.NoThen (R : CRule → Prop) (c : CRule) : Prop :=
  (R c ∧ c ≠ .thenReg ∧ c ≠ .thenLab) ∨ c = .subEffectReg ∨
    ((R .eqEffectReg ∨ R .eqEffectLab) ∧ (c = .effReg ∨ c = .effLab))

/-- What (S13) says of a judgement: it is derivable with the rules `R`, and, for a typing, so is
the judgement with `δ` after its effects.  An equation has no effect of its own, and does not
depend on those of its label types (the rule `eff`). -/
def CJudg.ThenOK (Sg : Specs I) (Ax : CAx T) (R : CRule → Prop) : CJudg T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) ∧
      ∀ δ : 𝓔.E Γ, CDerOn Sg 𝓔 Ax R (.reg μ (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ))
  | .lab (Γ := Γ) μ L t M => CDerOn Sg 𝓔 Ax R (.lab μ L t M) ∧
      ∀ δ : 𝓔.E Γ, CDerOn Sg 𝓔 Ax R (.lab μ (L.seq (𝓔.fx δ)) t (M.seq (𝓔.fx δ)))
  | .eqReg b L r r' P => CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P)
  | .eqLab b L t t' M => CDerOn Sg 𝓔 Ax R (.eqLab b L t t' M)

end Ref

end SSA
