module

public import Silmaril.SSA.RestrictiveExits.Uniform.Defs

/-! # Selecting laws in Neel Krishnaswami’s outer threaded equations

New Silmaril proof system parameter for the unmodified *ssa-v2* rules
at `80df7eaef18731316a51ccf036a32b6eb662b033`. See
`NOTICES/KrishnaswamiSSA`. The tag set is generated from `CLaw` itself.
 -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Outer

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m n : S.LTy} {p : S.CTy}

derive_rule_set CLaw as Law, LawOn

deriving instance DecidableEq for Law

/-- Keep every schema except these four that can cancel thread
or lock operations. In particular, keep the typed fork-past law. -/
def exchanges (c : Law) : Prop :=
  c ≠ .forkJoin ∧ c ≠ .forkFirst ∧ c ≠ .newlockDestroy ∧ c ≠ .acquireRelease

instance : DecidablePred exchanges := fun c =>
  inferInstanceAs (Decidable (c ≠ .forkJoin ∧ c ≠ .forkFirst ∧ c ≠ .newlockDestroy ∧ c ≠ .acquireRelease))

variable {E : CEffAlg T}

/-- Change just the equation flag. Typing judgments are unchanged. -/
def inner : CJudg T E → CJudg T E
  | .eqReg _ L r s P => .eqReg false L r s P
  | .eqLab _ L t u M => .eqLab false L t u M
  | j => j

/-- Close all pinned typings and inner equations under the original
non-law rules and the selected *outer* law instances. The selection
never limits typing premises or inner equations, even inside a law. -/
inductive Der (Sg : Specs I) (E : CEffAlg T) (Ax : CAx T) (allow : Law → Prop) :
    CJudg T E → Prop
  | base {j} : CDer Sg E Ax (inner j) → Der Sg E Ax allow j
  | step {X : CJudg T E → Prop} {c : CRule} {j} :
      c ≠ .law → CStep Sg E Ax X c j → (∀ i, X i → Der Sg E Ax allow i) → Der Sg E Ax allow j
  | law {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r s : CTm T Γ l .reg}
      {P : CAssn T Γ} {ε δ : E.E Γ} :
      LawOn E Ax (CDer Sg E Ax) allow true L r s P →
      CDer Sg E Ax (.reg .part L r P ε) → CDer Sg E Ax (.reg .part L s P δ) →
      Der Sg E Ax allow (.eqReg true L r s P)

end Silmaril.SSA.RestrictiveExits.Outer
