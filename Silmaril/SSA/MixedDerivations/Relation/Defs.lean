module

public import Silmaril.SSA.MixedDerivations.Control.Defs
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.SafetyNode.Thms
public import Silmaril.SSA.MixedSafety.Relabel.Defs

/-! Interpret Neel Krishnaswami's typed trees on the mixed atomic
stage. Only thread and lock transfers use the interpretation of
closed formulas. The pool holds no proof resources. -/

noncomputable section
@[expose] public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open SSA.Guarded.Ref
open scoped ProdAlg Pointwise

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : Interpretation 𝔸 S (State 𝔸 F)} (T : ThrModel I)
  (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)) (app : F → Val 𝔸 → T.Fml)

abbrev machine := (parts 𝔸 F I.ty).restrict (ghostMap I.ty (State 𝔸 F) f).withView

abbrev clauses := pullFamily (ghostMap I.ty (State 𝔸 F) f) (atFamG I.ty (meaning T.sem) app)

/-- The holding judgement of the mixed stage on the source signature. -/
abbrev relation : SafeRel T where
  Rs := RA.View 𝔸 × LPart 𝔸 (Atomic.CMem 𝔸 F) T.Fml
  er ρ := (project ρ.2.1, ρ.2.2)
  Kn D ρ := Known D ρ.1 ρ.2.1
  safe A D c ρ := Held (machine f) (meaning T.sem) (clauses T f app) A D ρ.1 c ρ.2.1 ρ.2.2

/-- Application of an atomic protocol family respects renaming. -/
def AppEquiv : Prop :=
  ∀ (π : FinPerm 𝔸) q v, app (π • q) (π • v) = π • app q v

/-- On functional families every licensed logical witness survives
cell erasure at the same reply. This is weaker than requiring
`NoCell` on all licensed families. -/
def Observations (I : Interpretation 𝔸 S (State 𝔸 F)) : Prop :=
  ∀ A P, I.Observable A P → P.Functional → Visible P

end Silmaril.SSA.MixedDerivations
