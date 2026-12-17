module

public import Silmaril.SSA.LoopConversion.Labels.Defs

import Silmaril.Proofs.SSA.LoopConversion.Labels

/-! Loop simulation with the designated label typings and run equality. -/

public section
namespace SSA.LoopConversion.Labels

open Nom SepAlg Machine Designated.SC Designated.Ref
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'}
  {e : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}

/-- A single outcome bounds the set of returning pairs. -/
theorem Single.finite (det : Single J h) : FiniteResults J h :=
  fun γ x w ow => Set.Subsingleton.finite fun _ ex _ ex' =>
    (Res.eq_of_mk_eq_mk_empty ((det γ x w ow).exits_eq ex ex')).1

include he hi hw hl

/-- Partial validity provides solo safety and backedge preservation. -/
theorem body (pr : Private t) (vt : CValidLab (.prod K J) t J) (γ : I.env Γ) :
    Body I.Mt (supp γ) (Owned J γ) (base t γ) :=
  Proofs.body he hi hw hl pr vt γ

/-- Use an independent termination proof when the label has a partial typing. -/
theorem conversion (pr : Private h) (vh : CValidLab J' h J)
    (ends : ∀ γ x w, Owned J γ x w → ¬ I.Mt.Diverges (base h γ x) w) (γ : I.env Γ) :
    Conversion I.Mt (supp γ) (Owned J γ) (Owned J' γ) (base h γ) :=
  Proofs.conversion he hi hw hl pr vh ends γ

/-- Total validity supplies termination of the base conversion. -/
theorem total (pr : Private h) (vh : CValidLabT J' h J) (γ : I.env Γ) :
    Conversion I.Mt (supp γ) (Owned J γ) (Owned J' γ) (base h γ) :=
  Proofs.total he hi hw hl pr vh γ

/-- The standard deterministic input effect fixes the full outcome of the base projection. -/
theorem single_of_det (hv : CEffLab (EffSem.std he hi hw hl) L e K)
    (det : ∀ x, (K.fx x).has .det) : Single K e :=
  Proofs.single_of_det he hi hw hl hv det

/-- Total local conversions on machines with finite nominal step sets
need no extra effect test to bound the number of results. -/
theorem finite_of_steps (steps : ∀ a w O, I.Mt.step a w = some O → O.Finite)
    (ph : Private h) (vh : CValidLabT J' h J) : FiniteResults J h :=
  fun γ x w ow => finite_exits steps ((total he hi hw hl ph vh γ).ends x w ow)

/-- Case (c) for typed labels in the five-test pool semantics. The common
exit may use thread formers. The test for an empty token part applies
only to the original entry. No condition on keeping input names is needed. -/
theorem onRuns (h0 : ∀ a w, I.Mt.step a w ≠ some ∅)
    (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
    (vu : CValidLab (.prod K J') u J') (vh : CValidLabT J' h J)
    (pt : Private t) (pu : Private u) (ph : Private h)
    (empty : UniformDer.AdmitsEmpty J) (results : FiniteResults J h ∨ Single J t)
    (sq : UniformDer.Square (PoolOrders.SC.EqSem.pool T he hi hw hl) K J J' t u h) :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L (.fix e t) (h.ssubst (.fix e u)) J :=
  Proofs.onRuns he hi hw hl h0 ve vt vu vh pt pu ph empty results sq

/-- With immediate backedges the square is automatic. The conversion
may have many outcomes, since the original round is deterministic. -/
theorem immediate (h0 : ∀ a w, I.Mt.step a w ≠ some ∅)
    (ve : CValidLab L e K) (vh : CValidLabT J' h J) (ph : Private h)
    (empty : UniformDer.AdmitsEmpty J) :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L
      (.fix e (.snd .stoup)) (h.ssubst (.fix e (.snd .stoup))) J :=
  Proofs.immediate he hi hw hl h0 ve vh ph empty

end SSA.LoopConversion.Labels
