module

public import Silmaril.SSA.Refinement.Uniform.Observer.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolUnifEq.Thms

/-!
# Closed labels for a progressing SC counterexample

Extends Silmaril’s `LocalPoolUniformity.Labels` to designated syntax with a silent loop.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Labels

open _root_.SSA.Ref _root_.SSA.Designated.SC _root_.SSA.Designated.Ref

noncomputable section

noncomputable abbrev equality := EqSem.pool thr equivariant noInvent w1 localAct

noncomputable abbrev key : language.LTy := .arr (.base ())
noncomputable abbrev unit : language.LTy := .arr .unit

/-- Own just the counter in the base world. Thread tokens and the
obligation token are unrestricted. No effect guarantees are required. -/
noncomputable def counter (A : language.Ty) : LTyR thr.parts [] (.arr A) :=
  .arr A ⟨fun _ => {q | ∃ i, q.1.1 = writer i}, fun π _ _ ⟨i, hi⟩ =>
    ⟨i, (congrArg (π • ·) hi).trans (Subtype.ext (Prod.ext (NomSepAlg.smul_emp π) rfl))⟩⟩ Fx.none

noncomputable abbrev M := counter (.base ())
noncomputable abbrev K := counter .unit

/-- A fork transfers the freshly issued cell to a divergent child. -/
noncomputable def cellAtKey {Γ} : FmlIn thr (.base () :: Γ) :=
  ⟨fun γ => .inr γ.2, fun _ _ => rfl, 0, fun _ => rfl⟩

noncomputable def impossible {Γ} : FmlIn thr Γ := ⟨fun _ => done, fun _ _ => rfl, 0, fun _ => rfl⟩

/-- Loop silently forever, using only the stoup and feedback. -/
noncomputable def child {Γ} {ξ : Comp Γ} : CTm thr Γ ξ unit .reg :=
  .app (.fix .stoup (.snd .stoup) : CTm thr Γ ξ unit (.lab unit)) .unit

/-- The exit continuation is the identity. -/
noncomputable def exit : CTm thr [] (Comp.all9BA []) unit (.lab unit) := .stoup

/-- Send every input name to unit. -/
noncomputable def erase : CTm thr [] (Comp.all9BA []) unit (.lab key) := .lam (.app .stoup .unit)

/-- Request by the input key and feed back the fresh key, skipping the fork handle. -/
noncomputable def source : CTm thr [] (Comp.all9BA []) (.prod unit key) (.lab key) :=
  .lam (.op true (.inr (.var .z))
    (.fork cellAtKey impossible child (.app (.snd .stoup) (.var (.s .z)))))

/-- Request without a key and feed back unit. -/
noncomputable def target : CTm thr [] (Comp.all9BA []) (.prod unit unit) (.lab unit) :=
  .lam (.op true (.inl .unit)
    (.fork cellAtKey impossible child (.app (.snd .stoup) .unit)))

noncomputable abbrev roundL := source.ssubst (.pair (.fst .stoup) (erase.ssubst (.snd .stoup)))
noncomputable abbrev roundR := erase.ssubst target
noncomputable abbrev feedbackL := CTm.fix exit source
noncomputable abbrev feedbackR := erase.ssubst (.fix exit target)

end

end Labels

end SSA.Refinement.Uniform
