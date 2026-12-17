module

public import Silmaril.SSA.Refinement.UniformSwap.Branching.Thms
public import Silmaril.SSA.Refinement.UniformReserve.Orbit.Thms

/-!
# Single-thread schedules at two inputs of the same projected value

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.Ref.UniformSwap

open _root_.SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg Pool.PoolTraces.History
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

/-- A single-thread observer test distinguishing a label from itself.
Both inputs admit the same part and obligation and have the same
projected image. The observer may know both atoms. Every finite
history matches both ways, but only one input sustains marks. -/
def SeparatesSwap (M : LTyR T.parts Γ m) (u : CTm T Γ ξ l (.lab m))
    (h : CTm T Γ ξ m' (.lab m)) : Prop :=
  ∃ γ x q y a b,
    let x' := FinPerm.swap a b • x
    q ∈ M.at γ x ∧ q ∈ M.at γ x' ∧ h.den γ x = Tree.ret y ∧ h.den γ x' = Tree.ret y ∧
    a ∈ supp x ∧ a ∉ supp γ ∪ supp y ∪ supp q.1 ∧ b ∉ supp γ ∪ supp x ∪ supp q.1 ∧
    ∃ (D : Finset A) (E : Pool.Env A W T.Fml (I.lab l)) (_ : MulAction (FinPerm A) E.Q)
      (z : E.Q) (i : A) (U : Tbl A W T.Fml) (o : Option T.Fml),
      let σ := Cfg.one U i (u.den γ x) q.1 o
      let σ' := Cfg.one U i (u.den γ x') q.1 o
      insert b (supp γ ∪ supp x ∪ supp q.1) ⊆ D ∧ Start E D U i q.1 o z ∧ Fits T.sem σ (E.part z) ∧
      FiniteInclusion I.Mt T.sem E D σ σ' z ∧ FiniteInclusion I.Mt T.sem E D σ' σ z ∧
      (∃ r, Marked I.Mt T.sem (D, σ, z) r) ∧ ¬ Infs I.Mt T.sem E D σ' z

end SSA.Designated.Ref.UniformSwap
