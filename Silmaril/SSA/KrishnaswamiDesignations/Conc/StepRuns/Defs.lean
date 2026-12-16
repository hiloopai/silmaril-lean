module

public import Silmaril.SSA.KrishnaswamiRunSafety.Conc.StepRuns.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyOpX.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Step.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/StepRuns.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {l : S.LTy}

/-- Validity on runs in the partial mode, for any postcondition of the calculus: `SafeP` with
validity on runs for safety. -/
def _root_.SSA.Designated.SC.ValidP (Post : PostL T l) (D : Finset 𝔸) (c : T.Tr (I.lab l))
    (q : LPart 𝔸 W T.Fml) : Prop :=
  _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => postP Post q.2) (fun _ => ∅) D c q.1

/-- Safety gives validity on runs. -/
theorem _root_.SSA.Designated.SC.SafeP.validP {Post : PostL T l} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : SafeP Post D c q) : ValidP Post D c q :=
  Machine.SafeDRev.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl) h

/-! ## The clauses of an action and of `observe` -/

variable (T) in
/-- Validity on runs of SC in the partial mode, as a relation of the safety interface: a holding
is a part of the calculus, as for `scPart`.  This is the relation alone; its laws are not
collected here. -/
def scRuns : SafeRel T where
  Rs := LPart 𝔸 W T.Fml
  er := id
  Kn D q := supp q.1 ⊆ D
  safe := ValidP

end Ref

end SSA.Designated
