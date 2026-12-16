module

public import Silmaril.SSA.KrishnaswamiGuarded.Conc.Step.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.SafetyOpX.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNode.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/StepRuns.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

@[expose] public section

namespace SSA.Guarded

open _root_.SSA.Ref

open _root_.SSA.Guarded.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {Γ : Ctx S} {l : S.LTy}

/-- Validity on runs in the partial mode, for any postcondition of the calculus: `SafeP` with
validity on runs for safety. -/
def _root_.SSA.Guarded.SC.ValidP (Post : PostL T l) (D : Finset 𝔸) (c : T.Tr (I.lab l))
    (q : LPart 𝔸 W T.Fml) : Prop :=
  _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => postP Post q.2) (fun _ => ∅) D c q.1

/-- Safety gives validity on runs. -/
theorem _root_.SSA.Guarded.SC.SafeP.validP {Post : PostL T l} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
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

end SSA.Guarded
