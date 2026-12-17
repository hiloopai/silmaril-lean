module

public import Silmaril.SSA.RunCong.StandardLaws.Defs
import Silmaril.Proofs.SSA.RunCong.StandardLaws.Start

/-!
Fitting observers for Neel Krishnaswami's SC semantics in *ssa-v2*.
Independent Silmaril proofs, 17 December 2026.
-/

public section

namespace SSA.Pool

open Nom SepAlg
open scoped ProdAlg

universe u

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
  {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Tree S.R X}

/-- The owned state cannot fault at the first base operation. The quiet observer
and the zero-step run suffice. No frame property or progress axiom is needed. -/
theorem ValidRuns.first_step_of_hasStart (hs : HasStart S X sem D p)
    (hv : ValidRuns M sem Q (fun _ => ∅) D (Tree.thrF (Tree.bind (Tree.op ⟨k, v⟩) κ)) p) :
    M.step ⟨k, v⟩ p.1 ≠ none :=
  StandardLaws.first_step hs hv

end SSA.Pool

namespace SSA.Designated.SC

open SSA.Ref SSA.Designated.Ref Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {I : Model 𝔸 𝒟 W}
  {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- Exactly the fitting parts matter for typed pool equality, including the
return postcondition. Both validity and order quantify over fitting starts. -/
theorem PoolRelRuns.Reg.fitting_iff :
    PoolRelRuns.Reg L s s' (fitting P) ↔ PoolRelRuns.Reg L s s' P :=
  StandardLaws.reg_fitting

variable {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}

/-- A run-valid base prefix starting with an ordinary action has a defined
step on the owned state whenever the part admits a start. -/
theorem validRuns_act_inv {f : S.EOp} {a : I.ty (S.esrc f)} {κ : I.ty (S.etrg f) → I.T X}
    (hs : Pool.HasStart I.sig X T.sem D p)
    (hv : Pool.ValidRuns I.Mt T.sem Q (fun _ => ∅) D (Tree.thrF (Tree.bind (I.act f a) κ)) p) :
    I.mach.step ⟨f, a⟩ p.1 ≠ none :=
  StandardLaws.act_inv hs hv

/-- A run-valid base prefix starting with an observation at a fitting part
has a functional family and an owned substate in that family. -/
theorem validRuns_observe_inv {A : S.Ty} {F : Fam 𝔸 (I.ty A) W} {κ : I.ty A → I.T X}
    (hs : Pool.HasStart I.sig X T.sem D p)
    (hv : Pool.ValidRuns I.Mt T.sem Q (fun _ => ∅) D (Tree.thrF (Tree.bind (I.observe A F) κ)) p) :
    F.Functional ∧ ∃ e : I.ty A, p.1 ∈ SepAlg.star (F.sat e) Set.univ :=
  StandardLaws.observe_inv hs hv

end SSA.Designated.SC
