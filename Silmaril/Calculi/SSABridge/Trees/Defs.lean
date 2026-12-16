module

public import Silmaril.Calculi.SSABridge.Parallel.Defs
public import Silmaril.SSA.Isotope.LetParIter.Thms

/-! # Interpreting LetParIter in Neel Krishnaswami's tree models

Use the native interpreter with the source model's own scheduling operation.
No parallel-pairing equations are imposed on the scheduler.
-/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Parallel

open Isotope.Semantics
open SSA (Tree)

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} (I : SSA.Ref.Model N S W)

/-- Native and intrinsic type codes denote the same set. -/
theorem carrier (A : S.Ty) : I.ty A = Ty.denote I.base (typeCode A) := by
  induction A <;> simp [SSA.Ref.Model.ty, SSA.Ref.TyDen, typeCode, Ty.denote, *]

def pack {A : S.Ty} (a : I.ty A) : Ty.denote I.base (typeCode A) :=
  cast (carrier I A) a

/-- Preserve the identity of every leaf and action of the tree. -/
def packTree {A : S.Ty} (t : I.T (I.ty A)) : I.T (Ty.denote I.base (typeCode A)) :=
  cast (congrArg I.T (carrier I A)) t

/-- Convert nested products into the native positional environment. -/
def environment : {Γ : SSA.Ctx S} → I.env Γ → BoundEnv (Ty.denote I.base) (context Γ)
  | [], _, i => Fin.elim0 i
  | _ :: _, γ, i => BoundEnv.snoc (environment γ.1) (pack I γ.2) i

/-- The underlying return and bind operations of `SSA.Tree.contMonad`. -/
@[instance_reducible] noncomputable def treeMonad : Monad I.T where
  pure := Tree.ret
  bind := Tree.bind

noncomputable def instructions : InstructionModel (Ty.denote I.base) (Op S) I.T where
  eval
    | .pure p, x => Tree.ret (pack I (I.pop p (cast (carrier I (S.psrc p)).symm x)))
    | .imp f, x => packTree I (I.act f (cast (carrier I (S.esrc f)).symm x))

/-- Feedback uses the source least fixed point, including silent divergence. -/
noncomputable def control : Isotope.Parallel.Control .iter (Ty.denote I.base) I.T where
  sum _ _ _ := Equiv.refl _
  zero _ := Equiv.refl _
  loop _ := Tree.dagger

/-- Native evaluation with the original interleaving operation. -/
noncomputable def evalWith {Φ : Type} [HasTy Φ (Ty S.Base)]
    (J : InstructionModel (Ty.denote I.base) Φ I.T) {n : Nat} {β : Isotope.BoundCtx (Ty S.Base) n}
    {c : Isotope.LetParIter.Tm Empty Φ n} {A : Ty S.Base} (d : Isotope.Parallel.Derivation Φ .nil β c A)
    (ρ : BoundEnv (Ty.denote I.base) β) : I.T (Ty.denote I.base A) :=
  letI := treeMonad I
  d.denote (Ty.denote I.base) J I.sch.inter (control I) (fun x => x.elim) ρ

/-- Use the actions and pure operations of the original signature. -/
noncomputable abbrev evaluate {n : Nat} {β : Isotope.BoundCtx (Ty S.Base) n}
    {c : Code S n} {A : Ty S.Base} (d : Isotope.Parallel.Derivation (Op S) .nil β c A)
    (ρ : BoundEnv (Ty.denote I.base) β) : I.T (Ty.denote I.base A) :=
  evalWith I (instructions I) d ρ

/-- Interpret the last argument slot exactly when the source is a label. -/
noncomputable def source {Γ : SSA.Ctx S} {L : S.LTy} :
    {P : S.CTy} → SSA.Ref.RTm I Γ L P → I.env (P.ext Γ) → I.T (I.lab L)
  | .reg, r, γ => r.den γ
  | .lab _, t, γ => t.den γ.1 γ.2

end Silmaril.Calculi.SSABridge.Parallel
