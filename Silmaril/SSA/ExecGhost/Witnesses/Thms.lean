module

public import Silmaril.SSA.ExecGhost.Witnesses.Defs
import Silmaril.Proofs.SSA.ExecGhost.Witnesses

/-! # Witnesses for the hypotheses of S12 in Neel Krishnaswami's calculus -/

public section

namespace SSA.ExecGhost

open Nom Ref Machine Pool SepAlg
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} (T : ThrModel I)

theorem leak_rejected (A : S.Ty) (P : Assn I [A]) :
    eraseScoped (leak T A P) (.all []) = none := rfl

theorem loop_separated : Separated (observeLoop T) (.all []) :=
  Proofs.loop_separated T

theorem false_separated : Separated (observeFalse T) (.all []) :=
  Proofs.false_separated T

/-- The erased program is a tail call with no intervening action. -/
theorem loop_bottom : erasedTree (observeLoop T) (.all []) (loop_separated T) () = ⊥ :=
  Proofs.loop_bottom T

/-- This loop satisfies partial safety for every postcondition. -/
theorem loop_safe (D : Finset 𝔸) (k : Part 𝔸 W T.Fml)
    (Q : Finset 𝔸 → Set (I.lab (.arr .unit) × Part 𝔸 W T.Fml)) :
    I.Mt.SafeD T.sem Q (fun _ => ∅) D ((observeLoop T).den ()) k :=
  Proofs.loop_safe T D k Q

/-- Even from a whole with no initial tokens this program can diverge
in the original resource pool. No observation premise is assumed. -/
theorem loop_diverges (hE : I.mach.Equivariant) (m : 𝔸) (w : W) :
    DivG I.Mt T.sem emp {m} (Cfg.closed m ((observeLoop T).den ()) (w, emp)) :=
  Proofs.loop_diverges T hE m w

/-- No finite observation-prefix relation can erase this region. -/
theorem loop_unbounded (exec : (actSigOf S I.base).Kind → Prop) (u : Thread 𝔸 I.sig (I.lab (.arr .unit))) :
    ¬ Erases (kinds exec) (Tree.forget ((observeLoop T).den ())) u :=
  Proofs.loop_unbounded T exec u

/-- Separation and the action test alone cannot justify erasing an
observation with an unsatisfiable predicate. The removed step faults. -/
theorem invalid_observation_counterexample (hE : I.mach.Equivariant) (w : W) :
    Admits (executable I (fun _ => True)) True (observeFalse T) ∧
    I.Mt.withSched.Faults (run (St.init (Tree.forget ((observeFalse T).den ())))) w ∧
    ¬ I.Mt.withSched.Faults (run (St.init (erasedTree (observeFalse T) (.all []) (false_separated T) ()))) w :=
  Proofs.invalid_observation_counterexample T hE w

end SSA.ExecGhost
