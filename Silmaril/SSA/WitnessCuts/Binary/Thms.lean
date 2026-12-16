module

public import Silmaril.SSA.WitnessCuts.Binary.Defs
import Silmaril.Proofs.SSA.WitnessCuts.Binary.Traces

/-! # Binary record meet across independent stoup and loop equations

New proofs for **Neel Krishnaswami**'s *ssa-v2*, base §1.9.
The [guide](README.md) describes which inferences can be combined.
-/

public section
namespace SSA.WitnessCuts.Binary
open Ref SSA.Std RecordDerivations BasePreservation.Escape
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)} {p q : Spine}

/-- Erase the index, including each use of the original simulation rule. -/
theorem Chain.derive (d : Chain p L t u M) : Proven (.eqLab L t u M) :=
  Proofs.deriveChain d

theorem Match.flip (h : Match p q t u) : Match p q u t :=
  Proofs.match_flip h

/-- Meet two independently derived label equations, even at different
stoups. No shared intermediate program or recursive invariant is needed. -/
theorem Chain.join (d : Chain p L t u M) (e : Chain q K t u V) (h : Match p q t u) :
    Proven (.eqLab (L.meet K) t u (M.meet V)) :=
  Proofs.combine d e h (Proofs.bound_left L K) (Proofs.bound_right L K)

/-- Original §1.9 conclusion. Projections, products, stoup lets, fix
congruence and identity simulations can be interleaved with transitivity. -/
theorem Chain.meet (d : Chain p L t u M) (e : Chain q L t u V) (h : Match p q t u) :
    Proven (.eqLab L t u (M.meet V)) :=
  Proofs.combine d e h (.id _) (.id _)

/-- Two existing paths can even stop decomposing at different depths. -/
theorem meet_paths (d : Path p L t u M) (e : Path q L t u V) (h : Match p q t u) :
    Proven (.eqLab L t u (M.meet V)) :=
  (Chain.path d).meet (.path e) h

/-- The structural and congruence inferences in the two proofs align
automatically. The client test on either single endpoint suffices. -/
theorem meet (d : Outer Congruence (.eqLab L t u M)) (e : Outer Congruence (.eqLab L t u V))
    (h : (spine t).clients t ∨ (spine u).clients u) : Proven (.eqLab L t u (M.meet V)) :=
  Proofs.automatic d e h

/-- One ordinary nonallocating endpoint, with no termination or
determinism restriction. The other endpoint can use any instructions. -/
theorem meet_nonallocating (d : Outer Congruence (.eqLab L t u M)) (e : Outer Congruence (.eqLab L t u V))
    (h : Nonallocating t ∨ Nonallocating u) : Proven (.eqLab L t u (M.meet V)) :=
  meet d e (h.imp (fun a => a.clients _) (fun b => b.clients _))

end SSA.WitnessCuts.Binary
