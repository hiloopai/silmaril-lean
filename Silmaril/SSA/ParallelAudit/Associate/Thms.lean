module

public import Silmaril.SSA.Krishnaswami.Par.SeqDiv.Thms
public import Silmaril.SSA.Krishnaswami.Par.Spawn.Thms
import Silmaril.Proofs.SSA.ParallelAudit.Associate

/-! **Neel Krishnaswami**, *ssa-v2*, `lab-assertions-par.md` §10.4.
New Silmaril proofs for rebracketing a sequentialized parallel tree.
The observations compare the same initial world. No fairness or locality
assumption is needed.
-/

public section

universe u

namespace SSA.Machine

open Nom SepAlg
open scoped Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {D : Finset 𝔸} {a : Tree S.R X} {b : Tree S.R Y} {c : Tree S.R Z} {w : W}

variable (s : M.Sched)

/-- Rebracketing preserves divergence with an accumulating fresh-name bound. -/
theorem Sched.divD_inter_assoc (hI : M.NoInvent) (g : Known D a b w) (hc : Supports (↑D : Set 𝔸) c) :
    M.DivD D (s.inter (s.inter a b) c) w ↔ M.DivD D (s.inter a (s.inter b c)) w :=
  ParallelProofs.divD_inter_assoc s hI g hc

/-- Rebracketing preserves unbounded divergence in both directions. -/
theorem Sched.diverges_inter_assoc (hE : M.Equivariant) (hI : M.NoInvent)
    (g : Known D a b w) (hc : Supports (↑D : Set 𝔸) c) :
    M.Diverges (s.inter (s.inter a b) c) w ↔ M.Diverges (s.inter a (s.inter b c)) w :=
  ParallelProofs.diverges_inter_assoc s hE hI g hc

/-- The restricted results agree under reassociation of the triple. -/
theorem Sched.exitsTo_inter_assoc (hE : M.Equivariant) (g : Known D a b w) (hc : Supports (↑D : Set 𝔸) c)
    (B : Finset 𝔸) (x : X) (y : Y) (z : Z) (v : W) :
    M.ExitsTo (s.inter (s.inter a b) c) w (Res.mk B (((x, y), z), v)) ↔
      M.ExitsTo (s.inter a (s.inter b c)) w (Res.mk B ((x, (y, z)), v)) :=
  ParallelProofs.exitsTo_inter_assoc s hE g hc B x y z v

/-- A finite fault is reachable under either bracketing iff it is reachable under the other. -/
theorem Sched.faults_inter_assoc (hE : M.Equivariant) (g : Known D a b w) (hc : Supports (↑D : Set 𝔸) c) :
    M.Faults (s.inter (s.inter a b) c) w ↔ M.Faults (s.inter a (s.inter b c)) w :=
  ParallelProofs.faults_inter_assoc s hE g hc

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- Even after reassociating the result, the trees of choices can differ. -/
theorem Sched.inter_assoc_ne :
    (s.inter (s.inter (⊥ : Tree S.R X) (⊥ : Tree S.R Y)) (⊥ : Tree S.R Z)).bind
      (fun p => Tree.ret (p.1.1, (p.1.2, p.2))) ≠
    s.inter (⊥ : Tree S.R X) (s.inter (⊥ : Tree S.R Y) (⊥ : Tree S.R Z)) :=
  ParallelProofs.inter_assoc_ne s

/-- Three spawns return differently bracketed residual children.
Open sequencing is not associative as a tree equation (§10.6). -/
theorem Sched.seqS_assoc_ne :
    let t := Sched.spawnR 𝔸 (⊥ : Tree S.R PUnit.{u + 1})
    s.seqS (s.seqS t fun _ => t) (fun _ => t) ≠ s.seqS t (fun _ => s.seqS t fun _ => t) :=
  ParallelProofs.seqS_assoc_ne s

end SSA.Machine
