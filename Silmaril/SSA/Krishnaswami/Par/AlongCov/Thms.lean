module

public import Silmaril.SSA.Krishnaswami.Par.AlongIter.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.AlongCov

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/AlongCov.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Runs beside the environment that does nothing (notes/concurrent/model.md 5.8)

`ARuns` of `Par/Along.lean` is a run beside an environment to a configuration, and `ADiv` a
divergence of the thread with the environment at one state.  Beside the environment that does
nothing (`Env.triv` of `Par/AlongNom.lean`) these are the runs in one frame.

* `ARuns.of_ret`, `asys_ret`: a run of `ret z` is moves of the environment, and every tree with
  the same part has them.
* `ReachesAv.runs`, `ARuns.reaches_triv`: the runs to a configuration.
* `ADiv.diverges_triv`: the divergences.

The runs and `;` are in `Par/AlongSeq.lean`, the rounds of a loop in `Par/AlongIter.lean`, the
environment that stands still (`Env.still`) and the carrying of a run to another environment in
`Par/AlongNom.lean`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W}

/-- A run of `ret z` is moves of the environment. -/
theorem ARuns.of_ret {D : Finset 𝔸} {c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} {z : X} (r : M.ARuns E D (Tree.ret z) h q B N c' h' q') :
    c' = Tree.ret z ∧ h' = h ∧ B = ∅ :=
  ARuns.proof_of_ret r

/-- The runs of `ret z` are moves of the environment: every tree with the same part has
them. -/
theorem asys_ret {Y : Type u} [Nominal 𝔸 Y] (z : X) (t : Tree S.R Y) :
    Sys.Sim (M.asys E) (M.asys E) (fun (s : Finset 𝔸 × Tree S.R X × W × E.Q)
      (s' : Finset 𝔸 × Tree S.R Y × W × E.Q) =>
      s.2.1 = Tree.ret z ∧ s' = (s.1, t, s.2.2.1, s.2.2.2)) :=
  proof_asys_ret z t

/-! ## The environment that does nothing -/

/-- A run in one frame whose names avoid those known and shown is a run beside the environment
that does nothing. -/
theorem ReachesAv.runs {D : Finset 𝔸} {c c' : Tree S.R X} {w w' : W}
    (r : M.ReachesAv D c w c' w') :
    ∀ {D' : Finset 𝔸} (q : (Env.triv 𝔸 W).Q), D' ⊆ D →
      ∃ B, M.ARuns (Env.triv 𝔸 W) D' c w q B ∅ c' w' q :=
  @ReachesAv.proof_runs 𝔸 _ _ S W _ _ _ M X _ D c c' w w' r

/-- A run beside the environment that does nothing is a run in one frame. -/
theorem ARuns.reaches_triv {D : Finset 𝔸} {c c' : Tree S.R X} {w w' : W}
    {q q' : (Env.triv 𝔸 W).Q} {B N : Finset 𝔸}
    (r : M.ARuns (Env.triv 𝔸 W) D c w q B N c' w' q') : M.Reaches c w c' w' :=
  ARuns.proof_reaches_triv r

/-- A divergence beside the environment that does nothing is a run in one frame that
diverges. -/
theorem ADiv.diverges_triv {D : Finset 𝔸} {c : Tree S.R X} {w : W}
    {q : (Env.triv 𝔸 W).Q} (hd : M.ADiv (Env.triv 𝔸 W) D c w q) :
    M.Diverges c w :=
  ADiv.proof_diverges_triv hd

end Machine

end SSA
