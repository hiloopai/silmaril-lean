module

public import Silmaril.SSA.LocalOutcomes.Framing.Thms
public import Silmaril.SSA.Krishnaswami.Run.Prefix.Thms
import Silmaril.Proofs.SSA.LocalOutcomes.Composition

/- New proofs for Neel Krishnaswami’s ssa-v2, §§6.4–6.5 of lab-assertions-theory.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.LocalOutcomes

open Nom SepAlg Machine
open scoped Pointwise

universe u

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- Returning a value is local at any resource. -/
theorem local_ret (x : X) (h : W) : LocalAt M (Tree.ret x) h :=
  Proofs.local_ret x h

/-- Pure divergence is local. -/
theorem local_bot (h : W) : LocalAt M (⊥ : Tree S.R X) h :=
  Proofs.local_bot h

/-- A successful primitive step has exactly the given nominal exits and
no divergence. An empty step set remains empty. -/
theorem out_op {a : S.Act} {w : W} {O : Set (Res 𝔸 (S.R a × W))}
    (st : M.step a w = some O) : M.out (Tree.op a) w = some (some '' O) :=
  Proofs.out_op st

/-- The port's step-level locality suffices wherever the action does not fault. -/
theorem of_localAct (hE : M.Equivariant) {a : S.Act} {h : W}
    (ha : M.LocalAct a) (hf : M.step a h ≠ none) : LocalAt M (Tree.op a) h :=
  Proofs.of_localAct hE ha hf

/-- Sequencing preserves locality. The postcondition connects the owned parts
even when a run has fresh names and there are several possible successors. -/
theorem local_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c : Tree S.R X} {d : X → Tree S.R Y} {P : Set W} {Q : Set (X × W)}
    {s sd sQ : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (hQ : Supports (↑sQ : Set 𝔸) Q) (ht : M.Triple c P Q) (hc : Local M c P)
    (hk : ∀ x, Local M (d x) {p | (x, p) ∈ Q}) : Local M (c.bind d) P :=
  Proofs.local_bind hE hI hW hs hd hQ ht hc hk

end SSA.LocalOutcomes
