module

public import Silmaril.SSA.LocalOutcomes.Defs
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms
import Silmaril.Proofs.SSA.LocalOutcomes.Framing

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

/-- Change representatives simultaneously in two frames. This includes adding
or removing a frame by taking the other frame to be empty. -/
theorem changeFrame (hW : NomSepAlg.W1 𝔸 W) {B C : Finset 𝔸} {x y : X}
    {g k p w v w' : W} (eq : Res.mk B (x, w) = Res.mk C (y, w'))
    (hd : Disjoint B (supp g ∪ supp k)) (hd' : Disjoint C (supp g ∪ supp k))
    (j : Join p g w) (l : Join p k v) :
    ∃ p' v', Join p' g w' ∧ Join p' k v' ∧ Res.mk B (x, v) = Res.mk C (y, v') :=
  Proofs.changeFrame hW eq hd hd' j l

/-- Transfer any specified representative, even one that is not itself a run. -/
theorem move (hW : NomSepAlg.W1 𝔸 W) {c : Tree S.R X} {h g k w v w' : W}
    {B : Finset 𝔸} {x : X} (hc : LocalAt M c h) (j : Join h g w) (l : Join h k v)
    (he : M.ExitsTo c w (Res.mk B (x, w'))) (hd : Disjoint B (supp g ∪ supp k)) :
    ∃ p v', Join p g w' ∧ Join p k v' ∧ M.ExitsTo c v (Res.mk B (x, v')) :=
  Proofs.move hW hc j l he hd

/-- Read the three observation clauses of a nonfaulting outcome set. -/
theorem out_set {c : Tree S.R X} {w : W} {O : Set (Option (Res 𝔸 (X × W)))} :
    M.out c w = some O ↔ ¬ M.Faults c w ∧ (none ∈ O ↔ M.Diverges c w) ∧
      ∀ o, some o ∈ O ↔ M.ExitsTo c w o :=
  Proofs.out_set

/-- The operational criterion is equivalent to the set equation and universal
compatibility clause of M12. It needs neither determinism nor progress. -/
theorem localAt_iff_framed (hW : NomSepAlg.W1 𝔸 W) {c : Tree S.R X} {h : W} :
    LocalAt M c h ↔ Framed M c h :=
  Proofs.localAt_iff_framed hW

/-- Extend the owned part. The added resource stays unchanged in both frames. -/
theorem frame (hW : NomSepAlg.W1 𝔸 W) {c : Tree S.R X} {h f hf : W}
    (hc : LocalAt M c h) (j : Join h f hf) : LocalAt M c hf :=
  Proofs.frame hW hc j

/-- Locality depends only on framed observations, including faults. -/
theorem of_agree {c d : Tree S.R X} {P : Set W}
    (hc : Local M c P) (ha : M.Agree c d P) : Local M d P :=
  Proofs.of_agree hc ha

end SSA.LocalOutcomes
