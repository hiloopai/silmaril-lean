module

public import Silmaril.SSA.Krishnaswami.Run.Agree.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Run.Agree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Agree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

theorem out_eq_iff {c c' : Tree S.R X} {w : W} :
    M.out c w = M.out c' w ↔ (M.Faults c w ↔ M.Faults c' w) ∧
      (¬ M.Faults c w → (∀ o, M.ExitsTo c w o ↔ M.ExitsTo c' w o) ∧
        (M.Diverges c w ↔ M.Diverges c' w)) :=
  proof_out_eq_iff

theorem Agree.symm {c c' : Tree S.R X} {P : Set W} (h : M.Agree c c' P) : M.Agree c' c P :=
  Agree.proof_symm h

/-- A triple is carried along agreement. -/
theorem Triple.of_agree {c c' : Tree S.R X} {P : Set W} {Q : Set (X × W)} (hT : M.Triple c P Q)
    (hA : M.Agree c c' P) : M.Triple c' P Q :=
  Triple.proof_of_agree hT hA

/-- One direction of 3.7. -/
theorem Agree.bind_aux (hE : M.Equivariant) (hI : M.NoInvent) {c c' : Tree S.R X}
    {d d' : X → Tree S.R Y} {P : Set W} {Q : Set (X × W)} {s sd sd' sQ : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd' : Set 𝔸) d')
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hc : M.Triple c P Q) (hcc : M.Agree c c' P)
    (hdd : ∀ x, M.Agree (d x) (d' x) {h | (x, h) ∈ Q}) {h g w : W} (hh : h ∈ P)
    (hj : SepAlg.Join h g w) :
    (M.Faults (Tree.bind c d) w → M.Faults (Tree.bind c' d') w) ∧
    (¬ M.Faults (Tree.bind c d) w →
      (∀ o, M.ExitsTo (Tree.bind c d) w o → M.ExitsTo (Tree.bind c' d') w o) ∧
      (M.Diverges (Tree.bind c d) w → M.Diverges (Tree.bind c' d') w)) :=
  Agree.proof_bind_aux hE hI hs hd hd' hQ hc hcc hdd hh hj

/-- 3.7: agreement composes. -/
theorem Agree.bind (hE : M.Equivariant) (hI : M.NoInvent) {c c' : Tree S.R X}
    {d d' : X → Tree S.R Y} {P : Set W} {Q : Set (X × W)} {s s' sd sd' sQ : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hs' : Supports (↑s' : Set 𝔸) c')
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd' : Set 𝔸) d')
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hc : M.Triple c P Q) (hcc : M.Agree c c' P)
    (hdd : ∀ x, M.Agree (d x) (d' x) {h | (x, h) ∈ Q}) :
    M.Agree (Tree.bind c d) (Tree.bind c' d') P :=
  Agree.proof_bind hE hI hs hs' hd hd' hQ hc hcc hdd

end Machine

end SSA
