module

public import Silmaril.SSA.Krishnaswami.Run.Equivariant.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Run.Equivariant

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Equivariant.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

section Avoids

variable {𝔸 : Type*} [DecidableEq 𝔸] {X : Type*} [MulAction (FinPerm 𝔸) X]

omit [DecidableEq 𝔸] in
/-- Avoiding is carried by permutations. -/
theorem Avoids.smul {B : Finset 𝔸} {x : X} (h : Avoids B x) (π : FinPerm 𝔸) :
    Avoids (B.map π.toEmbedding) (π • x) :=
  Avoids.proof_smul h π

end Avoids

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X]

variable {M}

theorem StepN.smul (hM : M.Equivariant) {c c' : Tree S.R X} {w w' : W} {B N : Finset 𝔸}
    (h : M.StepN c w B N c' w') (π : FinPerm 𝔸) :
    M.StepN (π • c) (π • w) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • c') (π • w') :=
  StepN.proof_smul hM h π

theorem Step.smul (hM : M.Equivariant) {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸}
    (h : M.Step c w B c' w') (π : FinPerm 𝔸) :
    M.Step (π • c) (π • w) (B.map π.toEmbedding) (π • c') (π • w') :=
  Step.proof_smul hM h π

theorem Exits.smul (hM : M.Equivariant) {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.Exits c w B x w') (π : FinPerm 𝔸) :
    M.Exits (π • c) (π • w) (B.map π.toEmbedding) (π • x) (π • w') :=
  Exits.proof_smul hM h π

theorem Reaches.smul (hM : M.Equivariant) {c c' : Tree S.R X} {w w' : W}
    (h : M.Reaches c w c' w') (π : FinPerm 𝔸) : M.Reaches (π • c) (π • w) (π • c') (π • w') :=
  Reaches.proof_smul hM h π

theorem Faults.smul (hM : M.Equivariant) {c : Tree S.R X} {w : W} (h : M.Faults c w)
    (π : FinPerm 𝔸) : M.Faults (π • c) (π • w) :=
  Faults.proof_smul hM h π

theorem Blocked.smul (hM : M.Equivariant) {c : Tree S.R X} {w : W} (h : M.Blocked c w)
    (π : FinPerm 𝔸) : M.Blocked (π • c) (π • w) :=
  Blocked.proof_smul hM h π

theorem Diverges.smul (hM : M.Equivariant) {c : Tree S.R X} {w : W} (h : M.Diverges c w)
    (π : FinPerm 𝔸) : M.Diverges (π • c) (π • w) :=
  Diverges.proof_smul hM h π

theorem faults_smul_iff (hM : M.Equivariant) {c : Tree S.R X} {w : W} (π : FinPerm 𝔸) :
    M.Faults (π • c) (π • w) ↔ M.Faults c w :=
  proof_faults_smul_iff hM π

theorem diverges_smul_iff (hM : M.Equivariant) {c : Tree S.R X} {w : W} (π : FinPerm 𝔸) :
    M.Diverges (π • c) (π • w) ↔ M.Diverges c w :=
  proof_diverges_smul_iff hM π

/-- `out` is equivariant: `out(π · c, π · w) = π · out(c, w)`. -/
theorem out_smul (hM : M.Equivariant) (c : Tree S.R X) (w : W) (π : FinPerm 𝔸) :
    M.out (π • c) (π • w) = (M.out c w).map fun O => Option.map (π • ·) '' O :=
  proof_out_smul hM c w π

end Machine

end SSA
