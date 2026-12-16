module

public import Silmaril.SSA.DataImplementation.Results.Defs

import Silmaril.Proofs.SSA.DataImplementation.Results

/-! Nominal exit and outcome recoding is lossless and commutes with step collapse. -/

public section

namespace SSA.Ref.DataImplementation

open Nom Machine ImplementationMaps

variable {X Y Z : Type} {S : ActSig} (e : X ≃ Y) (c : Tree S.R X)

theorem recode_inv : recode e.symm (recode e c) = c :=
  Proofs.recode_inv e c

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] [Nominal 𝔸 Y]
  (he : ∀ (π : FinPerm 𝔸) x, e (π • x) = π • e x)

theorem onExit_mk (B : Finset 𝔸) (x : X) (w : W) :
    onExit e he (Res.mk B (x, w)) = Res.mk B (e x, w) :=
  Proofs.onExit_mk e he B x w

theorem onExit_inv (o : Res 𝔸 (X × W)) :
    onExit e.symm (Values.inv_smul e he) (onExit e he o) = o :=
  Proofs.onExit_inv e he o

theorem onOut_inv (o : Option (Set (Option (Res 𝔸 (X × W))))) :
    onOut e.symm (Values.inv_smul e he) (onOut e he o) = o :=
  Proofs.onOut_inv e he o

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {w : W}

include he in
omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem recode_smul (π : FinPerm 𝔸) : recode e (π • c) = π • recode e c :=
  Proofs.recode_smul e c he π

include he in
theorem recode_exits {B x v} :
    M.Exits (recode e c) w B (e x) v ↔ M.Exits c w B x v :=
  Proofs.recode_exits e c he

theorem exits_image :
    {o | M.ExitsTo (recode e c) w o} = onExit e he '' {o | M.ExitsTo c w o} :=
  Proofs.exits_image e c he

include he in
theorem recode_faults (hm : M.Equivariant) : M.Faults (recode e c) w ↔ M.Faults c w :=
  Proofs.recode_faults e c he hm

include he in
theorem recode_diverges (hm : M.Equivariant) : M.Diverges (recode e c) w ↔ M.Diverges c w :=
  Proofs.recode_diverges e c he hm

theorem recode_out (hm : M.Equivariant) :
    M.out (recode e c) w = onOut e he (M.out c w) :=
  Proofs.recode_out e c he hm

theorem recode_collapse (hm : M.Equivariant) :
    collapse M (recode e c) w = (collapse M c w).map (fun O => onExit e he '' O) :=
  Proofs.recode_collapse e c he hm

end SSA.Ref.DataImplementation
