module

public import Silmaril.SSA.Krishnaswami.Run.Sim.Thms

/-! Outcome composition and finite unfoldings in Neel Krishnaswami's
sequential λ_lab, theory §§2.4, 3.4, 3.8. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.ExecutionComparison

universe u

open Nom Machine SepAlg
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- Compose observations. Fault has priority. An exiting prefix can
use any representative avoiding the continuation's finite support.
Its restriction binds names in the resulting exits and leaves bottom alone. -/
noncomputable def seqOut (D : Finset 𝔸) (p : Option (Set (Option (Res 𝔸 (X × W)))))
    (d : X → W → Option (Set (Option (Res 𝔸 (Y × W))))) :
    Option (Set (Option (Res 𝔸 (Y × W)))) :=
  open Classical in
  p.bind fun Q =>
    if ∃ B x v, some (Res.mk B (x, v)) ∈ Q ∧ Disjoint B D ∧ d x v = none then none
    else some {o | (none ∈ Q ∧ o = none) ∨
      ∃ B x v R r, some (Res.mk B (x, v)) ∈ Q ∧ Disjoint B D ∧
        d x v = some R ∧ r ∈ R ∧ o = r.map (Res.nu B)}

/-- Execute at most n rounds. Reaching the bound returns the loop
state on the right, so a caller can resume there. -/
noncomputable def rounds (c : X → Tree S.R (Y ⊕ X)) : ℕ → X → Tree S.R (Y ⊕ X)
  | 0, x => Tree.ret (.inr x)
  | n + 1, x => Tree.bind (c x) (Sum.elim (fun y => Tree.ret (.inl y)) (rounds c n))

end SSA.ExecutionComparison
