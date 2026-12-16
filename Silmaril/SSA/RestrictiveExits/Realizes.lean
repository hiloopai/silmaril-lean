module

public import Silmaril.SSA.RestrictiveExits.Thms

/-!
# A local converse to specification validity

New criterion for S8 in Neel Krishnaswami's threaded λ_lab.
See `NOTICES/KrishnaswamiSSA` for source revision and attribution.
-/

@[expose] public section
namespace Silmaril.SSA.RestrictiveExits

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
    {I : Model 𝔸 S W}

/-- Every post-state compatible with the residual frame is a machine outcome
with that frame and no bound names. This allows nondeterminism and updates. -/
def Realizes (Sg : Specs I) (f : S.EOp) : Prop :=
  ∀ a g x q q' d w w', q ∈ (Sg.sp f).pre a g → q' ∈ (Sg.sp f).post a g x →
    Join q d w → Join q' d w' → I.mach.ActStep ⟨f, a⟩ w ∅ x w'

end Silmaril.SSA.RestrictiveExits
