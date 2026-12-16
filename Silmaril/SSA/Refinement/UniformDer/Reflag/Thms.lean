module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSound.Thms
import Silmaril.Proofs.SSA.Refinement.UniformDer.Reflag

/-!
# Reflagging an equation without outer laws

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop}

/-- Relabel a proof in the released calculus, retaining the same primitive
specifications, effects and axioms. Exclude only outer applications of
`law`. The proof may still contain unrestricted `fixUnif` at either flag. -/
theorem reflag_inner (no : ¬ R true .law) {j : CEqJ T} (d : CDerOn Sg 𝓔 Ax R (j.judg true)) :
    CDer Sg 𝓔 Ax (j.judg false) :=
  Proofs.reflag_inner no d

end SSA.Designated.Ref.UniformDer
