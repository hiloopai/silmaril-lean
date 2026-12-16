module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.EqUnif.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqUnif.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

public section

namespace SSA.Guarded

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

theorem _root_.SSA.Guarded.SC.EqSem.proof_ofTEq_unif (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) : (EqSem.ofTEq T hE hI hW1).Unif :=
  fun _ _ _ hc hc' hτ _ _ hs hs' h _ _ _ hsc hx hm =>
    ⟨monotone_namesPost _, monotone_const,
      Machine.TEqRev.unif (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
        (monotone_namesPost _) (monotone_namesPost _) (monotone_namesPost _) monotone_const
        hc hc' hτ hs hs' (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2.2) hsc hx hm⟩

end Ref

end SSA.Guarded
