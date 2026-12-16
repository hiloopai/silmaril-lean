module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqUnif.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqUnif.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem _root_.SSA.Designated.SC.EqSem.proof_ofTEq_unif (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) : (EqSem.ofTEq T hE hI hW1).Unif :=
  fun _ _ _ hc hc' hτ _ _ hs hs' h _ _ _ hsc hx hm =>
    ⟨monotone_namesPost _, monotone_const,
      Machine.TEqRev.unif (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
        (monotone_namesPost _) (monotone_namesPost _) (monotone_namesPost _) monotone_const
        hc hc' hτ hs hs' (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2.2) hsc hx hm⟩

end Ref

end SSA.Designated
