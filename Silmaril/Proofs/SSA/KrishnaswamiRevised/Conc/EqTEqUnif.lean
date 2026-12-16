module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqUnif.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.TEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqUnif.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqUnif.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

theorem EqSemRev.proof_ofTEq_unif (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) : (EqSemRev.ofTEq T hE hI hW1).Unif :=
  fun _ _ _ hc hc' hτ _ hs hs' h _ _ _ hsc hx hm =>
    ⟨monotone_namesPost _, monotone_const,
      Machine.TEqRev.unif (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
        (monotone_namesPost _) (monotone_namesPost _) (monotone_namesPost _) monotone_const
        hc hc' hτ hs hs' (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2.2) hsc hx hm⟩

end Ref

end SSA
