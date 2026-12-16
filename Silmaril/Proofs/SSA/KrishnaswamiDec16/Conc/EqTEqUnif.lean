module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqUnif.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqUnif.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

theorem EqSemD16.proof_ofTEq_unif (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) : (EqSemD16.ofTEq T hE hI hW1).Unif :=
  fun _ _ _ hc hc' hτ _ _ hs hs' h _ _ _ hsc hx hm =>
    ⟨monotone_namesPostD16 _, monotone_const,
      Machine.TEqRev.unif (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1) hW1
        (monotone_namesPostD16 _) (monotone_namesPostD16 _) (monotone_namesPostD16 _) monotone_const
        hc hc' hτ hs hs' (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2.2) hsc hx hm⟩

end Ref

end SSA
