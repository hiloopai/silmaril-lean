module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.AssnLaws.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/AssnLaws.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

section Laws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}

open Ref

theorem proof_star_assoc (P Q R : Assn I Γ) : (P.star Q).star R = P.star (Q.star R) :=
  Assn.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨_, r, ⟨p, q, hp, hq, hj⟩, hr, hj'⟩ => by
        obtain ⟨qr, h1, h2⟩ := join_assoc hj hj'
        exact ⟨p, qr, hp, ⟨q, r, hq, hr, h1⟩, h2⟩,
      fun ⟨p, _, hp, ⟨q, r, hq, hr, hj⟩, hj'⟩ => by
        obtain ⟨pq, h1, h2⟩ := SepAlg.join_assoc' hj' hj
        exact ⟨pq, r, ⟨p, q, hp, hq, h1⟩, hr, h2⟩⟩

theorem proof_star_emp (P : Assn I Γ) : P.star Assn.emp = P :=
  Assn.ext fun _ => Set.ext fun w =>
    ⟨fun ⟨p, q, hp, hq, hj⟩ => by
        obtain rfl : q = emp := hq
        rwa [join_func hj (join_emp p)],
      fun hw => ⟨w, emp, hw, rfl, join_emp w⟩⟩

end Laws

end Ref

end SSA.Designated
