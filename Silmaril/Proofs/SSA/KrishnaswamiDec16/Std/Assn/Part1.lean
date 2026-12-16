module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Assn.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Assn.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

section Laws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W} {Γ : Ctx S}

open Ref

theorem proof_star_assocD16 (P Q R : AssnD16 I Γ) : (P.star Q).star R = P.star (Q.star R) :=
  AssnD16.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨_, r, ⟨p, q, hp, hq, hj⟩, hr, hj'⟩ => by
        obtain ⟨qr, h1, h2⟩ := join_assoc hj hj'
        exact ⟨p, qr, hp, ⟨q, r, hq, hr, h1⟩, h2⟩,
      fun ⟨p, _, hp, ⟨q, r, hq, hr, hj⟩, hj'⟩ => by
        obtain ⟨pq, h1, h2⟩ := SepAlg.join_assoc' hj' hj
        exact ⟨pq, r, ⟨p, q, hp, hq, h1⟩, hr, h2⟩⟩

theorem proof_star_empD16 (P : AssnD16 I Γ) : P.star AssnD16.emp = P :=
  AssnD16.ext fun _ => Set.ext fun w =>
    ⟨fun ⟨p, q, hp, hq, hj⟩ => by
        obtain rfl : q = emp := hq
        rwa [join_func hj (join_emp p)],
      fun hw => ⟨w, emp, hw, rfl, join_emp w⟩⟩

end Laws

end Std

end SSA
