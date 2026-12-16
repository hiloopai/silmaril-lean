module

public import Silmaril.SSA.FreshRefill.Run.Thms

import Silmaril.Proofs.SSA.FreshRefill.Total

/-! Fresh availability and the total vector rule in Neel Krishnaswami's
sequential calculus, theory §§5.1–2. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FreshRefill

open Nom SepAlg Ref Machine

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k : S.LTy} {A : S.Ty}

theorem available_zero (P : Assn I (A :: Γ)) : Available 0 P ↔ P.Avail :=
  Proofs.available_zero P

theorem available_one (P : Assn I (A :: .base I.loc :: Γ)) :
    Available 1 P ↔ P.AvailNu :=
  Proofs.available_one P

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (h1 : NomSepAlg.W1 N W) (h2 : NomSepAlg.W2 N W)
    {n : ℕ} (P : Assn I (A :: context I n Γ))

include he hi h1 h2 in
/-- At any one fresh tuple, existence of a compatible part characterizes
absence of *every* blocking path through the prefix. -/
theorem nonblocking_iff {γ : I.env Γ} {w : W} {δ : I.env (context I n Γ)} {B : Finset N}
    (hc : Choices I n γ (supp γ ∪ supp w) δ B) :
    ¬ I.M.Blocked ((introNames n P).den γ) w ↔ ∃ a p, p ∈ P.sat (δ, a) ∧ ∃ t, Join w p t :=
  Proofs.nonblocking_iff he hi h1 h2 P hc

include he hi h1 h2 in
theorem available_iff : Available n P ↔ ∀ γ w, ¬ I.M.Blocked ((introNames n P).den γ) w :=
  Proofs.available_iff he hi h1 h2 P

include he hi h1 h2 in
/-- Existential and universal readings of the fresh vector coincide. -/
theorem available_exists : Available n P ↔ ∀ (γ : I.env Γ) (w : W),
    ∃ δ B, Choices I n γ (supp γ ∪ supp w) δ B ∧
      ∃ a p, p ∈ P.sat (δ, a) ∧ ∃ t, Join w p t :=
  Proofs.available_exists he hi h1 h2 P

include he hi h1 h2 in
/-- The vector new-inhale total rule. No precision or determinism is
required. The continuation is checked with all generated names in scope. -/
theorem total {L : LTyR I Γ k} {F : Assn I Γ} {ε : Fx}
    {r : RTm I (A :: context I n Γ) k .reg} (hav : Available n P)
    (hr : ValidReg .tot (liftExit n L).wk r (P.star (freshPre n F).wk) ε) :
    ValidReg .tot L (generate n (.inhale A P r)) F (grade n (Fx.none.both ε)) :=
  Proofs.total he hi h1 h2 P hav hr

end SSA.FreshRefill
