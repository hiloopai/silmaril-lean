module

public import Silmaril.SSA.Krishnaswami.Thread.Gen.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Gen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Gen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace Fx

theorem eq_nb_of_nbOnly {π : Pred} (h : Fx.nbOnly.has π) : π = .nb :=
  proof_eq_nb_of_nbOnly h

end Fx

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- The predicate on generators is kept by a frame. -/
theorem thrGen_frame (π : Pred) (a : (thrSigF 𝔸 Fml S).Act) (p f pf : Part 𝔸 W Fml)
    (h : thrGen π a p) (_hj : Join p f pf) : thrGen π a pf := h

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- No thread generator has `ro`: a thread node whose generator has `ro` is `stop`, which has no
generator. -/
theorem thrGen_ro {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k} {p : Part 𝔸 W Fml}
    (h : thrGen .ro (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) p) : k = .stop :=
  proof_thrGen_ro h

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- No thread generator has `det`: a thread node whose generator has `det` is `stop`, which has no
generator. -/
theorem thrGen_det {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k} {p : Part 𝔸 W Fml}
    (h : thrGen .det (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) p) : k = .stop :=
  proof_thrGen_det h

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- The predicate on generators is equivariant. -/
theorem thrGen_smul (π : Pred) (σ : FinPerm 𝔸) (a : (thrSigF 𝔸 Fml S).Act) (p : Part 𝔸 W Fml)
    (h : thrGen π a p) : thrGen π (σ • a) (σ • p) :=
  proof_thrGen_smul π σ a p h

end SSA
