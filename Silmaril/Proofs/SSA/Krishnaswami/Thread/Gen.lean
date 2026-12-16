module

public import Silmaril.SSA.Krishnaswami.Thread.Gen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Gen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace Fx

theorem proof_eq_nb_of_nbOnly {π : Pred} (h : Fx.nbOnly.has π) : π = .nb := by
  cases π with
  | ro => exact h.elim
  | det => exact h.elim
  | nb => rfl

end Fx

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml]

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem proof_thrGen_ro {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k} {p : Part 𝔸 W Fml}
    (h : thrGen .ro (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) p) : k = .stop := by
  cases k with
  | stop => rfl
  | acquire => exact h.elim
  | join => exact h.elim
  | fork => cases h
  | detach => cases h
  | newlock => cases h
  | release => cases h
  | destroy => cases h

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem proof_thrGen_det {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k} {p : Part 𝔸 W Fml}
    (h : thrGen .det (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) p) : k = .stop := by
  cases k with
  | stop => rfl
  | acquire => exact h.elim
  | join => exact h.elim
  | fork => cases h
  | detach => cases h
  | newlock => cases h
  | release => cases h
  | destroy => cases h

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem proof_thrGen_smul (π : Pred) (σ : FinPerm 𝔸) (a : (thrSigF 𝔸 Fml S).Act) (p : Part 𝔸 W Fml)
    (h : thrGen π a p) : thrGen π (σ • a) (σ • p) := by
  obtain ⟨k, v⟩ := a
  rcases k with k | k
  · trivial
  · cases k <;> exact h

end SSA
