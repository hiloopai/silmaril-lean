module

public import Silmaril.SSA.ResourceLaws.Derivation.Thms

import Silmaril.Proofs.SSA.ResourceLaws.Loop

/-! Neel Krishnaswami's λ_lab with assertions, theory §5.5.
New proofs in Ref.Der. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws

open Nom SepAlg Ref BaseStructure Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {𝓔 : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {m : Mode}
  {P Q : Assn I (A :: Γ)} {u : RTm I Γ l (.lab (.arr A))}

variable (g : EffectSubst 𝓔) (hq : Silmaril.SSA.FixIgnores.Precise Q)
  (hA : ∀ x : I.ty A, supp (𝔸 := 𝔸) x = ∅)

include g hq hA in
/-- M9(a) for name-free arguments. Arbitrary names may occur in the environment. -/
theorem hv_of_typed (hu : Der Sg 𝓔 (.lab m L u (inv P Q))) :
    Der Sg 𝓔 (.lab m L (hv Q u) (inv P Q)) :=
  Proofs.hv_of_typed g hq hA hu

include g hq hA in
/-- Syntactic idempotence at labels, including the application of the inner abstraction. -/
theorem hv_idempotent (hu : Der Sg 𝓔 (.lab .part L u (inv P Q))) :
    Der Sg 𝓔 (.eqLab L (hv Q (hv Q u)) (hv Q u) (inv P Q)) :=
  Proofs.hv_idempotent g hq hA hu

/-- The change of state on a cut is the syntactic entry map. -/
theorem entry_cut (Q : Assn I (A :: Γ)) (u : RTm I Γ l (.lab (.arr A))) :
    (entry Q).ssubst u = hv Q u :=
  Proofs.entry_cut Q u

theorem hv_cut {j : S.LTy} (Q : Assn I (A :: Γ)) (u : RTm I Γ l (.lab (.arr A)))
    (s : RTm I Γ j (.lab l)) : (hv Q u).ssubst s = hv Q (u.ssubst s) :=
  Proofs.hv_cut Q u s

variable {K : LTyR I Γ k} {s : RTm I Γ l (.lab k)}
  {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))}

include g hq hA in
/-- One unfolding suffices when the body itself starts by refilling Q.
Neither determinism nor a nonblocking effect is required. -/
theorem fix_prefix (hs : Der Sg 𝓔 (.lab .part L s K))
    (ht : Der Sg 𝓔 (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (cut : Der Sg 𝓔 (.lab .part L (t.ssubst (.pair s (.fix s (hv Q t)))) (inv P Q))) :
    Der Sg 𝓔 (.eqLab L (.fix s (hv Q t)) (hv Q (.fix s (hv Q t))) (inv P Q)) :=
  Proofs.fix_prefix g hq hA hs ht cut

include g hq hA in
/-- M9(b) in the base proof system when its one-round effect test can be derived.
The reset typing is total, while both loop terms can be partial. -/
theorem fix_sim {φ ψ η : Fx} {m' : Mode}
    (hs : Der Sg 𝓔 (.lab .part L s K))
    (ht : Der Sg 𝓔 (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (hd : Der Sg 𝓔 (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)))
    (hc : Der Sg 𝓔 (.lab m ((LTyR.prod K (inv P Q)).set Fx.one) t ((inv P Q).set φ)))
    (hb : Der Sg 𝓔 (.lab m' ((LTyR.prod K (inv P Q)).set Fx.one) (onBack Q t) ((inv P Q).set ψ)))
    (hh : Der Sg 𝓔 (.lab .tot ((inv P Q).set Fx.one) (entry Q) ((inv P Q).set η)))
    (side : η.det ∨ (φ.det ∧ ψ.nb))
    (square : Der Sg 𝓔 (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der Sg 𝓔 (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) :=
  Proofs.fix_sim g hq hA hs ht hd hc hb hh side square

include g hq hA in
/-- M9 by uniqueness for a decreasing variant on the original body only.
The two cut typings use the loop with reset back edges as the recursive continuation. -/
theorem fix_decreasing {O : S.Ty} (V : LTyR I (O :: Γ) (.arr A))
    (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) x y, ρ x y → ρ (π • x) (π • y))
    (wf : WellFounded ρ) (cover : V.ex = inv P Q)
    (dec : Der Sg 𝓔 (.lab .part (.prod K.wk (V.lower ρ hρ)) t.wk V))
    (hs : Der Sg 𝓔 (.lab .part L s K))
    (ht : Der Sg 𝓔 (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (hd : Der Sg 𝓔 (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)))
    (cut : Der Sg 𝓔 (.lab .part L (t.ssubst (.pair s (.fix s (onBack Q t)))) (inv P Q)))
    (cut' : Der Sg 𝓔 (.lab .part L ((onBack Q t).ssubst (.pair s (.fix s (onBack Q t)))) (inv P Q)))
    (square : Der Sg 𝓔 (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der Sg 𝓔 (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) :=
  Proofs.fix_decreasing g hq hA V ρ hρ wf cover dec hs ht hd cut cut' square

end SSA.ResourceLaws
