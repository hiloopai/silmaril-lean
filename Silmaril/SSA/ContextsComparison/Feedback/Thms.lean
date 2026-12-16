module

public import Silmaril.SSA.ContextsComparison.Derived.Thms
public import Silmaril.SSA.ContextsComparison.Feedback.Defs
public import Silmaril.SSA.OuterSoundness.Thms
import Silmaril.Proofs.SSA.ContextsComparison.Feedback.Ownership
import Silmaril.Proofs.SSA.ContextsComparison.Feedback.Premises
import Silmaril.Proofs.SSA.ContextsComparison.Feedback.Variant

/-! # Concurrent fix-ignores and fix-sim in Neel Krishnaswami’s calculus -/

public section

namespace SSA.ContextsComparison.Feedback

open Nom Ref SepAlg
open scoped ProdAlg

section Variant

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {E : EqSem T} {Γ : Ctx S} {l k i : S.LTy}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {A : S.Ty} {J : LTyR T.parts (A :: Γ) i}

/-- If inserting a transformer at recursive calls makes the body absorb
the same transformer on entry, so does the loop with a decreasing
variant. Neither idempotence of the transformer nor a variant for the
modified body is required. -/
theorem ignores_variant (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {s : CTm T Γ l (.lab k)} {f : CTm T Γ (.prod k i) (.lab i)} {z : CTm T Γ i (.lab i)}
    (ρ : T.parts.ty A → T.parts.ty A → Prop)
    (eqv : ∀ (π : FinPerm 𝔸) x y, ρ x y → ρ (π • x) (π • y)) (wf : WellFounded ρ)
    (hs : CValidLab L s K) (hf : CValidLab (.prod K.wk (J.lower ρ eqv)) f.wk J)
    (hz : CValidLab J.ex z J.ex)
    (absorbs : let g := f.ssubst (.pair (.fst .stoup) (z.ssubst (.snd .stoup)))
      CEqLab E (.prod K J.ex) g (z.ssubst g) J.ex) :
    CEqLab E L (.fix s f) (z.ssubst (.fix s f)) J.ex :=
  Proofs.ignores_variant hE hW ρ eqv wf hs hf hz absorbs

/-- The literal fix-ignores schema with a variant on the original loop.
Determination of the split gives validity of the entry transformer. -/
theorem havoc_variant (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {B : S.Ty} {M : LTyR T.parts (A :: Γ) (.arr B)}
    {s : CTm T Γ l (.lab k)} {f : CTm T Γ (.prod k (.arr B)) (.lab (.arr B))}
    {Q : Assn I (B :: Γ)} {P : CAssn T (B :: Γ)} {φ : Fx}
    (inv : M.ex = .arr B ((liftA T Q).star P) φ) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (ρ : T.parts.ty A → T.parts.ty A → Prop)
    (eqv : ∀ (π : FinPerm 𝔸) x y, ρ x y → ρ (π • x) (π • y)) (wf : WellFounded ρ)
    (hs : CValidLab L s K) (hf : CValidLab (.prod K.wk (M.lower ρ eqv)) f.wk M)
    (absorbs : let g := f.ssubst (.pair (.fst .stoup) (Calculus.hv Q (.snd .stoup)))
      CEqLab E (.prod K M.ex) g (Calculus.hv Q g) M.ex) :
    CEqLab E L (.fix s f) (Calculus.hv Q (.fix s f)) M.ex :=
  Proofs.havoc_variant hE hW inv hd ρ eqv wf hs hf absorbs

end Variant

section Standard

open SSA.Std HeapInterference

local notation "D" => CDer (specs ℕ) (eff ℕ) (ax ℕ)

/-- The identity round works in both modes at any invariant. -/
theorem body_typed (M : LTyR (thr ℕ).parts ctx U) (μ : Mode) :
    D (.lab μ (.prod empty M) body M) :=
  Proofs.body_typed M μ

/-- In particular, both unmodified loops can be typed with the
deterministic, nonblocking effect of return. They can diverge. -/
theorem loop_typed (M : LTyR (thr ℕ).parts ctx U) :
    D (.lab .part empty loop M) :=
  Proofs.loop_typed M

/-- Both sides of the fix-ignores premise are partially typable. -/
theorem masked_typed (φ : Fx) :
    D (.lab .part (.prod empty (full φ)) masked (full Fx.none)) ∧
    D (.lab .part (.prod empty (full φ)) (hv masked) (full Fx.none)) :=
  Proofs.masked_typed φ

theorem hv_loop_typed : D (.lab .part empty (hv loop) (full Fx.none)) :=
  Proofs.hv_loop_typed

/-- Projection β, application β and havoc idempotence derive the
exact equation on the body. Equality ignores exit effects. -/
theorem ignores_premise (b : Bool) (φ : Fx) :
    D (.eqLab b (.prod empty (full φ)) masked (hv masked) (full φ)) :=
  Proofs.ignores_premise b φ

/-- Even an exact-cell havoc changes finite concurrent coverage. -/
theorem ignores_fails (φ : Fx) : ¬ CEqLab (poolEq ℕ) empty loop (hv loop) (full φ) :=
  Proofs.ignores_fails φ

theorem ignores_not_derivable (b : Bool) (φ : Fx) :
    ¬ D (.eqLab b empty loop (hv loop) (full φ)) :=
  fun eq => ignores_fails φ (OuterSoundness.label eq)

/-- Exhaling the exact cell has a total typing with the deterministic,
nonblocking effect. -/
theorem give_typed : D (.lab .tot empty give (full Fx.detNb)) :=
  Proofs.give_typed

theorem give_loop_typed : D (.lab .part empty (give.ssubst loop) (full Fx.detNb)) :=
  Proofs.give_loop_typed

/-- Projection β derives the commuting square of fix-sim at the
invariant, for either equation flag. -/
theorem simulation_square (b : Bool) :
    D (.eqLab b (.prod empty empty)
      (body.ssubst (.pair (.fst .stoup) (give.ssubst (.snd .stoup))))
      (give.ssubst body) (full Fx.detNb)) :=
  Proofs.simulation_square b

/-- Exhaling before the second loop cannot simulate the first. -/
theorem simulation_fails (φ : Fx) : ¬ CEqLab (poolEq ℕ) empty loop (give.ssubst loop) (full φ) :=
  Proofs.simulation_fails φ

theorem simulation_not_derivable (b : Bool) (φ : Fx) :
    ¬ D (.eqLab b empty loop (give.ssubst loop) (full φ)) :=
  fun eq => simulation_fails φ (OuterSoundness.label eq)

end Standard

end SSA.ContextsComparison.Feedback
