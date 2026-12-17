module

public import Silmaril.SSA.Refinement.RunUniformity.Comparison.Thms

/-!
# The remaining condition for all revised SC derivations

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.RunOrder.SC.Std

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated _root_.SSA.Designated.SC _root_.SSA.Designated.SC.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.RunUniformity
open Nom Pool SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {R : Bool → CRuleD16 → Prop}

/-- The premises of one enabled outer rule. The derivations of the
premises can themselves use outer uniformity. No semantic equation
is assumed here. -/
structure OuterSquare (A : Type) [DecidableEq A] [Infinite A] (R : Bool → CRuleD16 → Prop) where
  Γ : Ctx sigD16
  ξ : Comp Γ
  l : sigD16.LTy
  k : sigD16.LTy
  m : sigD16.LTy
  m' : sigD16.LTy
  L : LTyR (thr A).parts Γ l
  K : LTyR (thr A).parts Γ k
  M : LTyR (thr A).parts Γ m
  M' : LTyR (thr A).parts Γ m'
  s : CTm (thr A) Γ ξ l (.lab k)
  h : CTm (thr A) Γ ξ m' (.lab m)
  t : CTm (thr A) Γ ξ (.prod k m) (.lab m)
  t' : CTm (thr A) Γ ξ (.prod k m') (.lab m')
  enabled : R true .fixUnif
  pure : h.Pure
  ds : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (.lab .part L s K)
  dt : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (.lab .part (.prod K M) t M)
  dt' : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (.lab .part (.prod K M') t' M')
  dh : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (.lab .part M' h M)
  premise : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (.eqLab true (.prod K M')
    (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M)

/-- The revised heap equations at both flags, with typing validity. -/
def Sound (A : Type) [DecidableEq A] [Infinite A] (R : Bool → CRuleD16 → Prop) : Prop :=
  ∀ j, RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R j → j.Sem (fun _ => poolEq A) (effSem A)

end SSA.RunOrder.SC.Std
