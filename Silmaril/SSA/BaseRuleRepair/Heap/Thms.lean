module

public import Silmaril.SSA.BaseRuleRepair.Arrow.Thms
public import Silmaril.SSA.BaseRuleRepair.Branch.Thms
public import Silmaril.SSA.BaseRuleRepair.Reset.Thms
public import Silmaril.SSA.BasePreservation.RootBeta.Thms
import Silmaril.Proofs.SSA.BaseRuleRepair.Heap

/-!
# Deriving endpoint typings at standard heap effects

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.5, 4.9, 4.11 and proof §§1.8–1.9.
See `NOTICES/KrishnaswamiSSA`. The operation contracts can be arbitrary.
-/

public section

namespace SSA.BaseRuleRepair

open Ref BaseStructure BasePreservation.RootBeta Silmaril.SSA.FixIgnores

variable {N : Type} [DecidableEq N] [Infinite N] {Sg : Specs (Std.model N)} {Γ : Ctx Std.sig}
  {l k : Std.sig.LTy} {L : LTyR (Std.model N) Γ l} {M : LTyR (Std.model N) Γ k}
  {P : Assn (Std.model N) Γ} {A B : Std.sig.Ty} {v : Tm Std.sig .pure Γ (.sum A B)}
  {r : RTm (Std.model N) (A :: Γ) l .reg} {s : RTm (Std.model N) (B :: Γ) l .reg}
  {t : RTm (Std.model N) Γ l (.lab (.arr A))} {Q H H' : Assn (Std.model N) (A :: Γ)}
  {m : Mode} {ε : Fx}

/-- At standard effects even the contracted branch typing follows. All 123 rules are permitted. -/
theorem select_left {x : Tm Std.sig .pure Γ A}
    (eq : ∀ γ, (P.sat γ).Nonempty → (Std.model N).val v γ = (Std.model N).val (.inl x) γ)
    (d : Der Sg (HeapTypicality.effects N) (.reg m L (.case v r s) P ε)) :
    Der Sg (HeapTypicality.effects N) (.reg m L (r.subst₁ x) P ε) ∧
    Der Sg (HeapTypicality.effects N) (.eqReg L (.case v r s) (r.subst₁ x) P) :=
  Proofs.select_left eq d

/-- Right selection also retains the full mode and grade. -/
theorem select_right {x : Tm Std.sig .pure Γ B}
    (eq : ∀ γ, (P.sat γ).Nonempty → (Std.model N).val v γ = (Std.model N).val (.inr x) γ)
    (d : Der Sg (HeapTypicality.effects N) (.reg m L (.case v r s) P ε)) :
    Der Sg (HeapTypicality.effects N) (.reg m L (s.subst₁ x) P ε) ∧
    Der Sg (HeapTypicality.effects N) (.eqReg L (.case v r s) (s.subst₁ x) P) :=
  Proofs.select_right eq d

/-- Keep the stoup, assertions and mode across a value binder. Replacement
is allowed in the typing, but read-only invariance is excluded. -/
theorem loose_label {z : RTm (Std.model N) Γ l (.lab k)}
    (d : On Sg (HeapTypicality.effects N) Standard.NoInv (.lab m L z M)) (A : Std.sig.Ty) :
    Der Sg (HeapTypicality.effects N) (.lab m (L.wk (A := A)) z.wk (M.set .none).wk) :=
  Proofs.loose_label d A

/-- One-sided arrow η preserves all grades in the absence of read-only
invariance. Replacement, even inside effect transfer, is permitted. -/
theorem expand_arrow (d : On Sg (HeapTypicality.effects N) Standard.NoInv (.lab m L t (.arr A Q ε))) :
    Der Sg (HeapTypicality.effects N) (.lab m L (.lam (.app t.wk (.var .z))) (.arr A Q ε)) ∧
    Der Sg (HeapTypicality.effects N) (.eqLab L (.lam (.app t.wk (.var .z))) t (.arr A Q ε)) :=
  Proofs.expand_arrow d

/-- Derive both reset typings from a typing of the client omitting read-only
invariance. The input equation is unrestricted. -/
theorem reset_weaken (hq : Silmaril.SSA.FixIgnores.Precise H) (e : H'.Entails H)
    (d : On Sg (HeapTypicality.effects N) Standard.NoInv (.lab .part L t (inv Q H)))
    (eq : Der Sg (HeapTypicality.effects N) (.eqLab L t (hv H t) (inv Q H))) :
    Der Sg (HeapTypicality.effects N) (.lab .part L (hv H' t) (inv Q H')) ∧
    Der Sg (HeapTypicality.effects N) (.eqLab L t (hv H' t) (inv Q H')) :=
  Proofs.reset_weaken hq e d eq

end SSA.BaseRuleRepair
