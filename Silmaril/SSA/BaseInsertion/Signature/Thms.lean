module

public import Silmaril.SSA.BaseInsertion.Signature.ActionRules
public import Silmaril.SSA.BaseInsertion.Signature.Total
public import Silmaril.SSA.LocalOutcomes.Typing.Defs
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Havoc
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Effects
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Failure
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Heap
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Machine
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Return
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Schemas
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Sound
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Watch

/-!
# S4 with the required heap operations and their typed equations

New counterexamples for Neel Krishnaswami's *ssa-v2*, theory §1.6.
Every built-in action keeps its exact contract. A user action, implemented
by allocation, has a weaker specification. The conclusion fails even
with all the heap equations whose sides have the presupposed typings.
See `NOTICES/KrishnaswamiSSA` and
`docs/projects/compilers/ssa-v2/comparisons/base-extra-action.md`.
-/

public section

namespace SSA.BaseInsertion.Signature

open Nom Ref BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {k : sig.LTy}
  {L : LTyR (model N) Γ k} {P : Assn (model N) Γ} {r s : RTm (model N) Γ k .reg}
  {j : Judg (model N) (effects N)}

/-- The four built-in contracts and the scheduler contract are unchanged. -/
theorem contract_builtin (f : Std.SEOp) : contract N (.builtin f) = (Std.specs N).sp f := rfl

/-- Every action, including the extra instruction, satisfies its framed specification. -/
theorem specs_valid (f : Op) : ((specs N).sp f).Valid ((specs N).fresh f) :=
  Proofs.valid f

/-- Schema shape and side conditions survive arbitrary value substitution and framing. -/
theorem HeapRule.inst (h : HeapRule P r s) (σ : Subst Γ Δ) (F : Assn (model N) Δ) :
    HeapRule ((P.substS σ).star F) (r.subst σ) (s.subst σ) :=
  Proofs.heap_instance h σ F

/-- Validity of all 14 schemas, including arbitrary continuations in the extended language. -/
theorem HeapRule.valid (h : HeapRule P r s) (hr : TypReg L r P) (hs : TypReg L s P) :
    EqReg L r s P :=
  Proofs.heap_valid h hr hs

/-- The system with typed heap equations contains the unrestricted base derivations. -/
theorem ofDer (d : Der (specs N) (effects N) j) : WithHeap j :=
  Proofs.ofDer d

/-- Soundness includes possible divergence and agreement in every frame. -/
theorem WithHeap.sound (d : WithHeap j) : j.Valid :=
  Proofs.withHeap_sound d

/-- Specified inputs satisfy (I9), including those of the additional action. -/
theorem localActions : LocalOutcomes.I9 (specs N) := Proofs.localActions

/-- The two general action/havoc schemas are stable under substitution and framing. -/
theorem HavocRule.inst (h : HavocRule P r s) (σ : Subst Γ Δ) (F : Assn (model N) Δ) :
    HavocRule ((P.substS σ).star F) (r.subst σ) (s.subst σ) :=
  Proofs.havoc_instance h σ F

/-- (I5) holds for every precise resource and arbitrary continuation. -/
theorem HavocRule.agree (h : HavocRule P r s) : AgreeReg r s P := Proofs.havoc_agree h

/-- Include all earlier rules in the system with general havoc equations. -/
theorem WithHeap.toActions (d : WithHeap j) : WithActions j := Proofs.ofHeap d

/-- Unrestricted derivations with the 14 heap equations and both general havoc laws are sound. -/
theorem WithActions.sound (d : WithActions j) : j.Valid := Proofs.withActions_sound d

variable (N)

/-- The laws for eliminating the pinned sequencing rules still hold. -/
theorem thenLaws : ThenLaws (effects N) := Proofs.thenLaws N

/-- All suffixes of the label sequencing rule are representable. -/
theorem represents : Represents (effects N) := fun _ φ => ⟨φ, rfl⟩

/-- At the permissive exit, replacement and fresh-name cancellation
identify the closed trip with an immediate return. -/
theorem trip_eq :
    Der (specs N) (effects N)
      (.eqReg (.arr .unit .top .one) (trip N) (.app .stoup .unit) .emp) :=
  Proofs.trip_eq

/-- The inserted label retains all three guarantees, including read-only behavior. -/
theorem inserted_type :
    Der (specs N) (effects N)
      (.lab .part (boundary N) (inserted N) (boundary N)) :=
  Proofs.inserted_type

/-- The total label receiver avoids invariance on the active stoup. -/
theorem entry_type {Sg : Specs (model N)} :
    Scoped Sg (effects N) True
      (.lab .tot (boundary N) (entry N) (.arr loc .emp .one)) :=
  Proofs.entry_type

/-- The total region receiver also satisfies the local restriction. -/
theorem receiver_type {Sg : Specs (model N)} :
    Scoped Sg (effects N) True
      (.reg .tot (boundary N) (receiver N) .emp Fx.none) :=
  Proofs.receiver_type

/-! ## Failure with the general havoc laws -/

namespace WithActions

/-- No effect works for the substituted label in either mode. -/
theorem no_label (m : Mode) (φ : Fx) :
    ¬ WithActions
      (.lab m (boundary N) ((entry N).ssubst (inserted N)) (.arr loc .emp φ)) :=
  Proofs.blocking.no_label m φ

/-- No effect works for the substituted region in either mode. -/
theorem no_region (m : Mode) (ε : Fx) :
    ¬ WithActions
      (.reg m (boundary N) ((receiver N).ssubst (inserted N)) .emp ε) :=
  Proofs.blocking.no_region m ε

/-- Even the equation obtained by substituting in two reflexive equations fails. -/
theorem no_label_equation (u : RTm (model N) [] finish (.lab (.arr loc))) (φ : Fx) :
    ¬ WithActions
      (.eqLab (boundary N) ((entry N).ssubst (inserted N)) u (.arr loc .emp φ)) :=
  Proofs.blocking.no_label_equation u φ

/-- Any right-hand side is excluded at the stated heap contract. -/
theorem no_region_equation (s : RTm (model N) [] finish .reg) :
    ¬ WithActions
      (.eqReg (boundary N) ((receiver N).ssubst (inserted N)) s .emp) :=
  Proofs.blocking.no_region_equation s

/-- Weakening the inserted label fails even if its output effect is forgotten. -/
theorem no_weakened (m : Mode) (φ : Fx) :
    ¬ WithActions
      (.lab m (boundary N).wk ((inserted N).wk (A := loc)) (.arr .unit (small N) φ)) :=
  Proofs.blocking.no_weakened m φ

end WithActions

/-! ## Corollaries for the 14 heap schemas -/

/-- No effect works for the substituted label in either mode. -/
theorem no_label (m : Mode) (φ : Fx) :
    ¬ WithHeap
      (.lab m (boundary N) ((entry N).ssubst (inserted N)) (.arr loc .emp φ)) :=
  fun h => WithActions.no_label N m φ h.toActions

/-- No effect works for the substituted region in either mode. -/
theorem no_region (m : Mode) (ε : Fx) :
    ¬ WithHeap
      (.reg m (boundary N) ((receiver N).ssubst (inserted N)) .emp ε) :=
  fun h => WithActions.no_region N m ε h.toActions

/-- Even the equation obtained by substituting in two reflexive equations fails. -/
theorem no_label_equation (u : RTm (model N) [] finish (.lab (.arr loc))) (φ : Fx) :
    ¬ WithHeap
      (.eqLab (boundary N) ((entry N).ssubst (inserted N)) u (.arr loc .emp φ)) :=
  fun h => WithActions.no_label_equation N u φ h.toActions

/-- Any right-hand side is excluded at the stated heap contract. -/
theorem no_region_equation (s : RTm (model N) [] finish .reg) :
    ¬ WithHeap
      (.eqReg (boundary N) ((receiver N).ssubst (inserted N)) s .emp) :=
  fun h => WithActions.no_region_equation N s h.toActions

/-- Weakening the inserted label fails even if its output effect is forgotten. -/
theorem no_weakened (m : Mode) (φ : Fx) :
    ¬ WithHeap
      (.lab m (boundary N).wk ((inserted N).wk (A := loc)) (.arr .unit (small N) φ)) :=
  fun h => WithActions.no_weakened N m φ h.toActions

/-- Every base proof of the closed inserted typing uses both replacement and invariance. -/
theorem needs_both :
    let j := Judg.lab (𝓔 := effects N) .part (boundary N) (inserted N) (boundary N)
    ¬ On (specs N) (effects N) NoReplace j ∧
      ¬ On (specs N) (effects N) (· ≠ .roInv) j :=
  Proofs.blocking.needs_both .part

/-- The substituted label still has the claimed semantics on the actual machine. -/
theorem label_valid :
    ValidLab .part (boundary N) ((entry N).ssubst (inserted N)) (.arr loc .emp .one) := fun γ a => by
  rw [RTm.den_ssubst]
  exact Proofs.sound (.sletLab (inserted_type N) (.forgetLab (scoped_der (entry_type N)))) γ a

/-- The substituted region also has the claimed semantics. -/
theorem region_valid :
    ValidReg .part (boundary N) ((receiver N).ssubst (inserted N)) .emp .none := fun γ => by
  rw [RTm.den_ssubst]
  exact Proofs.sound (.sletReg (inserted_type N) (.forgetReg (scoped_der (receiver_type N)))) γ

/-! ## Failure even with two total premises

The same restricted receivers now call a total label. On the real machine
the two values differ and the second cell is released. After redirection
the values agree and the cell remains allocated.
-/

namespace Total

/-- The closed program using two calls to the extra action is provably equal to an immediate return. -/
theorem trip_eq :
    Der (specs N) (effects N)
      (.eqReg (.arr .unit .top .one) (trip N) (.app .stoup .unit) .emp) :=
  Proofs.trip_eq

/-- Total typing of the insertion at the strongest effect. -/
theorem inserted_type :
    Der (specs N) (effects N)
      (.lab .tot (boundary N) (inserted N) (boundary N)) :=
  Proofs.inserted_type

/-- No effect works for the substituted label in either mode. -/
theorem no_label (m : Mode) (φ : Fx) :
    ¬ WithActions
      (.lab m (boundary N) ((entry N).ssubst (inserted N)) (.arr loc .emp φ)) :=
  Signature.Proofs.retaining.no_label m φ

/-- No effect works for the substituted region in either mode. -/
theorem no_region (m : Mode) (ε : Fx) :
    ¬ WithActions
      (.reg m (boundary N) ((receiver N).ssubst (inserted N)) .emp ε) :=
  Signature.Proofs.retaining.no_region m ε

/-- Even the equation obtained by substituting in two reflexive equations fails. -/
theorem no_label_equation (u : RTm (model N) [] finish (.lab (.arr loc))) (φ : Fx) :
    ¬ WithActions
      (.eqLab (boundary N) ((entry N).ssubst (inserted N)) u (.arr loc .emp φ)) :=
  Signature.Proofs.retaining.no_label_equation u φ

/-- Any right-hand side is excluded at the stated heap contract. -/
theorem no_region_equation (s : RTm (model N) [] finish .reg) :
    ¬ WithActions
      (.eqReg (boundary N) ((receiver N).ssubst (inserted N)) s .emp) :=
  Signature.Proofs.retaining.no_region_equation s

/-- Weakening the inserted label fails even if its output effect is forgotten. -/
theorem no_weakened (m : Mode) (φ : Fx) :
    ¬ WithActions
      (.lab m (boundary N).wk ((inserted N).wk (A := loc)) (.arr .unit (small N) φ)) :=
  Signature.Proofs.retaining.no_weakened m φ

/-- Every base proof of the closed inserted typing uses both replacement and invariance. -/
theorem needs_both :
    let j := Judg.lab (𝓔 := effects N) .tot (boundary N) (inserted N) (boundary N)
    ¬ On (specs N) (effects N) NoReplace j ∧
      ¬ On (specs N) (effects N) (· ≠ .roInv) j :=
  Signature.Proofs.retaining.needs_both .tot

/-- The substituted label still has the claimed semantics on the actual machine. -/
theorem label_valid :
    ValidLab .tot (boundary N) ((entry N).ssubst (inserted N)) (.arr loc .emp .one) := fun γ a => by
  rw [RTm.den_ssubst]
  exact Signature.Proofs.sound (.sletLab (inserted_type N) (scoped_der (entry_type N))) γ a

/-- The substituted region also has the claimed semantics. -/
theorem region_valid :
    ValidReg .tot (boundary N) ((receiver N).ssubst (inserted N)) .emp .none := fun γ => by
  rw [RTm.den_ssubst]
  exact Signature.Proofs.sound (.sletReg (inserted_type N) (scoped_der (receiver_type N))) γ

end Total

end SSA.BaseInsertion.Signature
