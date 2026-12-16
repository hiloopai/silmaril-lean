module

public import Silmaril.SSA.BaseInsertion.Defs
import Silmaril.Proofs.SSA.BaseInsertion.Certified
import Silmaril.Proofs.SSA.BaseInsertion.Trip
import Silmaril.Proofs.SSA.BaseInsertion.Return
import Silmaril.Proofs.SSA.BaseInsertion.Failure

/-!
# The receiver-only condition in S4

New counterexamples for Neel Krishnaswami's *ssa-v2*, theory and proof §1.6,
in his pinned base judgment. The only changed contract is allocation.
Its validity is `SSA.BaseStructure.Weakening.specs_valid`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-v2/comparisons/base-insertion.md`.
-/

public section

namespace SSA.BaseInsertion

open Nom Ref SSA.Std BaseStructure

variable (N : Type) [DecidableEq N] [Infinite N]

/-- At the permissive exit, replacement and fresh-name cancellation
identify the closed trip with an immediate return. -/
theorem trip_eq :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqReg (.arr .unit .top .one) (trip N) (.app .stoup .unit) .emp) :=
  Proofs.trip_eq

/-- The inserted label retains all three guarantees, including read-only behavior. -/
theorem inserted_type :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.lab .part (boundary N) (inserted N) (boundary N)) :=
  Proofs.inserted_type

/-- The total label receiver avoids invariance on the active stoup. -/
theorem entry_type {Sg : Specs (model N)} :
    Scoped Sg (HeapTypicality.effects N) True
      (.lab .tot (boundary N) (entry N) (.arr loc .emp .one)) :=
  Proofs.entry_type

/-- The total region receiver also satisfies the local restriction. -/
theorem receiver_type {Sg : Specs (model N)} :
    Scoped Sg (HeapTypicality.effects N) True
      (.reg .tot (boundary N) (receiver N) .emp Fx.none) :=
  Proofs.receiver_type

/-- No effect works for the substituted label in either mode. -/
theorem no_label (m : Mode) (φ : Fx) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.lab m (boundary N) ((entry N).ssubst (inserted N)) (.arr loc .emp φ)) :=
  Proofs.blocking.no_label m φ

/-- No effect works for the substituted region in either mode. -/
theorem no_region (m : Mode) (ε : Fx) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg m (boundary N) ((receiver N).ssubst (inserted N)) .emp ε) :=
  Proofs.blocking.no_region m ε

/-- Even the equation obtained by substituting in two reflexive equations fails. -/
theorem no_label_equation (u : RTm (model N) [] finish (.lab (.arr loc))) (φ : Fx) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqLab (boundary N) ((entry N).ssubst (inserted N)) u (.arr loc .emp φ)) :=
  Proofs.blocking.no_label_equation u φ

/-- Any right-hand side is excluded at the stated heap contract. -/
theorem no_region_equation (s : RTm (model N) [] finish .reg) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqReg (boundary N) ((receiver N).ssubst (inserted N)) s .emp) :=
  Proofs.blocking.no_region_equation s

/-- Weakening the inserted label fails even if its output effect is forgotten. -/
theorem no_weakened (m : Mode) (φ : Fx) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.lab m (boundary N).wk ((inserted N).wk (A := loc)) (.arr .unit (small N) φ)) :=
  Proofs.blocking.no_weakened m φ

/-- Every proof of the closed inserted typing uses both replacement and invariance. -/
theorem needs_both :
    let j := Judg.lab (𝓔 := HeapTypicality.effects N) .part (boundary N) (inserted N) (boundary N)
    ¬ On (Weakening.specs N) (HeapTypicality.effects N) NoReplace j ∧
      ¬ On (Weakening.specs N) (HeapTypicality.effects N) Standard.NoInv j :=
  Proofs.blocking.needs_both .part

/-- The substituted label still has the claimed semantics on the actual machine. -/
theorem label_valid :
    ValidLab .part (boundary N) ((entry N).ssubst (inserted N)) (.arr loc .emp .one) := fun γ a => by
  rw [RTm.den_ssubst]
  exact Weakening.sound (.sletLab (inserted_type N) (.forgetLab (scoped_der (entry_type N)))) γ a

/-- The substituted region also has the claimed semantics. -/
theorem region_valid :
    ValidReg .part (boundary N) ((receiver N).ssubst (inserted N)) .emp .none := fun γ => by
  rw [RTm.den_ssubst]
  exact Weakening.sound (.sletReg (inserted_type N) (.forgetReg (scoped_der (receiver_type N)))) γ

/-! ## Failure even with two total premises

The same restricted receivers now call a total label. On the real machine
the two values differ and the second cell is released. After redirection
the values agree and the cell remains allocated.
-/

namespace Total

/-- The closed two-allocation program is provably equal to an immediate return. -/
theorem trip_eq :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqReg (.arr .unit .top .one) (trip N) (.app .stoup .unit) .emp) :=
  Proofs.trip_eq

/-- Total typing of the insertion at the strongest effect. -/
theorem inserted_type :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.lab .tot (boundary N) (inserted N) (boundary N)) :=
  Proofs.inserted_type

/-- No effect works for the substituted label in either mode. -/
theorem no_label (m : Mode) (φ : Fx) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.lab m (boundary N) ((entry N).ssubst (inserted N)) (.arr loc .emp φ)) :=
  BaseInsertion.Proofs.retaining.no_label m φ

/-- No effect works for the substituted region in either mode. -/
theorem no_region (m : Mode) (ε : Fx) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg m (boundary N) ((receiver N).ssubst (inserted N)) .emp ε) :=
  BaseInsertion.Proofs.retaining.no_region m ε

/-- Even the equation obtained by substituting in two reflexive equations fails. -/
theorem no_label_equation (u : RTm (model N) [] finish (.lab (.arr loc))) (φ : Fx) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqLab (boundary N) ((entry N).ssubst (inserted N)) u (.arr loc .emp φ)) :=
  BaseInsertion.Proofs.retaining.no_label_equation u φ

/-- Any right-hand side is excluded at the stated heap contract. -/
theorem no_region_equation (s : RTm (model N) [] finish .reg) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqReg (boundary N) ((receiver N).ssubst (inserted N)) s .emp) :=
  BaseInsertion.Proofs.retaining.no_region_equation s

/-- Weakening the inserted label fails even if its output effect is forgotten. -/
theorem no_weakened (m : Mode) (φ : Fx) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.lab m (boundary N).wk ((inserted N).wk (A := loc)) (.arr .unit (small N) φ)) :=
  BaseInsertion.Proofs.retaining.no_weakened m φ

/-- Every proof of the closed inserted typing uses both replacement and invariance. -/
theorem needs_both :
    let j := Judg.lab (𝓔 := HeapTypicality.effects N) .tot (boundary N) (inserted N) (boundary N)
    ¬ On (Weakening.specs N) (HeapTypicality.effects N) NoReplace j ∧
      ¬ On (Weakening.specs N) (HeapTypicality.effects N) Standard.NoInv j :=
  BaseInsertion.Proofs.retaining.needs_both .tot

/-- The substituted label still has the claimed semantics on the actual machine. -/
theorem label_valid :
    ValidLab .tot (boundary N) ((entry N).ssubst (inserted N)) (.arr loc .emp .one) := fun γ a => by
  rw [RTm.den_ssubst]
  exact Weakening.sound (.sletLab (inserted_type N) (scoped_der (entry_type N))) γ a

/-- The substituted region also has the claimed semantics. -/
theorem region_valid :
    ValidReg .tot (boundary N) ((receiver N).ssubst (inserted N)) .emp .none := fun γ => by
  rw [RTm.den_ssubst]
  exact Weakening.sound (.sletReg (inserted_type N) (scoped_der (receiver_type N))) γ

end Total

/-! ## A repair with the unchanged standard contracts

The inserted derivation may use both rules. At each replacement the
producer has a `Standard.Producer` certificate. The receivers and the two
equations require no producer certificates.
-/

open BaseStructure.Standard (WithProducers)

variable {N} {Γ : Ctx sig}
variable {m n : Mode} {l k z : sig.LTy} {L : LTyR (model N) Γ l}
  {M : LTyR (model N) Γ k} {K : LTyR (model N) Γ z}
  {t t' : RTm (model N) Γ l (.lab k)} {r r' : RTm (model N) Γ k .reg}
  {u u' : RTm (model N) Γ k (.lab z)} {P : Assn (model N) Γ} {ε ε' : Fx}

/-- Region S4 preserves the effect including the exits. -/
theorem certified_reg (hr : Scoped (Std.specs N) (HeapTypicality.effects N) True (.reg m M r P ε))
    (hm : Mode.Below n m) (ht : WithProducers (.lab n L t M)) :
    Der (Std.specs N) (HeapTypicality.effects N) (.reg n L (r.ssubst t) P ε) :=
  Proofs.certified_reg hr hm ht

/-- Label S4 preserves the full output type. -/
theorem certified_lab (hu : Scoped (Std.specs N) (HeapTypicality.effects N) True (.lab m M u K))
    (hm : Mode.Below n m) (ht : WithProducers (.lab n L t M)) :
    Der (Std.specs N) (HeapTypicality.effects N) (.lab n L (u.ssubst t) K) :=
  Proofs.certified_lab hu hm ht

/-- Region equations can use all rules. -/
theorem certified_eqReg
    (ht : WithProducers (.lab .part L t M)) (ht' : WithProducers (.lab .part L t' M))
    (hr : Scoped (Std.specs N) (HeapTypicality.effects N) True (.reg .part M r P ε))
    (hr' : Scoped (Std.specs N) (HeapTypicality.effects N) True (.reg .part M r' P ε'))
    (et : Der (Std.specs N) (HeapTypicality.effects N) (.eqLab L t t' M))
    (er : Der (Std.specs N) (HeapTypicality.effects N) (.eqReg M r r' P)) :
    Der (Std.specs N) (HeapTypicality.effects N) (.eqReg L (r.ssubst t) (r'.ssubst t') P) :=
  Proofs.certified_eqReg ht ht' hr hr' et er

/-- Label equations can use all rules. -/
theorem certified_eqLab
    (ht : WithProducers (.lab .part L t M)) (ht' : WithProducers (.lab .part L t' M))
    (hu : Scoped (Std.specs N) (HeapTypicality.effects N) True (.lab .part M u K))
    (hu' : Scoped (Std.specs N) (HeapTypicality.effects N) True (.lab .part M u' K))
    (et : Der (Std.specs N) (HeapTypicality.effects N) (.eqLab L t t' M))
    (eu : Der (Std.specs N) (HeapTypicality.effects N) (.eqLab M u u' K)) :
    Der (Std.specs N) (HeapTypicality.effects N) (.eqLab L (u.ssubst t) (u'.ssubst t') K) :=
  Proofs.certified_eqLab ht ht' hu hu' et eu

end SSA.BaseInsertion
