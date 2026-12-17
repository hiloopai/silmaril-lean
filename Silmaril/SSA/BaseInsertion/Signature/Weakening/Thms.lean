module

public import Silmaril.SSA.BaseInsertion.Signature.Weakening.Defs
public import Silmaril.SSA.BaseInsertion.Signature.VectorRules.Thms
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Weakening.Compare
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Weakening.Distinguish

/-! # Weakening fails with typed heap equations in an extended signature

New results for Neel Krishnaswami's *ssa-v2*, base §§1.1, 4.7–4.10
and 6.1 (S2). See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/signature-weakening.md`.
-/

public section
noncomputable section
namespace SSA.BaseInsertion.Signature.Weakening
open Nom Ref SepAlg BaseStructure Conservativity.Sequential

variable (N : Type) [DecidableEq N] [Infinite N] {Γ : Ctx sig}
local notation "Md" => model N
local notation "D" => Der (specs N) (effects N)

/-! ## Ordinary derivations with the five built-ins and the extra action -/

/-- Both producers have a total nonblocking and deterministic typing at
the empty exit in every context, including the added location. -/
theorem endpoints :
    D (.reg (Γ := Γ) .tot (.arr value .emp .one) (embed Md indirect) .emp Fx.detNb) ∧
    D (.reg (Γ := Γ) .tot (.arr value .emp .one) (embed Md direct) .emp Fx.detNb) :=
  ⟨Proofs.indirect_emp, Proofs.direct_emp⟩

/-- In the empty context either producer also meets the one-name
specification of §4.10. -/
theorem private_endpoints :
    D (.reg (Γ := []) .tot (.arr value (privateReturn N) .one) (embed Md indirect) .emp Fx.detNb) ∧
    D (.reg (Γ := []) .tot (.arr value (privateReturn N) .one) (embed Md direct) .emp Fx.detNb) :=
  ⟨Proofs.indirect_closed, Proofs.direct_fresh BaseStructure.Weakening.alloc⟩

/-- Replacement compares the two real regions. The conclusion has no
freshness condition on the result and no ghost operations. -/
theorem regions : D (equation N) := Proofs.compare Proofs.indirect_closed

/-- Equality also holds as unit labels at any entry grade. -/
theorem labels (φ : Fx) : D (labelEquation N φ) := Proofs.compare_labels Proofs.indirect_closed φ

/-- Choosing between these two programs has a deterministic grade. -/
theorem region : D (regionTyping N .tot Fx.detNb) := Proofs.deterministic Proofs.indirect_closed

/-- The label typing retains the same grade. -/
theorem label : D (labelTyping N .tot Fx.detNb) := Proofs.deterministic_label Proofs.indirect_closed

/-! ## A test on the redirected program -/

/-- On an empty heap the redirected indirect producer can return the
visible argument as a free name. The final heap is empty. -/
theorem visible (a : N) :
    (Md).M.ExitsTo ((redirect (Γ := [loc]) .z (embed Md indirect)).den (PUnit.unit, a)) emp
      (Res.mk ∅ (Val.name a, emp)) :=
  Proofs.visible a

/-- No closed region can produce that outcome on empty input. -/
theorem invisible (r : RTm Md [] (.arr value) .reg) (a : N) :
    ¬ (Md).M.ExitsTo (r.den PUnit.unit) emp (Res.mk ∅ (Val.name a, emp)) :=
  Proofs.invisible r a

/-- After redirection both replies of the standard scheduler can lead
to exits, distinct even as nominal outcomes. -/
theorem two_outcomes (a : N) :
    let t := (redirect (Γ := [loc]) .z (embed Md scheduled)).den (PUnit.unit, a)
    ∃ o, o ≠ Res.mk ∅ (Val.name a, emp) ∧
      (Md).M.ExitsTo t emp o ∧ (Md).M.ExitsTo t emp (Res.mk ∅ (Val.name a, emp)) :=
  Proofs.two_outcomes a

/-! ## All four failures in the larger calculus -/

/-- The literal shifted equation has no proof even with vector
replacement and the typed action equations. -/
theorem no_equation : ¬ WithVectors (wk loc (equation N)) := Proofs.no_equation

/-- No choice of entry grade repairs the label equation. -/
theorem no_labels (φ : Fx) : ¬ WithVectors (wk loc (labelEquation N φ)) := Proofs.no_labels φ

/-- Even a partial typing cannot retain determinism of the scheduler. -/
theorem no_region (m : Mode) (ε : Fx) (hd : ε.det) :
    ¬ WithVectors (wk loc (regionTyping N m ε)) := Proofs.no_region m ε hd

/-- The same exclusion holds at the constant unit label. -/
theorem no_label (m : Mode) (ε : Fx) (hd : ε.det) :
    ¬ WithVectors (wk loc (labelTyping N m ε)) := Proofs.no_label m ε hd

/-- The syntactic S2 principle fails in the system with typed schemas. -/
theorem not_weakening :
    ¬ (∀ (j : Judg Md (effects N)), WithVectors j → WithVectors (wk loc j)) :=
  fun h => no_equation N (h _ (.of_der (regions N)))

/-- A concrete failure with the real predicate distinguished on region generators. -/
theorem real_failure :
    Graded (unmarked (equation N)) ∧ ¬ Graded (wk loc (unmarked (equation N))) :=
  unmarked_failure (regions N) (no_equation N)

/-! ## What survives -/

/-- In the actual machine all four judgments weaken semantically. -/
theorem valid_wk {j : Judg Md (effects N)} (h : WithVectors j) (A : sig.Ty) : (wk A j).Valid :=
  BaseStructure.Weakening.valid_wk (effectSubst N) h.sound A

/-- The original contracts still prove totality and nonblocking under
an arbitrary binder. -/
theorem weakened_nb (A : sig.Ty) :
    D (wk A (regionTyping N .tot Fx.nbOnly)) ∧ D (wk A (labelTyping N .tot Fx.nbOnly)) :=
  Proofs.weakened_nb A

/-- With the extra allocator's exact stored-value contract the same
four weakenings are derivable, for every binder, without heap equations. -/
theorem exact_repair (A : sig.Ty) (φ : Fx) :
    Der (exactSpecs N) (effects N) (wk A (equation N)) ∧
    Der (exactSpecs N) (effects N) (wk A (labelEquation N φ)) ∧
    Der (exactSpecs N) (effects N) (wk A (regionTyping N .tot Fx.detNb)) ∧
    Der (exactSpecs N) (effects N) (wk A (labelTyping N .tot Fx.detNb)) :=
  Proofs.exact_repair A φ

end SSA.BaseInsertion.Signature.Weakening
