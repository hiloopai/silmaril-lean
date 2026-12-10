module

import Silmaril.Logic.Isabelle.Logics.ILL.Thms
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Isabelle.Logics.ILL

example (p : Formula) :
    (logic.{0} Restricted.axioms).Derives Ground.signature ∅
      (sentence (.seq [.bang p] (.tens p p))) :=
  (Ground.derives_empty_iff restricted code _).mp (bang_duplicates p)

example :
    ¬ (logic.{0} Restricted.axioms).Derives Ground.signature ∅
      (sentence (.seq [.atom 1] (.tens (.atom 1) (.atom 1)))) :=
  fun d => cannot_duplicate ((Ground.derives_empty_iff restricted code _).mpr d)

example : (logic.{0} axioms).Derives Ground.signature ∅ (sentence (.seq [] .zero)) :=
  pure_sequent [] .zero

example : ¬ (logic.{0} Restricted.axioms).Derives Ground.signature ∅ (sentence (.seq [] .zero)) :=
  Restricted.pure_not_zero

example : sentence (.seq [.atom 0, .atom 1] .eye) ≠ sentence (.seq [.atom 1, .atom 0] .eye) :=
  (Ground.sentence_injective code).ne (by decide)

end Silmaril.Logic.Isabelle.Logics.ILL

namespace Silmaril.Logic.Isabelle.Logics.ILL.Restricted

private def p := Formula.atom 1
private def q := Formula.atom 2
private theorem input : ∀ a ∈ [.tens p q, p], Tensor a :=
  List.forall_mem_cons.mpr ⟨.tens (.atom 1) (.atom 2), List.forall_mem_singleton.mpr (.atom 1)⟩

example : (logic.{0} axioms).Derives Ground.signature ∅
    (sentence (.seq [.tens p q, p] (.tens q (.tens p p)))) :=
  (pure_iff_perm input (.tens (.atom 2) (.tens (.atom 1) (.atom 1)))).mpr (by decide)

example : ¬ (logic.{0} axioms).Derives Ground.signature ∅
    (sentence (.seq [.tens p q, p] (.tens p (.tens q q)))) :=
  (pure_iff_perm input (.tens (.atom 1) (.tens (.atom 2) (.atom 2)))).not.mpr (by decide)

end Silmaril.Logic.Isabelle.Logics.ILL.Restricted

namespace Silmaril.Logic.Isabelle.Logics.ILL

example : Inventory.check (.ctx [.atom 1, .atom 2, .atom 1] [.bang (.atom 1), .atom 2]) =
    true := by decide

example : Inventory.check (.ctx [.atom 1, .atom 2, .atom 1] [.bang (.atom 2), .atom 2]) =
    false := by decide

example : Inventory.check (.prom [.atom 1] [.bang .eye] .zero) = true := by decide
example : Inventory.check (.prom [.bang .eye] [.atom 1] .zero) = false := by decide

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``derives_iff, ``pure_sequent, ``no_matching_model, ``Restricted.axioms_lt,
      ``Inventory.check_iff_pure, ``Inventory.iso, ``Restricted.pure_iff_separation,
      ``Restricted.pure_iff_perm, ``Restricted.resourceIso, ``Restricted.separation_iff] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.Logics.ILL
