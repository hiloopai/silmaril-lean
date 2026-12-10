module

import Silmaril.Logic.Isabelle.Logics.ILL.Thms
import Silmaril.Logic.Isabelle.Logics.ILL.Quotation.Defs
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

open scoped Quotation

example (p q r : Formula) : isa_ill%[p >< q -o r && !0] =
    .tens p (.lconj (.limp q r) (.bang .zero)) := rfl

example (p : Formula) : isa_ill%[~p o-o (1 ++ I)] = .liff (.aneg p) (.ldisj .top .eye) := rfl

example (G : Context) (p : Formula) : isa_ill_seq%[p, $G, p ⊢ p] = .seq (p :: (G ++ [p])) p := rfl

example (p : Formula) : isa_ill_seq%[promaux{ || !p || p}] = .prom [] [.bang p] p := rfl

example : Inventory.check isa_ill_seq%[‹.atom 1› :=: !‹.atom 1›] = true := by decide

example : (∀ m, sat m isa_ill_seq%[⊢ I]) ∧
    ¬ (logic.{0} Restricted.axioms).Derives Ground.signature ∅ (sentence isa_ill_seq%[⊢ I]) :=
  ⟨Restricted.eye_valid, Restricted.pure_not_eye⟩

#check_failure isa_ill%[2]
#guard_msgs (drop info) in
#check_failure isa_ill_seq%[‹(0 : Nat)› ⊢ I]

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``derives_iff, ``pure_sequent, ``no_matching_model, ``Restricted.axioms_lt,
      ``Restricted.outside_resource_image, ``Restricted.pure_not_top, ``Restricted.pure_not_eye,
      ``Inventory.check_iff_pure, ``Inventory.iso, ``Restricted.pure_iff_separation,
      ``Restricted.pure_iff_perm, ``Restricted.resourceIso, ``Restricted.separation_iff] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.Logics.ILL
