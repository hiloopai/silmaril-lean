module

public import Silmaril.Logic.Lem.Classes.Adapter.ListMinus.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists.Thms
import Silmaril.Proofs.Logic.Lem.Classes.Adapter.ListMinus
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The inferred scheme and the behavior of OCaml Light list difference -/

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.ListMinus
open Core
open Recursion.Spine.Ordered.Qualified.Lists (Dict select selected target supply)
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section

variable (isa inlineEq : Bool) (δ : TyEnv 1) (dm : Dict (δ 0).carrier) (xs ys : List (δ 0).carrier)

theorem linked :
    Standard.linkSources (target isa) (sources inlineEq) (supply inlineEq) = .ok (program isa inlineEq) :=
  (input inlineEq).standardWith_ok _

/-- The original class identity also survives when the target replaces the equality method. -/
theorem inferred :
    (minus isa inlineEq).key = ["Caml_typedef", "list_minus"] ∧
      (context isa inlineEq).qualified.lookup ["Caml_typedef", "list_minus"] = some minusType := by
  cases isa <;> cases inlineEq <;> constructor <;> lem_rfl

/-- Repeated surviving elements stay in their original order. No equality laws are assumed. -/
theorem value :
    (minus isa inlineEq).apply δ dm xs ys = xs.filter (fun x => !ys.any (select isa inlineEq δ dm x)) :=
  Proofs.value ..

/-- Ordinary difference on all inputs characterizes structural equality of the selected method. -/
theorem membership_iff :
    (∀ (xs ys : List (δ 0).carrier) x,
      x ∈ (show List (δ 0).carrier from (minus isa inlineEq).apply δ dm xs ys) ↔ x ∈ xs ∧ x ∉ ys) ↔
      Library.Lists.Equality.Structural (select isa inlineEq δ dm) :=
  Proofs.membership_iff ..

/-- Both HOL adaptations realize the target inline independently of dictionary contents. -/
theorem mem_inline (x : (δ 0).carrier) :
    x ∈ (show List (δ 0).carrier from (minus isa true).apply δ dm xs ys) ↔ x ∈ xs ∧ x ∉ ys :=
  (membership_iff isa true δ dm).2 (selected isa δ dm) xs ys x

end
end Silmaril.Logic.Lem.Classes.Adapter.ListMinus
