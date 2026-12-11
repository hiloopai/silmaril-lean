module

import all Silmaril.Logic.Lem.Library.Whole.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
meta import Lean.Util.CollectAxioms

/-! # Checking class equality with an abstract predicate implementation

Eq, its structural equality specification and its selected inline are
from reMs Lem 3802cb04, library/basic_classes.lem. See NOTICES/Lem/LICENSE.
The two additional clients have the same source scheme and operands.
-/

namespace Silmaril.Logic.Lem.Classes.Reconstruction.Whole.EqualityTests
open Elaboration Core
open scoped Shallow
set_option maxRecDepth 65536

private def src := lem_files% ["basic_classes.lem" => "
class ( Eq 'a )
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
val earlier : forall 'a. Eq 'a => 'a -> 'a -> bool
let earlier x y = x = y
let inline {hol;isabelle} (=)  = unsafe_structural_equality
val later : forall 'a. Eq 'a => 'a -> 'a -> bool
let later x y = x = y"]

variable (isa : Bool) (q : (D : TypeModel) → Standard.Predicates D)

private def linked := src.standardWith (if isa then .isabelle else .hol) (some q) (by cases isa <;> lem_rfl)

private def bundle :=
  let p := (linked isa q).prepared
  Library.Whole.bundleWith p (.refl _) p.hooks (.refl _) (.refl _)

private def read := (bundle isa q).readerWith (linked isa q).prepared (.refl _) 32 (linked isa q).prepared.hooks
private def rows := (read isa q).report (linked isa q).development rfl rfl
private theorem covered : (rows isa q).all (·.accepted) := by cases isa <;> lem_rfl

example : (rows isa q).length = 7 := by cases isa <;> lem_rfl

private def checked :=
  (read isa q).certificate (linked isa q).development rfl rfl
    (((read isa q).report_all _ rfl rfl).symm.trans (covered isa q))

example : (checked isa q).tree.Matches
    (Lem.Reconstruction.Expression.Read.Combined.Guarded.alignment (linked isa q).prepared (bundle isa q).law) :=
  (checked isa q).matches

private def sig : Qualified :=
  ⟨Library.Basic.Op.structural.scheme, [⟨Library.Collections.eqType, (0 : Fin 1)⟩]⟩

private def probe (late : Bool) :=
  (Shallow.value? (linked isa q).development ["Basic_classes", if late then "later" else "earlier"] sig.lower).get
    (by cases isa <;> cases late <;> lem_rfl)

private def structural :=
  (Shallow.value? (linked isa q).development Library.Basic.Op.structural.key Library.Basic.Op.structural.scheme).get
    (by cases isa <;> lem_rfl)

private abbrev Dict (A : HOL.Pointed) := (A.carrier → A.carrier → Bool) × (A.carrier → A.carrier → Bool) × Bool
variable (A : HOL.Pointed) (d : Dict A) (x y : A.carrier)

-- The first call is frozen, even for a dictionary that disagrees with equality.
private theorem earlier :
    (probe isa q false).apply (fun _ => A) d x y = d.1 x y := by cases isa <;> lem_rfl

private theorem selected :
    (probe isa q true).apply (fun _ => A) d x y = (structural isa q).apply (fun _ => A) x y := by
  cases isa <;> lem_rfl

private abbrev spine := CrossTarget.Spine.standard (linked isa q)
private def here :=
  ((CrossTarget.Scheduled.sites (spine isa q).development.files).attach.find?
    (fun z => z.val.pub == Library.Basic.structuralSite)).get (by cases isa <;> lem_rfl)

private def evidence :=
  let a := (here isa q).val
  (Library.Basic.Installation.atInstallation? (linked isa q).prepared (.refl _) a.rules a.types a.install).get
    (by cases isa <;> lem_rfl)

-- Obtain the equality law from the actual installation in this same history.
private theorem later : (probe isa q true).apply (fun _ => A) d x y = true ↔ x = y := by
  rw [selected]
  exact (Library.Basic.Installation.designated _ (here isa q).property (evidence isa q)).shallow
    (structural isa q) (by cases isa <;> lem_rfl) (fun _ => A) x y

private abbrev functions : HOL.Pointed := ⟨Nat → Bool, fun _ => false⟩

private theorem pointwise (ds : Dict functions) (f g : Nat → Bool) :
    (probe isa Standard.fullPredicates true).apply (fun _ => functions) ds f g = true ↔ ∀ n, f n = g n :=
  (later isa Standard.fullPredicates functions ds f g).trans ⟨fun h => congrFun h, fun h => funext h⟩

run_cmd do
  for n in [``checked, ``earlier, ``later, ``pointwise] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Classes.Reconstruction.Whole.EqualityTests
