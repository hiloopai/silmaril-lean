module

public import Silmaril.Logic.Lem.Numeric.Shallow.Thms
public import Silmaril.Logic.HOL4.FromLem.Basic.Thms
public import Silmaril.Logic.HOL4.FromLem.Family.Definition
public import Silmaril.Logic.Lem.ToIsabelle.Thms
public import Silmaril.Logic.Lem.Indreln.Binders.Defs
import Silmaril.Proofs.Logic.Lem.Numeric.Shallow.Targets

/-! # Observing and characterizing entire families in the induced target models -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric
open Core (TypeModel Model Fragment Hom Definitions)
open HOL4.FromLem.Family (Vocabulary)
variable {n k : Nat} {T : TypeModel} {F : Fragment}

namespace Scheme
variable (s : Scheme n k)

/-- Fresh HOL4 ground definitions in the layouts of the individual bodies,
all interpreted from the same parent model. -/
noncomputable def hol4Values (v : Vocabulary n) (stem : String) (ds : Definitions F s.fragment)
    (M : @Model T F) : s.Values T :=
  letI := T
  s.valuesEquiv T fun _ c => match c with
    | .mk ν ok => HOL4.FromLem.Family.read v (ds _ (.mk ν ok)) stem M

/-- Decode the new declarations of a single extended Isabelle table. -/
noncomputable def isabelleValues (ds : Definitions F s.fragment) (M : @Model T F) : s.Values T :=
  letI := T
  s.valuesEquiv T ((ToIsabelle.decodeTable (ToIsabelle.extend ds (ToIsabelle.encodeTable M))).reduct Hom.right)

variable {M : @Model (Vector.types T) F}
  (D : @Pattern.Includes (Vector.types T) _ _ M (@Core.Data.model (Vector.types T)))
  (V : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T)) (e : s.Body F)

theorem hol4_compile (v : Vocabulary n) (stem : String) :
    letI := Vector.types T
    s.hol4Values v stem (s.definitions D.hom V.hom e) M = s.denote M e := by
  let _ := Vector.types T
  funext ν ok δ
  exact congrArg (cast (congrArg HOL.Pointed.carrier (s.body.denote_erase ν δ)))
    ((HOL4.FromLem.Family.read_eq _ _ _ _ _).trans (s.eval_instance D V e ν ok δ))

theorem isabelle_compile :
    letI := Vector.types T
    s.isabelleValues (s.definitions D.hom V.hom e) M = s.denote M e := by
  let _ := Vector.types T
  rw [isabelleValues, ToIsabelle.decode_extend, ToIsabelle.decodeTable_encodeTable]
  exact s.denote_compile D V e

end Scheme

namespace Family
variable (f : Family F) {M : @Model (Vector.types T) F}
  (D : @Pattern.Includes (Vector.types T) _ _ M (@Core.Data.model (Vector.types T)))
  (V : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T)) (e : f.scheme.Body F)

/-- A complete set of equations at the published name. Each comparison
shares one allocation between the name and the compiled right side. -/
theorem hol4_equations_iff (v : Vocabulary f.arity) :
    letI := Vector.types T
    (∀ ν ok, HOL4.FromLem.Family.family.holds ⟨_, M⟩
      (HOL4.FromLem.Basic.comparison v (Indreln.Binders.global (f.symbol ν ok)) (e.lower D.hom V.hom ν ok))) ↔
    f.denote M = f.scheme.denote M e := by
  let _ := Vector.types T
  simp only [HOL4.FromLem.Basic.comparison_iff, ← Scheme.denote_compile D V]
  exact Proofs.equations f.scheme f.hom (f.scheme.definitions D.hom V.hom e) M

theorem isabelle_equations_iff :
    letI := Vector.types T
    (∀ ν ok, ToIsabelle.family.holds ⟨_, M⟩
      (ToIsabelle.comparison (Indreln.Binders.global (f.symbol ν ok)) (e.lower D.hom V.hom ν ok))) ↔
    f.denote M = f.scheme.denote M e := by
  let _ := Vector.types T
  simp only [ToIsabelle.comparison_iff, ← Scheme.denote_compile D V]
  exact Proofs.equations f.scheme f.hom (f.scheme.definitions D.hom V.hom e) M

end Family
end Silmaril.Logic.Lem.Numeric
