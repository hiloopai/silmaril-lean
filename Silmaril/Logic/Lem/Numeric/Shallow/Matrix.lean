module

public import Silmaril.Logic.Lem.Numeric.Shallow.Targets
import Silmaril.Logic.Lem.Numeric.Shallow.Standard
public import Silmaril.Logic.Lem.Numeric.Adapter.Standard.Thms
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The parsed Matrix.cell family as a native function and two target equations -/

public section
namespace Silmaril.Logic.Lem.Numeric.Matrix
open scoped Shallow
open Core (NumExpr TypeModel Fragment Model TyEnv)

def files := lem_files% ["matrix.lem" => "
val cell : forall 'a ''s ''w ''i ''j. ''w >= ''i + 1, ''s >= ''j + 1 => vector 'a (''s * ''w) -> 'a
let cell xs = xs.[''s * ''i + ''j]"]

def name : Surface.Path := ⟨⟨default, "Matrix"⟩, [⟨default, "cell"⟩]⟩

abbrev len : NumExpr 4 := .mul (.var 0) (.var 1)
abbrev start : NumExpr 4 := .mul (.var 0) (.var 2)
abbrev stop : NumExpr 4 := .mul (.var 0) (.add (.var 2) (.lit 1))
abbrev pos : NumExpr 4 := .add start (.var 3)

-- The nominal profile indexes its two singleton argument lists by Fin 1.
abbrev arg : Ty 1 4 :=
  .named vectorHead ([len] : List (NumExpr 4)).get (Datatype.Template.arguments ([.param 0] : List (Ty 1 4)))
abbrev profile : FamilyProfile := ⟨1, 4,
  ⟨[.le (.add (.var 2) (.lit 1)) (.var 1), .le (.add (.var 3) (.lit 1)) (.var 0)], .arr arg (.param 0)⟩⟩
abbrev sc := profile.scheme

theorem admitted (s w i j : Nat) (a b : Core.Ty 0) :
    Adapter.InstanceType profile [s, w, i, j] [a] b ↔ i < w ∧ j < s ∧ b = .arr (Vector.vec a (s * w)) a := by
  simp only [Adapter.InstanceType, profile, arg, Satisfies, Datatype.Template.arguments_eq]
  simp only [List.forall_mem_cons, and_assoc]
  simp [Constraint.holds, Ty.erase, NumExpr.eval, Core.Ty.specialize, Core.Ty.subst, Core.mappedArgs_eq, Vector.vec, len]

theorem end_eq : Entails sc.ranges (.eq (.add start (.var 0)) stop) := Solver.sound (by decide +kernel)
theorem fits : Entails sc.ranges (.le stop len) := Solver.sound (by decide +kernel)
theorem column : Entails sc.ranges (.le (.add (.var 3) (.lit 1)) (.var 0)) := Solver.sound (by decide +kernel)
theorem in_bounds : Entails sc.ranges (.le (.add pos (.lit 1)) len) :=
  slice_index_bound end_eq fits column

private theorem agree : arg = .vector (.param 0) len := by
  unfold arg Ty.vector
  congr 1; funext i; simp

private def input (F : Fragment) :
    Expr F sc.ranges ((show Context 1 4 0 from fun _ => Fin.elim0).push arg) (.vector (.param 0) len) :=
  .convert (.leaf (a := arg) fun _ _ => .var 0) (fun ν _ => congrArg (Ty.erase ν) agree)

private def direct (F : Fragment) : sc.Body F :=
  .convert (.lam ((input F).index pos in_bounds)) (fun _ _ => rfl)

/-- An alternative body for the target equations. Select a whole
half-open row and then its column. -/
def byRow (F : Fragment) : sc.Body F :=
  .lam (((input F).slice start stop (.var 0) end_eq fits).index (.var 3) column)

/-- Native specification. Only the two coordinate bounds restrict
the inputs. The element carrier and the contents are arbitrary. -/
@[expose] def position (T : TypeModel) : sc.Values (Vector.types T) :=
  fun ν ok _ xs => xs ⟨ν 0 * ν 2 + ν 3, in_bounds ν ok⟩

private theorem input_eq {T} (ν : Assignment 4) (δ : TyEnv 1) (xs : Fin (ν 0 * ν 1) → (δ 0).carrier) :
    letI := Vector.types T
    (congrArg (Ty.erase ν) agree ▸ (show Core.Val δ (arg.erase ν) from xs) :
      Core.Val δ ((Ty.vector (.param 0) len).erase ν)) = xs :=
  eq_of_heq (eqRec_heq _ _)

private theorem positional {T F} (M : @Model (Vector.types T) F) :
    sc.denote M (direct F) = position T := by
  funext ν ok δ xs
  exact congrFun (input_eq (T := T) ν δ xs) _

theorem byRow_value {T F} (M : @Model (Vector.types T) F) :
    sc.denote M (byRow F) = position T := positional M

variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)

def linked := files.standard t (by rcases ht with rfl | rfl <;> lem_rfl)

theorem linked_ok : Standard.linkSources t _ = .ok (linked ht) := files.standard_ok _

def cell := (Shallow.family? (linked ht).development (Elaboration.components name) profile).get
  (by rcases ht with rfl | rfl <;> lem_rfl)

theorem key : (cell ht).key = ["Matrix", "cell"] := by rcases ht with rfl | rfl <;> lem_rfl

theorem specializes (s w i j : Nat) (a b : Core.Ty 0) :
    (∃ u, (linked ht).specialize name [s, w, i, j] [a] b = .ok u) ↔
      i < w ∧ j < s ∧ b = .arr (Vector.vec a (s * w)) a := by
  refine (Adapter.standard_specialize_at _ (cell ht).resolves (cell ht).found).trans ?_
  exact ⟨fun h => (admitted ..).mp h.2.2, fun h =>
    ⟨by rcases ht with rfl | rfl <;> lem_rfl, by rcases ht with rfl | rfl <;> lem_rfl, (admitted ..).mpr h⟩⟩

theorem carriers : (linked ht).development.world.types = Vector.types (linked ht).prepared.types :=
  (linked ht).development.files.extension.types_eq.trans (linked ht).prepared.vectors.symm

private abbrev initial (p : Standard.Prepared t) := Elaboration.World.start p.rules p.types
private def vec (p : Standard.Prepared t) :=
  (Adapter.operations {p.numericPart with primitives := p.vectors.symm ▸ p.numericPart.primitives}
    (w := initial p) rfl p.vectors.symm).vec
private def data (p : Standard.Prepared t) := (initial p).dataIncludes rfl p.vectors.symm
private def expanded (p : Standard.Prepared t) :=
  (initial p).install (Adapter.batch p.vectors.symm (data p) (vec p) sc (direct _) ["Matrix", "cell"])

-- Kernel reduction identifies the installed batch. Its model law
-- handles transport along the prepared vector carrier equality.
private theorem world_eq : (linked ht).development.world = expanded (linked ht).prepared := by
  rcases ht with rfl | rfl <;> lem_rfl

private theorem realizes (p : Standard.Prepared t) (z : Elaboration.World) (same : z = expanded p)
    (hd : z.types = Vector.types p.types) :
    ∃ i : Adapter.Realization ((initial p).runtimeAt p.vectors.symm) sc (direct _) (z.runtimeAt hd),
      z.familyAt ["Matrix", "cell"] = some i.family := by
  subst z
  exact Adapter.realizes_batch _ (data p) (vec p) sc (direct _) _ rfl

/-- The whole function exported from the literal file. -/
theorem value : (cell ht).atModel (carriers ht) = position (linked ht).prepared.types := by
  obtain ⟨i, found⟩ := realizes (linked ht).prepared _ (world_eq ht) (carriers ht)
  exact ((cell ht).realized (carriers ht) i ((key ht).symm ▸ found)).trans (positional _)

/-- Any typed client of the original file observes the same position.
The two hidden parameters remain part of the symbol identity. -/
theorem imported (s w i j : Nat) (a : Core.Ty 0)
    (u : Adapter.Imported (linked ht).development.world (Elaboration.publicNames (linked ht).development.exports)
      name [s, w, i, j] [a] (.arr (Vector.vec a (s*w)) a)) :
    letI := Vector.types (linked ht).prepared.types
    ∃ lt : s*i+j < s*w, ∀ xs : Fin (s*w) → Core.Val Fin.elim0 a,
      u.term.value ((linked ht).development.world.runtimeAt (carriers ht)) Fin.elim0 xs = xs ⟨s*i+j, lt⟩ := by
  obtain ⟨ok, _, eq⟩ := (cell ht).imported u (carriers ht) (cell ht).resolves rfl rfl
  rw [value ht] at eq
  exact ⟨in_bounds _ ok, fun xs => congrFun (eq_of_heq eq) xs⟩

def operators := (linked ht).development.files.extension.includes (linked ht).prepared.vectors.symm
  (vec (linked ht).prepared)

def primitives := (linked ht).development.files.extension.includes (linked ht).prepared.vectors.symm
  (data (linked ht).prepared)

theorem hol4 (v : HOL4.FromLem.Family.Vocabulary 1) :
    letI := Vector.types (linked ht).prepared.types
    ∀ ν ok, HOL4.FromLem.Family.family.holds ⟨_, (linked ht).development.world.runtimeAt (carriers ht)⟩
      (HOL4.FromLem.Basic.comparison v (Indreln.Binders.global ((cell ht).family.symbol ν ok))
        ((byRow _).lower (primitives ht).hom (operators ht).hom ν ok)) :=
  ((cell ht).family.hol4_equations_iff (primitives ht) (operators ht) (byRow _) v).mpr
    ((value ht).trans (byRow_value _).symm)

theorem isabelle :
    letI := Vector.types (linked ht).prepared.types
    ∀ ν ok, ToIsabelle.family.holds ⟨_, (linked ht).development.world.runtimeAt (carriers ht)⟩
      (ToIsabelle.comparison (Indreln.Binders.global ((cell ht).family.symbol ν ok))
        ((byRow _).lower (primitives ht).hom (operators ht).hom ν ok)) :=
  ((cell ht).family.isabelle_equations_iff (primitives ht) (operators ht) (byRow _)).mpr
    ((value ht).trans (byRow_value _).symm)

end Silmaril.Logic.Lem.Numeric.Matrix
