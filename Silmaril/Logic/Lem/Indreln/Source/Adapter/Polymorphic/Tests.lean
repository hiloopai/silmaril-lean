module

import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic.Thms

/-! # Polymorphic auxiliaries in checked Lem files -/

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic.Tests
open Core Shallow Elaboration
set_option maxRecDepth 16384
set_option Elab.async false

def copy := lem_files% ["probe.lem" =>
"indreln [Copy : forall 'a. 'a -> 'a -> bool; solve : input -> output -> list]
Step : forall x. true ==> Copy x x
val generic : forall 'a. 'a -> list 'a
let generic x = solve x
let a = generic true
let b = generic [false]"]

def check (t : Surface.Target) (ls : Layouts) (Q : Full ls.types) (fs : List Surface.File) :=
  linkFilesWith (policy t) ls.types (adapter t Q (realize ls)).hooks fs

def members : Surface.DeclNode → Option (List Surface.Relation × List Surface.Rule)
  | .relations _ ms rules => some (ms, rules)
  | _ => none

namespace Copy

open Generation
abbrev D := Layouts.types []
variable (t : Surface.Target)
abbrev w := World.start (policy t) D
def f := copy.val.head?.get (by lem_rfl)
def d := f.decls.head?.get (by lem_rfl)
def s := fileScope [] (w t) f "Probe"
def group := (members d.val).get (by lem_rfl)
@[irreducible] def b :=
  (linkGroup (environment (s t)) (w t) (s t) 256 d.span group.1 group.2).toOption.get (by lem_rfl)
def k : Slot (b t).block := ⟨0, of_decide_eq_true (by lem_rfl)⟩
def i := (clause (b t).block (k t)).head.rel
def j : Functions group.1 (i t) := ⟨0, of_decide_eq_true (by lem_rfl)⟩
theorem gen : generates group.1 = true := by lem_rfl
def p (Q : Full D) := (compile (b t) Q (realize []) d.span).toOption.get (by lem_rfl)

def src : Scheme := ⟨1, .arr (.param 0) (.list (.param 0))⟩
abbrev assignment (A : HOL.Pointed) : TyEnv (b t).ps.length := fun _ => A

def value (Q : Full D) (A : HOL.Pointed) : A.carrier → List A.carrier :=
  cast (by lem_rfl) ((p t Q).runtime _ (.extra gen (.fn (i t) (j t))) (assignment t A))

private def single {d : Nat} (A : HOL.Pointed) (ts : Ctx (b t).ps.length d)
    (h : d = 1) (eq : A.carrier = @Val _ D (assignment t A) (ts (Fin.cast h.symm 0)))
    (x : A.carrier) : @Env _ _ D (assignment t A) ts := by
  subst d; exact Fin.cases (cast eq x) (fun l => l.elim0)

noncomputable abbrev xs (A : HOL.Pointed) :=
  single t A (Positions.types ((b t).mode (i t) (j t)) true) (by lem_rfl) (by lem_rfl)
noncomputable abbrev locals (A : HOL.Pointed) :=
  single t A (clause (b t).block (k t)).locals.types (by lem_rfl) (by lem_rfl)

private theorem two {d : Nat} (h : d = 2) {P : Fin d → Prop}
    (a : P (Fin.cast h.symm 0)) (c : P (Fin.cast h.symm 1)) : ∀ j, P j := by
  subst d
  exact Fin.cases a (Fin.cases c (fun l => l.elim0))

theorem hit (A : HOL.Pointed) (x : A.carrier) :
    Applicable (w t).runtime (clause (b t).block (k t)) (((b t).mode (i t) (j t)).inputs
      (Positions.expand ((b t).mode (i t) (j t)) true (xs t A x))) (locals t A x) := by
  refine ⟨⟨by lem_rfl, ?_⟩, funext ?_⟩
  · lem_show (true = true); rfl
  · exact two (by lem_rfl) (by lem_rfl) (by lem_rfl)

theorem singleton (Q : Full D) (A : HOL.Pointed) (x : A.carrier) :
    value t Q A x = [x] := by
  have e := list_leaf (b t) ((p t Q).carriers gen) (w t).runtime (assignment t A) (k t) (j t)
    (by lem_rfl) (by lem_rfl) (by lem_rfl) (of_decide_eq_true (by lem_rfl)) ((p t Q).ready (i t) (j t)).1
    ((p t Q).generated_value gen (.fn (i t) (j t)) (assignment t A)) (xs t A x) (locals t A x) (hit t A x)
  exact Eq.mp (by lem_rfl) e

variable (sel : t = .hol ∨ t = .isabelle) (Q : Full D)

def result := Shallow.success (check t [] Q copy.val) (by rcases sel with rfl | rfl <;> lem_rfl)

def solve := (value? (result t sel Q).val ["Probe", "solve"] src).get
  (by rcases sel with rfl | rfl <;> lem_rfl)
def generic := (value? (result t sel Q).val ["Probe", "generic"] src).get
  (by rcases sel with rfl | rfl <;> lem_rfl)

/-- The source wrapper and the generated key agree at every carrier,
even when the equality used by the interpreter cannot be run. -/
theorem installed (A : HOL.Pointed) (x : A.carrier) :
    (solve t sel Q).apply (fun _ => A) x = [x] ∧
    (generic t sel Q).apply (fun _ => A) x = [x] := by
  have h := singleton t Q A x
  rcases sel with rfl | rfl <;> constructor <;> exact Eq.mp (by lem_rfl) h

end Copy

def empty := lem_files% ["probe.lem" =>
"indreln [Empty : forall 'a. list 'a -> bool witness type tree; check verify;]
Start : forall. true ==> Empty []"]

namespace Empty
def proposed (t : Surface.Target) (fs : List Surface.File) : Option Layouts := do
  let file ← fs.head?
  let decl ← file.decls.head?
  let start := World.start (policy t) .unit
  let scope := fileScope [] start file "Probe"
  let e ← (linkDecl (environment scope) start scope t decl).toOption
  layouts e.linked

-- Freeze the layout to avoid rechecking the preliminary link inside
-- each application of the designated type model.
def ls : Layouts := (register
  (⟨1, fun _ => ⟨0, ⟨0, Fin.elim0⟩, 0, Fin.elim0⟩⟩ : Generation.Shape 0 1)
  (fun _ => some (nullary ["Probe"] "tree"))).get (by lem_rfl)

def heads (xs : Layouts) := xs.map fun (h, r) => (h, r.layout)

theorem same (t : Surface.Target) (sel : t = .hol ∨ t = .isabelle) :
    (proposed t empty.val).map heads = some (heads ls) := by
  rcases sel with rfl | rfl <;> exact of_decide_eq_true (by lem_rfl)

variable (t : Surface.Target) (sel : t = .hol ∨ t = .isabelle) (Q : Full ls.types)

def result := Shallow.success (check t ls Q empty.val) (by rcases sel with rfl | rfl <;> lem_rfl)

def key : Scheme := ⟨1, named ["Probe"] "tree"⟩
def make := (value? (result t sel Q).val ["Probe", "Start_witness"] key).get
  (by rcases sel with rfl | rfl <;> lem_rfl)
def test := (value? (result t sel Q).val ["Probe", "verify"]
  ⟨1, .arr (named ["Probe"] "tree") (maybeTy (.list (.param 0)))⟩).get
  (by rcases sel with rfl | rfl <;> lem_rfl)

open Generation
abbrev D := ls.types
abbrev w := World.start (policy t) D
def f := empty.val.head?.get (by lem_rfl)
def d := f.decls.head?.get (by lem_rfl)
def s := fileScope [] (w t) f "Probe"
def group := (members d.val).get (by lem_rfl)
@[irreducible] def b :=
  (linkGroup (environment (s t)) (w t) (s t) 256 d.span group.1 group.2).toOption.get (by lem_rfl)
def k : Slot (b t).block := ⟨0, of_decide_eq_true (by lem_rfl)⟩
def i := (clause (b t).block (k t)).head.rel
theorem gen : generates group.1 = true := by lem_rfl
def p (Q : Full D) := (compile (b t) Q (realize ls) d.span).toOption.get (by lem_rfl)

theorem checks : (group.1.get (i t)).check.isSome := by lem_rfl
abbrev assignment (A : HOL.Pointed) : TyEnv (b t).ps.length := fun _ => A

private def zero {d : Nat} {α : Fin d → Type} (h : d = 0) : ∀ j, α j :=
  fun j => (j.cast h).elim0

noncomputable abbrev locals (A : HOL.Pointed) :
    @Env _ _ D (assignment t A) (clause (b t).block (k t)).locals.types :=
  zero (by lem_rfl)
noncomputable abbrev sub (A : HOL.Pointed) :
    ∀ z, Witness D (assignment t A) (b t).block (child (clause (b t).block (k t)) z).rel :=
  zero (by lem_rfl)
noncomputable abbrev out (A : HOL.Pointed) : @Val _ D (assignment t A) (bundleTy ((b t).sig (i t)).types) :=
  cast (by lem_rfl) ([] : List A.carrier)

/-- Use the backend constructor in the linked model. The separate
source test below checks that Lem clients cannot name this constructor. -/
theorem accepts (A : HOL.Pointed) :
    (test t sel Q).apply (fun _ => A) ((make t sel Q).apply (fun _ => A)) = some [] := by
  have e := checker_node (b t) ((p t Q).carriers gen) (w t).runtime (assignment t A) (k t) (checks t)
    ((p t Q).generated_value gen (.ctor (k t) ((b t).deps.1 (i t) (checks t))) (assignment t A))
    ((p t Q).generated_value gen (.checker (i t) (checks t)) (assignment t A))
    (locals t A) (sub t A) (out t A)
  have hn : (calls (clause (b t).block (k t)).premise).length = 0 := by lem_rfl
  have h := e.mpr ⟨by lem_rfl, fun j => (j.cast hn).elim0, by lem_rfl⟩
  rcases sel with rfl | rfl <;> exact Eq.mp (by lem_rfl) h

end Empty

namespace Fields

def input := lem_files% ["probe.lem" =>
"indreln [Empty : forall 'a. list 'a -> bool witness type tree; check verify;]
Start : forall (y : bool). y ==> Empty []
and Again : forall. Empty [] ==> Empty []"]

/-- A closed Boolean field and a recursive child in different constructors.
Even a carrier for the same head is rejected if either constructor differs. -/
def run (t : Surface.Target) (Q : Full Empty.ls.types) : Bool :=
  match Empty.proposed t input.val with
  | none => false
  | some ls =>
    (check t ls ⟨Q.specialize _, Q.specialize_eq _⟩ input.val).isOk &&
      !(check t Empty.ls Q input.val).isOk

theorem recursive (t : Surface.Target) (sel : t = .hol ∨ t = .isabelle) (Q : Full Empty.ls.types) :
    run t Q = true := by
  rcases sel with rfl | rfl <;> lem_rfl

end Fields

-- These tests all run with an abstract predicate supply. None can
-- discharge a static check by evaluating a quantified proposition.
namespace Rejections
variable (t : Surface.Target) (sel : t = .hol ∨ t = .isabelle) (Q : Full Empty.ls.types)

def direct := lem_files% ["probe.lem" =>
"indreln [Copy : forall 'a. 'a -> 'a -> bool; solve : input -> output -> list]
Step : forall x. true ==> Copy x x
let result = solve true"]

def renamed := lem_files% ["probe.lem" =>
"indreln [Copy : forall 'a. 'a -> 'a -> bool; solve : input -> output -> list]
Step : forall x. true ==> Copy x x
val generic : forall 'b. 'b -> list 'b
let generic x = solve x"]

def ctor := lem_files% ["probe.lem" =>
"indreln [Empty : forall 'a. list 'a -> bool witness type tree; check verify;]
Start : forall. true ==> Empty []
let internal = Start_witness"]

def payload := lem_files% ["probe.lem" =>
"indreln [Copy : forall 'a. 'a -> 'a -> bool witness type tree; check verify;]
Step : forall x. true ==> Copy x x"]

def every := lem_files% ["probe.lem" =>
"indreln [Reach : forall 'a. list 'a -> bool witness type tree; check verify;]
Step : forall. (forall v. Reach v) ==> Reach []"]

def cycle := lem_files% ["probe.lem" =>
"indreln [Copy : forall 'a. 'a -> 'a -> bool; solve : input -> output -> list]
Step : forall x. true ==> Copy x x
and Loop : forall x. Copy x x ==> Copy x x"]

def missing := lem_files% ["probe.lem" =>
"indreln [Any : forall 'a. 'a -> 'a -> bool; solve : input -> output -> list]
Step : forall x y. true ==> Any x y"]

def optional := lem_files% ["probe.lem" =>
"indreln [Copy : forall 'a. 'a -> 'a -> bool; solve : input -> output -> option]
Step : forall x. true ==> Copy x x"]

include sel in
theorem declined :
    [direct.val, renamed.val, ctor.val, payload.val, every.val, cycle.val, missing.val, optional.val].all
      (fun fs => !(check t Empty.ls Q fs).isOk) = true := by
  rcases sel with rfl | rfl <;> lem_rfl

include sel in
theorem missingCarrier (q : Full Copy.D) : (check t [] q empty.val).isOk = false := by
  rcases sel with rfl | rfl <;> lem_rfl

include sel in
theorem ordinary : (linkFilesWith (Adapter.policy t) Copy.D
    (Adapter.hooks t _ (realize [])) copy.val).isOk = false := by
  rcases sel with rfl | rfl <;> lem_rfl

end Rejections

namespace Grouping

def fields := lem_files% ["field.lem" =>
"indreln [P : forall 'a. 'a -> 'a -> 'a -> 'a -> bool; rows : input -> output -> output -> output -> list]
Step : forall x. true ==> P x x x x"]

def triple := lem_files% ["client.lem" => "import Field
val generic : forall 'a. 'a -> list ('a * 'a * 'a)
let generic x = Field.rows x"]

def nested := lem_files% ["client.lem" => "import Field
val generic : forall 'a. 'a -> list ('a * ('a * 'a))
let generic x = Field.rows x"]

def direct := lem_files% ["client.lem" => "import Field
let result = Field.rows true"]

def localName := lem_files% ["client.lem" => "open import Field
val shadow : bool -> bool
let shadow rows = rows"]

variable (t : Surface.Target) (sel : t = .hol ∨ t = .isabelle) (Q : Full Copy.D)

include sel in
theorem imports :
    [triple.val, nested.val, direct.val, localName.val].map
      (fun fs => (check t [] Q (fields.val ++ fs)).isOk) = [true, false, false, true] := by
  rcases sel with rfl | rfl <;> lem_rfl

end Grouping
end Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic.Tests
