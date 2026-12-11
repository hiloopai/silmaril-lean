module

public import Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Thms
public import Silmaril.Logic.Lem.Library.Word.Representation
public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Thms

/-! # Concrete readings of the original word assertions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Observations
open Core CrossTarget Elaboration
open Numbers.Emitted (Closed)

variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)

abbrev P := Standard.wordProfile d.prepared.size
abbrev D := (P d).types d.prepared.types
theorem carriers : (world d).types = D d :=
  d.development.files.extension.types_eq.trans d.prepared.machine.eq_types.symm
abbrev M := (world d).runtimeAt (carriers d)
abbrev val (a : Ty 0) := @Val _ (D d) Fin.elim0 a
abbrev eval {a} (u : Closed (world d).frag a) := @Term.value _ (D d) _ _ (M d) u Fin.elim0
/-- A value at an exact symbol and type substitution, including phantom arguments. -/
abbrev Reading (u : Ref (world d).frag 0) :=
  {x : val d u.type // x = @Ref.eval _ (D d) _ (M d) Fin.elim0 u}

def recover {A B : Type} (x : B) {y : A} (h : HEq x y) : {a : A // a = y} :=
  ⟨cast (type_eq_of_heq h) x, eq_of_heq ((cast_heq _ _).trans h)⟩

/-- Quote evaluated references for the existing typed template operation.
These constants are private to evaluation. They are never installed in a link. -/
inductive Atom (D : TypeModel) : Scheme → Type where
  | val {a : Ty 0} (x : @Val 0 D Fin.elim0 a) : Atom D ⟨0,a⟩
abbrev readings (D : TypeModel) := Fragment.mk (Atom D)
def realize (D : TypeModel) : @Model D (readings D)
  | _, .val (a := a) x, δ => cast (congrArg (fun v => @Val _ D v a) (Subsingleton.elim Fin.elim0 δ)) x
def quote {a} (x : val d a) : Closed (readings (D d)) a :=
  (Ref.mk (F := readings (D d)) ⟨0,a⟩ (.val x) Ty.param).term a.subst_id

def width? (a : Ty 0) :
    Option {n : Nat // (P d).width (@Ty.denote _ (D d) Fin.elim0 a) = n} := do
  let .named c _ _ := a | none
  let n := widthCandidate c.name
  if h : (P d).lookup c.name = some n ∧ a = indexTy c.name then
    return ⟨n, by rw [h.2, (P d).index_denote _ h.1, (P d).index_width h.1]⟩
  else none

abbrev Reader := (r : Ref (world d).frag 0) → Reading d r
def templates (read : Reader d) : Directives.Inline.Templates (world d).frag (readings (D d)) 0 :=
  fun r => quote d (read r).val

structure Entry where
  ref : Ref (world d).frag 0
  value : Reading d ref

def get? (a : Entry d) (r : Ref (world d).frag 0) : Option (Reading d r) :=
  (Directives.Linker.sameRef (world d).symbolEq a.ref r).map (fun (h : PLift (a.ref = r)) => h.down ▸ a.value)

/-- Missing entries keep their original interpretation. The caller must
provide computational readings before forcing mathematical operators. -/
def get (as : List (Entry d)) : Reader d := fun r =>
  match as.findSome? (fun a => get? d a r) with
  | some u => u
  | none => ⟨_,rfl⟩

/-- Inline only through equations in the original interpretation. -/
def full {a} (u : Closed (world d).frag a) :=
  Standard.VerifiedTargets.unfoldTerm d.development.files.extension Standard.VerifiedTargets.primitivesOnly u

def selected {w : World} (q : Obligation w) : Bool :=
  (q.kind matches .assertion) && (q.key.head? == some "Word" || q.key.head? == some "Machine_word")

def Checked (q : Obligation (world d)) : Prop :=
  ∃ c, q.concrete? = some c ∧ c.run = true

def Verified : Prop := ∀ q ∈ d.development.obligations.filter selected, Checked d q

/-- Retain the exact operands of a closed field equality after beta
reduction. The reference type is the nominal release type. -/
abbrev fieldTy := mword (indexTy (n := 0) "ty16")

structure Field (c : Claim (world d)) (z : BitVec 16) where
  equality : Numbers.Emitted.Source.EqualAt d (Directives.Linker.beta c.term) fieldTy
  width : val d fieldTy = BitVec 16
  lhs : cast width (eval d equality.args.lhs) = z
  rhs : cast width (eval d equality.args.rhs) = z

/-- The three fields and both intermediate widths from the original assertion. -/
def reassemble (b : Backend) (x : BitVec 16) :=
  concat 16 (b.extract 5 11 15 x) (concat 11 (b.extract 7 4 10 x) (b.extract 4 0 3 x))
end Silmaril.Logic.Lem.Library.Word.Observations
