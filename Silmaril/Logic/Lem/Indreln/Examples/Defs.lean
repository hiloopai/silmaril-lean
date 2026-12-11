module

public import Silmaril.Logic.Lem.Indreln

/-! # Linked examples from Lem's backend tests

See tests/backends/indreln.lem, tests/backends/indreln2.lem and
tests/ident_backend/basic_defs.lem at the revision in the guide.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Examples

open Core

abbrev nats (d : Nat) : Telescope 0 := ⟨d, fun _ => .nat⟩
abbrev unary (m : Nat) : Signature 0 m := fun _ => nats 1
abbrev Expr (d : Nat) := Term Data.fragment (nats d).types .nat

variable {d m : Nat}

def atNat (i : Fin m) (t : Expr d) : Atom Data.fragment (unary m) (nats d).types :=
  ⟨i, fun _ => t⟩

def zeroRule (i : Fin m) : Rule Data.fragment (unary m) :=
  ⟨"even_zero", nats 0, .test (.bool true), atNat i (Data.numeral 0)⟩

def stepRule (name : String) (i j : Fin m) (next : Expr 1) : Rule Data.fragment (unary m) :=
  ⟨name, nats 1, .call (atNat i (.var 0)), atNat j next⟩

def plusOne : Expr 1 := .app Data.succ (.var 0)

def even : Block Data.fragment (unary 1) where
  names _ := "even"
  rules := [zeroRule 0, stepRule "even_plus" 0 0 (.app Data.succ plusOne)]
  wf := by decide

/-- The commented mutual example with explicit declarations and rule labels. -/
def parity : Block Data.fragment (unary 2) where
  names := Fin.cases "even2" (fun _ => "odd2")
  rules := [zeroRule 0, stepRule "to_odd" 0 1 plusOne, stepRule "to_even" 1 0 plusOne]
  wf := by decide

namespace Peano

/-- The declared type in indreln2.lem has its own identity. -/
abbrev ctor : TypeCtor := ⟨["Indreln2"], "nat", 0, 0⟩

/-- Match the allocated constructor and the parsed argument type during
kernel reduction. Both argument vectors have empty domain. -/
def declared : Ty 0 := .named ctor Fin.elim0 Ty.param
abbrev ty : Ty 0 := declared.subst (fun _ => .bool)

theorem declared_eq : declared = Ty.named ctor Fin.elim0 Fin.elim0 :=
  congrArg (Ty.named ctor Fin.elim0) (Subsingleton.elim _ _)

theorem ty_eq : ty = declared :=
  congrArg (Ty.named ctor Fin.elim0) (Subsingleton.elim _ _)

inductive Sym : Scheme → Type where
  | z : Sym ⟨0, declared⟩
  | s : Sym ⟨0, .arr declared declared⟩

def fragment : Fragment := ⟨Sym⟩

@[instance_reducible] def types : TypeModel :=
  TypeModel.unit.bind ctor (fun _ _ => ⟨Nat, 0⟩)

def model : @Model types fragment
  | _, .z, _ => (0 : Nat)
  | _, .s, _ => Nat.succ

def z {Γ : Ctx 0 d} : Term fragment Γ ty := .global ⟨_, Sym.z, fun _ => .bool⟩
def s {Γ : Ctx 0 d} : Term fragment Γ (.arr ty ty) := .global ⟨_, Sym.s, fun _ => .bool⟩

abbrev Carrier (T : TypeModel) := @Val 0 T Fin.elim0 ty

/-- Numerals in the orbit of the two installed constructor values. -/
def numeral {T : TypeModel} (M : @Model T fragment) : Nat → Carrier T
  | 0 => z.value M Fin.elim0
  | k+1 => s.value M Fin.elim0 (numeral M k)

end Peano

abbrev peanos (d : Nat) : Telescope 0 := ⟨d, fun _ => Peano.ty⟩
abbrev ternary : Signature 0 1 := fun _ => peanos 3

def triple {A : Type} (a b c : A) : Fin 3 → A :=
  Fin.cases a (Fin.cases b (fun _ => c))

def natTriple {F : Fragment} (a b c : Term F (peanos d).types Peano.ty) :
    Atom F ternary (peanos d).types :=
  ⟨0, triple a b c⟩

/-- The source declares Peano constructors Z and S. Interpret them by zero
and successor on Nat. -/
def add : Block Peano.fragment ternary where
  names _ := "add"
  rules := [
    ⟨"add0", peanos 1, .test (.bool true), natTriple (.var 0) Peano.z (.var 0)⟩,
    ⟨"addN", peanos 3, .call (natTriple (.var 0) (.var 1) (.var 2)),
      natTriple (.var 0) (.app Peano.s (.var 1)) (.app Peano.s (.var 2))⟩]
  wf := by decide

/-- The next block can call the new global in an ordinary Core term. -/
abbrev withAdd := Peano.fragment.sum (declarations ternary)

def addPremise : Atom Peano.fragment ternary (peanos 4).types :=
  natTriple (.var 2) (.var 0) (.var 3)

def mul : Block withAdd ternary where
  names _ := "mul"
  rules := [
    ⟨"mul0", peanos 1, .test (.bool true),
      natTriple (.var 0) (Peano.z.map Hom.left) (Peano.z.map Hom.left)⟩,
    ⟨"mulN", peanos 4, .both (.call (natTriple (.var 0) (.var 1) (.var 2)))
      (.test (Compile.invoke addPremise)),
      natTriple (.var 0) (.app (Peano.s.map Hom.left) (.var 1)) (.var 3)⟩]
  wf := by decide

def mulCall : Atom withAdd ternary (peanos 3).types :=
  natTriple (.var 0) (.var 1) (.var 2)

/-- A binary relation parameter followed by elements of its carrier. -/
abbrev tcVars (k : Nat) : Telescope 1 :=
  ⟨k + 1, Fin.cases (.arr (.param 0) (.arr (.param 0) .bool)) (fun _ => .param 0)⟩

abbrev tcSig : Signature 1 1 := fun _ => tcVars 2

def tcAtom {k : Nat} (x y : Fin k) : Atom Data.fragment tcSig (tcVars k).types :=
  ⟨0, Fin.cases (.var 0) (Fin.cases (.var x.succ) (fun _ => .var y.succ))⟩

/-- The base of tc in tests/ident_backend/basic_defs.lem tests r x x. -/
def tc : Block Data.fragment tcSig where
  names _ := "tc"
  rules := [
    ⟨"base", tcVars 1, .test (.app (.app (.var 0) (.var 1)) (.var 1)), tcAtom 0 0⟩,
    ⟨"trans", tcVars 3, .both (.call (tcAtom 0 1)) (.call (tcAtom 1 2)), tcAtom 0 2⟩]
  wf := by decide

variable {T : TypeModel}

def tcArgs {δ : TyEnv 1} (r : (δ 0).carrier → (δ 0).carrier → Bool) (x y : (δ 0).carrier) :
    Args T tcSig δ 0 :=
  Fin.cases r (Fin.cases x (fun _ => y))

end Silmaril.Logic.Lem.Indreln.Examples
