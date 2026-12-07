module

public import Silmaril.Cerberus.Bmc.CatSmt.Defs
public import Silmaril.Cerberus.Bmc.ConcreteRC11.Defs
public import Init.Data.Nat.ToString

/-! SMT search over RF selectors and coherence clocks on a supplied finite
carrier. No event or value-fact generation, Preexec transformation, or reports. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.WitnessSmt

open Cat Silmaril.Logic.Smt

/-- Reuse the concrete C metadata for kind, sets, initial tags and threads.
Only `po`, `asw`, `addr`, `data`, and `ctrl` are read from `structural`. -/
structure Fixed (n : Nat) where
  event : Fin n → ConcreteRC11.Event
  active : Fin n → Bool
  sameLoc : Matrix n
  value : BaseWitness.ValueFacts n
  structural : BaseRel → Matrix n

structure Choices (n : Nat) where
  rf : Fin n → Fin n
  clock : Fin n → Int

def Fixed.initial {n : Nat} (x : Fixed n) (i : Fin n) : Bool := (x.event i).thread == .initial
def Fixed.kind {n : Nat} (x : Fixed n) (i : Fin n) : BaseWitness.Kind := (x.event i).form.kind
def Fixed.internal {n : Nat} (x : Fixed n) (a b : Fin n) : Bool := (x.event a).thread == (x.event b).thread

def Fixed.witness {n : Nat} (x : Fixed n) (w : Choices n) : BaseWitness.Witness n :=
  ⟨x.kind, x.sameLoc, w.rf, w.clock, x.value⟩

/-- Raw primitive recipes for the pinned C program. `id` and `rfInv` are
computed by CAT; the unused `atomicloc`, `nonatomicloc`, `scClk`, `crit` are false. -/
def prim {n : Nat} {α : Type} (lit : Bool → α) (conj : α → α → α) (x : Fixed n)
    (rf co : Fin n → Fin n → α) (r : BaseRel) (a b : Fin n) : α :=
  match r with
  | .rf => rf a b
  | .co => co a b
  | .loc => lit (x.sameLoc a b)
  | .int => lit (x.internal a b)
  | .ext => lit (!(x.internal a b))
  | .rfi => conj (rf a b) (lit (x.internal a b))
  | .rfe => conj (rf a b) (lit (!(x.internal a b)))
  | .poLoc => lit (x.structural .po a b && x.sameLoc a b)
  | .po | .asw | .addr | .data | .ctrl => lit (x.structural r a b)
  | _ => lit false

def Fixed.env {n : Nat} (x : Fixed n) (w : Choices n) : Env n where
  active := x.active
  visible := fun _ => false
  set s i := (x.event i).inSet s
  rel := prim id Bool.and x (x.witness w).rf (x.witness w).co

/-- The first `n` indices are selectors, the next `n` clocks. No user names
enter this script. -/
def name (i : Nat) : String := String.ofList ('w' :: Nat.toDigits 10 i)
def nameIndex (s : String) : Nat := Nat.ofDigitChars 10 s.toList.tail 0

def declarations (n : Nat) : List (String × Ty) :=
  List.ofFn fun i : Fin (n+n) => (name i.val, .int)

def rfTerm {n : Nat} (i : Fin n) : Term := .var (name i.val)
def clockTerm {n : Nat} (i : Fin n) : Term := .var (name (n+i.val))

def encode {n : Nat} (w : Choices n) : Model := fun s =>
  let i := nameIndex s
  if h : i < n then .int (w.rf ⟨i, h⟩).val
  else if h' : i - n < n then .int (w.clock ⟨i - n, h'⟩)
  else .int 0

def WellTyped (n : Nat) (ρ : Model) : Prop :=
  ((declarations n).all fun d => (ρ d.1).hasSort d.2) = true

structure Represents {n : Nat} (ρ : Model) (w : Choices n) : Prop where
  rf : ∀ i, ρ (name i.val) = .int (w.rf i).val
  clock : ∀ i, ρ (name (n+i.val)) = .int (w.clock i)

def readInt (ρ : Model) (s : String) : Int := match ρ s with
  | .int i => i
  | _ => 0

def InRange {n : Nat} (ρ : Model) : Prop := ∀ i : Fin n,
  0 ≤ readInt ρ (name i.val) ∧ readInt ρ (name i.val) < (n : Int)

/-- Decode on the integer models satisfying all selector range assertions. -/
def decode {n : Nat} (ρ : Model) (h : @InRange n ρ) : Choices n where
  rf i := ⟨(readInt ρ (name i.val)).toNat, by have hi := h i; omega⟩
  clock i := readInt ρ (name (n+i.val))

def bin (o : Op) (a b : Term) : Term := .app o (.cons a (.cons b .nil))
def neq (a b : Term) : Term := CatSmt.neg (bin .eq a b)

open FiniteGuarded (and) in
def rangeTerm {n : Nat} (i : Fin n) : Term :=
  and (bin .le (.int 0) (rfTerm i)) (bin .lt (rfTerm i) (.int n))

open FiniteGuarded (and) in
/-- Test an active read against the selected source. Range assertions are
separate and apply even when no source validity check is required. -/
def readTerm {n : Nat} (x : Fixed n) (r : Fin n) : Term :=
  if (x.kind r).isRead && x.active r then
    CatSmt.anyTerms ((vertices n).map fun s =>
      and (bin .eq (rfTerm r) (.int s.val))
        (.bool ((x.kind s).isWrite && x.sameLoc r s && x.value.check r s && x.active s)))
  else .bool true

def pairTerm {n : Nat} (x : Fixed n) (a b : Fin n) : Term :=
  if (x.kind a).isWrite && (x.kind b).isWrite && x.active a && x.active b &&
      (a != b) && x.sameLoc a b then neq (clockTerm a) (clockTerm b) else .bool true

def clockCheckTerm {n : Nat} (x : Fixed n) (a : Fin n) : Term :=
  if x.initial a then bin .eq (clockTerm a) (.int 0) else bin .lt (.int 0) (clockTerm a)

def ranges (n : Nat) : List Term := (vertices n).map rangeTerm

def baseTerms {n : Nat} (x : Fixed n) : List Term :=
  (vertices n).map (readTerm x) ++
  (vertices n).flatMap (fun a => (vertices n).map (pairTerm x a)) ++
  (vertices n).map (clockCheckTerm x)

open FiniteGuarded (and) in
def rawRf {n : Nat} (x : Fixed n) (a b : Fin n) : Term :=
  and (.bool (x.kind b).isRead) (bin .eq (rfTerm b) (.int a.val))

open FiniteGuarded (and) in
def rawCo {n : Nat} (x : Fixed n) (a b : Fin n) : Term :=
  and (and (and (bin .lt (clockTerm a) (clockTerm b)) (.bool (x.kind a).isWrite))
    (.bool (x.kind b).isWrite)) (.bool (x.sameLoc a b))

def catInputs {n : Nat} (x : Fixed n) : CatSmt.Inputs n where
  active i := .bool (x.active i)
  set s i := .bool ((x.event i).inSet s)
  rel := prim Term.bool FiniteGuarded.and x (rawRf x) (rawCo x)

/-- The pin resolves successfully (`compiled` in the correctness proof).
Fail closed if a future change breaks its name resolution. -/
def catTerms {n : Nat} (x : Fixed n) : List Term :=
  (CatSmt.compileChecks RC11.program (catInputs x)).toOption.getD [.bool false]

/-- The per-input checks, apart from the common selector ranges. -/
def bodyTerms {n : Nat} (x : Fixed n) : List Term := baseTerms x ++ catTerms x

def assertions {n : Nat} (x : Fixed n) : List Term := ranges n ++ baseTerms x ++ catTerms x

def script {n : Nat} (x : Fixed n) : Script := CatSmt.script (declarations n) (assertions x)

def Passes {n : Nat} (x : Fixed n) (w : Choices n) : Prop :=
  (x.witness w).check x.active x.initial = true ∧
  ∃ bs, RC11.program.evalChecks (x.env w) = .ok bs ∧ bs.all id = true

end Silmaril.Cerberus.Bmc.WitnessSmt
