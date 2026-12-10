module

public import Silmaril.Logic.Lem.Core.Defs
public import Silmaril.Logic.Lem.Core.Arguments
public import Silmaril.Logic.Lem.Inference.Unify.Defs

/-! # Rank-one Lem inference after resolution and before Core type recovery -/

@[expose] public section

namespace Silmaril.Logic.Lem.Inference

/-- Type parameters in an enclosing signature are rigid, even at an application. -/
inductive Head (n : Nat) where
  | param (i : Fin n)
  | bool | nat | list | prod | arr
  | named (c : Core.TypeCtor) (sizes : Fin c.numArity → Nat)

variable {n m d : Nat} {F : Core.Fragment}

/-- Compare sizes pointwise without transporting the decision along function
extensionality. Equal sizes can have different representations in the kernel. -/
instance : DecidableEq (Head n) := fun x y => by
  cases x <;> cases y
  case param.param i j => exact decidable_of_iff (i = j) (by simp)
  case bool.bool | nat.nat | list.list | prod.prod | arr.arr => exact isTrue rfl
  case named.named c sizes c' sizes' =>
    exact if h : c = c' then by
      subst c'
      exact decidable_of_iff (∀ i, sizes i = sizes' i)
        (by simp only [Head.named.injEq, heq_eq_eq, true_and, funext_iff])
    else isFalse (fun e => h (Head.named.inj e).1)
  all_goals exact isFalse (by intro h; cases h)

abbrev Head.arity : Head n → Nat
  | .param _ | .bool | .nat => 0
  | .list => 1
  | .prod | .arr => 2
  | .named c _ => c.arity

abbrev Pattern (n : Nat) := Mono (@Head.arity n)

/-- Closed nominal applications must compute beneath the parameter
binder. Keep the original open substitutions used by generalization. -/
def groundArgs {k : Nat} (args : Fin k → Core.Ty m) : Fin k → Core.Ty m :=
  if m = 0 then Core.unaryArgs args else args

@[simp] theorem groundArgs_eq {k : Nat} (args : Fin k → Core.Ty m) :
    groundArgs args = args := by simp [groundArgs]

namespace Pattern

def rigid (i : Fin n) : Pattern n := .con (.param i) Fin.elim0

def arrow (a b : Pattern n) : Pattern n := .con .arr (Fin.cases a fun _ => b)

/-- Use rigid parameters in a signature and fresh metavariables at a global use. -/
def encode (params : Fin m → Pattern n) : Core.Ty m → Pattern n
  | .param i => params i
  | .bool => .con .bool Fin.elim0
  | .nat => .con .nat Fin.elim0
  | .list a => .con .list fun _ => encode params a
  | .prod a b => .con .prod (Fin.cases (encode params a) fun _ => encode params b)
  | .arr a b => arrow (encode params a) (encode params b)
  | .named c sizes ts => .con (.named c sizes) fun i => encode params (ts i)

def applyHead (δ : Fin n → Core.Ty m) : (h : Head n) → (Fin h.arity → Core.Ty m) → Core.Ty m
  | .param i, _ => δ i
  | .bool, _ => .bool
  | .nat, _ => .nat
  | .list, ts => .list (ts 0)
  | .prod, ts => .prod (ts 0) (ts 1)
  | .arr, ts => .arr (ts 0) (ts 1)
  | .named c sizes, ts => .named c sizes (groundArgs ts)

/-- Interpret residual metavariables and optionally specialize the enclosing signature. -/
def decode (δ : Fin n → Core.Ty m) (ρ : Nat → Core.Ty m) : Pattern n → Core.Ty m
  | .var x => ρ x
  | .con h ts => applyHead δ h fun i => decode δ ρ (ts i)

end Pattern

/-- Resolved, scoped input. Lambda domains and global type arguments are implicit. -/
inductive Expr (F : Core.Fragment) : Nat → Type where
  | var {d : Nat} (i : Fin d) : Expr F d
  | global {d : Nat} {s : Core.Scheme} (sym : F.Const s) : Expr F d
  | bool {d : Nat} (b : Bool) : Expr F d
  | lam {d : Nat} (body : Expr F (d + 1)) : Expr F d
  | app {d : Nat} (fn arg : Expr F d) : Expr F d

/-- All occurrences of the local share one type. -/
def Expr.letIn (rhs : Expr F d) (body : Expr F (d + 1)) : Expr F d := .app (.lam body) rhs

/-- Forget only type arguments and lambda domains. In particular symbol identities survive. -/
def forget {d : Nat} : Core.Linked F n d → Expr F d
  | .var i => .var i
  | .global r => .global r.sym
  | .bool b => .bool b
  | .lam _ t => .lam (forget t)
  | .app t u => .app (forget t) (forget u)

/-- Use one consecutive block in declaration order, including unused parameters. -/
def instantiate (s : Core.Scheme) (start : Nat) : Pattern n :=
  Pattern.encode (fun i => .var (start + i.val)) s.body

structure Generated (F : Core.Fragment) (n d : Nat) where
  next : Nat
  type : Pattern n
  constraints : Equations (@Head.arity n)
  link : {m : Nat} → (Nat → Core.Ty m) → Core.Linked F m d

/-- For composition with external constraints, reserve all indices below `start`. -/
def generate {d : Nat} (Γ : Fin d → Pattern n) (start : Nat) : Expr F d → Generated F n d
  | .var i => ⟨start, Γ i, [], fun _ => .var i⟩
  | .bool b => ⟨start, .con .bool Fin.elim0, [], fun _ => .bool b⟩
  | .global (s := s) sym =>
      ⟨start + s.arity, instantiate s start, [],
        fun ρ => .global ⟨s, sym, groundArgs fun i => ρ (start + i.val)⟩⟩
  | .lam body =>
      let t := generate (Fin.cases (.var start) Γ) (start + 1) body
      ⟨t.next, Pattern.arrow (.var start) t.type, t.constraints,
        fun ρ => .lam (ρ start) (t.link ρ)⟩
  | .app fn arg =>
      let t := generate Γ (start + 1) fn
      let u := generate Γ t.next arg
      ⟨u.next, .var start,
        (t.type, Pattern.arrow u.type (.var start)) :: (t.constraints ++ u.constraints),
        fun ρ => .app (t.link ρ) (u.link ρ)⟩

def Generated.problem (g : Generated F n d) : Option (Core.Ty n) → Equations (@Head.arity n)
  | none => g.constraints
  | some a => (g.type, Pattern.encode Pattern.rigid a) :: g.constraints

structure Result (F : Core.Fragment) (n d : Nat) where
  generated : Generated F n d
  solution : Subst (@Head.arity n)

def Result.type (r : Result F n d) : Pattern n := r.generated.type.subst r.solution

def Result.link (r : Result F n d) (δ : Fin n → Core.Ty m) (ρ : Nat → Core.Ty m) :
    Core.Linked F m d :=
  r.generated.link fun x => Pattern.decode δ ρ (r.solution x)

/-- Generate and solve in one scope, optionally constraining the result to a rigid type. -/
def infer (Γ : Core.Ctx n d) (e : Expr F d) (expected : Option (Core.Ty n) := none) :
    Option (Result F n d) :=
  let g := generate (fun i => Pattern.encode Pattern.rigid (Γ i)) 0 e
  (solve (g.problem expected)).map fun μ => ⟨g, μ⟩

/-- Free variables remaining anywhere in the elaboration, including hidden global arguments. -/
def Result.residuals (p : Result F n d) : List Nat :=
  ((List.range p.generated.next).flatMap fun x => (p.solution x).vars).eraseDups

/-- At most one way to restore the missing lambda domains and global arguments at this type. -/
def Unambiguous (Γ : Core.Ctx n d) (e : Expr F d) (a : Core.Ty n) : Prop :=
  ∀ t u : Core.Term F Γ a, forget t.erase = e → forget u.erase = e → t = u

/-- Check an explicit signature. Reject underdetermined elaborations before Core recovery. -/
def check (Γ : Core.Ctx n d) (e : Expr F d) (a : Core.Ty n) : Option (Core.Term F Γ a) := do
  let p ← infer Γ e (some a)
  if p.residuals.isEmpty then
    (p.link Core.Ty.param fun _ => .bool).check Γ a
  else none

/-- Number quantified variables in order of first occurrence in the result type. -/
def Pattern.parameters (a : Pattern 0) : List Nat := a.vars.eraseDups

/-- The fallback outside the parameter list is immaterial after the ambiguity check. -/
def Pattern.quantify (xs : List Nat) (x : Nat) : Core.Ty xs.length :=
  if h : xs.idxOf x < xs.length then .param ⟨xs.idxOf x, h⟩ else .bool

def Pattern.scheme (a : Pattern 0) : Core.Scheme :=
  let xs := a.parameters
  ⟨xs.length, Pattern.decode Fin.elim0 (Pattern.quantify xs) a⟩

/-- A closed, nonrecursive declaration over the previously resolved globals. -/
abbrev Declaration (F : Core.Fragment) :=
  (s : Core.Scheme) × Core.Term F (Fin.elim0 : Core.Ctx s.arity 0) s.body

/-- Generalize only at a closed declaration boundary. All residual variables
must occur in the result type. -/
def generalize (e : Expr F 0) : Option (Declaration F) := do
  let p ← infer (n := 0) Fin.elim0 e
  let xs := p.type.parameters
  if p.residuals.all (xs.contains ·) then
    let l := p.link Fin.elim0 (Pattern.quantify xs)
    let t ← l.check Fin.elim0 p.type.scheme.body
    return ⟨p.type.scheme, t⟩
  else none

end Silmaril.Logic.Lem.Inference
