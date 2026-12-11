module

public import Silmaril.Logic.Lem.Core.Families.Defs
public import Silmaril.Logic.Lem.Core.Arguments

/-!
# Linked, total Lem expressions

Names and overloads have already been resolved. Globals have explicit rank-one
instances. A local binder introduces a monotype. `Linked` retains scopes and
lambda domains, while `Term` also indexes every node by its result type.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Core

/-- Monotypes over a finite list of type parameters. -/
inductive Ty (n : Nat) where
  | param (i : Fin n)
  | bool
  | nat
  | list (a : Ty n)
  | prod (a b : Ty n)
  | arr (a b : Ty n)
  | named (c : TypeCtor) (sizes : Fin c.numArity → Nat) (args : Fin c.arity → Ty n)

variable {n m d : Nat}

/-- Compare finite argument vectors pointwise after comparing nominal heads. -/
def Ty.decEq (x y : Ty n) : Decidable (x = y) := by
  cases x <;> cases y
  case param.param i j => exact decidable_of_iff (i = j) (by simp)
  case bool.bool => exact isTrue rfl
  case nat.nat => exact isTrue rfl
  case list.list a b =>
    letI := a.decEq b
    exact decidable_of_iff (a = b) (by simp)
  case arr.arr a b c d | prod.prod a b c d =>
    letI := a.decEq c
    letI := b.decEq d
    exact decidable_of_iff (a = c ∧ b = d) (by simp)
  case named.named c sizes args c' sizes' args' =>
    exact if h : c = c' then by
      subst c'
      letI (i : Fin c.arity) : Decidable (args i = args' i) := (args i).decEq (args' i)
      exact decidable_of_iff ((∀ i, sizes i = sizes' i) ∧ ∀ i, args i = args' i)
        (by simp only [Ty.named.injEq, heq_eq_eq, true_and, funext_iff])
    else isFalse (fun e => h (Ty.named.inj e).1)
  all_goals exact isFalse (by intro h; cases h)
termination_by structural x

instance : DecidableEq (Ty n) := Ty.decEq

def Ty.format : Ty n → Std.Format
  | .param i => "param " ++ repr i
  | .bool => "bool"
  | .nat => "nat"
  | .list a => "list (" ++ a.format ++ ")"
  | .prod a b => "(" ++ a.format ++ " * " ++ b.format ++ ")"
  | .arr a b => "(" ++ a.format ++ " -> " ++ b.format ++ ")"
  | .named c sizes args => repr c ++ repr (List.ofFn sizes) ++
      Std.Format.bracket "[" (Std.Format.joinSep (List.ofFn fun i => (args i).format) ", ") "]"

instance : Repr (Ty n) := ⟨fun a _ => a.format⟩

/-- Saturate a family at a numeric assignment. Subsequent type checking
compares numeric values, without solving open arithmetic constraints. -/
def Ty.specialize {k : Nat} (c : TypeCtor) (sizes : Fin c.numArity → NumExpr k)
    (ν : Fin k → Nat) (args : Fin c.arity → Ty n) : Ty n :=
  .named c (fun i => (sizes i).eval ν) args

def Ty.subst (σ : Fin m → Ty n) : Ty m → Ty n
  | .named c sizes args => .named c sizes (mappedArgs fun i => (args i).subst σ)
  | .param i => σ i
  | .bool => .bool
  | .nat => .nat
  | .list a => .list (a.subst σ)
  | .prod a b => .prod (a.subst σ) (b.subst σ)
  | .arr a b => .arr (a.subst σ) (b.subst σ)

/-- Each parameter has a small carrier and a witness of nonemptiness. -/
abbrev TyEnv (n : Nat) := Fin n → HOL.Pointed

def listCarrier (a : HOL.Pointed) : HOL.Pointed := ⟨List a.carrier, []⟩

def prodCarrier (a b : HOL.Pointed) : HOL.Pointed :=
  ⟨a.carrier × b.carrier, (a.point, b.point)⟩

def arrCarrier (a b : HOL.Pointed) : HOL.Pointed :=
  ⟨a.carrier → b.carrier, fun _ => b.point⟩

variable [TypeModel]

def Ty.denote (δ : TyEnv n) : Ty n → HOL.Pointed
  | .named c sizes args => TypeModel.interpret c sizes (fun i => (args i).denote δ)
  | .param i => δ i
  | .bool => ⟨Bool, false⟩
  | .nat => ⟨Nat, 0⟩
  | .list a => listCarrier (a.denote δ)
  | .prod a b => prodCarrier (a.denote δ) (b.denote δ)
  | .arr a b => arrCarrier (a.denote δ) (b.denote δ)

abbrev Val (δ : TyEnv n) (a : Ty n) := (a.denote δ).carrier

theorem Ty.denote_subst (a : Ty m) (σ : Fin m → Ty n) (δ : TyEnv n) :
    (a.subst σ).denote δ = a.denote (fun i => (σ i).denote δ) := by
  induction a <;> simp only [subst, denote, mappedArgs_eq, *]

/-- Unconstrained prenex quantification. Arity zero is monomorphic. -/
structure Scheme where
  arity : Nat
  body : Ty arity
  deriving DecidableEq

/-- A fragment supplies resolved constant identities indexed by their declared schemes. -/
structure Fragment where
  Const : Scheme → Type

variable {F G H : Fragment}

/-- Maps preserve schemes. Injectivity is unnecessary for semantic preservation. -/
abbrev Hom (F G : Fragment) := ∀ s, F.Const s → G.Const s

def Hom.id (F : Fragment) : Hom F F := fun _ c => c

def Hom.comp (f : Hom F G) (g : Hom G H) : Hom F H := fun s c => g s (f s c)

def Fragment.sum (F G : Fragment) : Fragment := ⟨fun s => F.Const s ⊕ G.Const s⟩

def Hom.left : Hom F (F.sum G) := fun _ => Sum.inl

def Hom.right : Hom G (F.sum G) := fun _ => Sum.inr

/-- Explicit instantiation of one resolved declaration. -/
structure Ref (F : Fragment) (n : Nat) where
  scheme : Scheme
  sym : F.Const scheme
  args : Fin scheme.arity → Ty n

def Ref.type (r : Ref F n) : Ty n := r.scheme.body.subst r.args

def Ref.map (f : Hom F G) (r : Ref F n) : Ref G n := ⟨r.scheme, f _ r.sym, r.args⟩

/-- A single shallow definition per scheme, interpreted at every parameter assignment. -/
abbrev Model (F : Fragment) := ∀ s, F.Const s → (δ : TyEnv s.arity) → Val δ s.body

def Model.reduct (f : Hom F G) (M : Model G) : Model F := fun s c => M s (f s c)

def Model.sum (M : Model F) (N : Model G) : Model (F.sum G) :=
  fun s => Sum.elim (M s) (N s)

def Ref.eval (M : Model F) (δ : TyEnv n) (r : Ref F n) : Val δ r.type :=
  cast (congrArg HOL.Pointed.carrier (r.scheme.body.denote_subst r.args δ).symm)
    (M _ r.sym (fun i => (r.args i).denote δ))

abbrev Ctx (n d : Nat) := Fin d → Ty n

def Ctx.push (Γ : Ctx n d) (a : Ty n) : Ctx n (d + 1) := Fin.cases a Γ

/-- Scoped, linked syntax. Applications can still be ill typed. -/
inductive Linked (F : Fragment) (n : Nat) : Nat → Type where
  | var {d : Nat} (i : Fin d) : Linked F n d
  | global {d : Nat} (r : Ref F n) : Linked F n d
  | bool {d : Nat} (b : Bool) : Linked F n d
  | lam {d : Nat} (a : Ty n) (body : Linked F n (d + 1)) : Linked F n d
  | app {d : Nat} (fn arg : Linked F n d) : Linked F n d

/-- Declarative typing, independent of the checker and intrinsic representation. -/
inductive HasType (F : Fragment) {n : Nat} :
    {d : Nat} → Ctx n d → Linked F n d → Ty n → Prop where
  | var {d : Nat} {Γ : Ctx n d} (i) : HasType F Γ (.var i) (Γ i)
  | global {d : Nat} {Γ : Ctx n d} (r) : HasType F Γ (.global r) r.type
  | bool {d : Nat} {Γ : Ctx n d} (b) : HasType F Γ (.bool b) .bool
  | lam {d : Nat} {Γ : Ctx n d} {a b t} :
      HasType F (Γ.push a) t b → HasType F Γ (.lam a t) (.arr a b)
  | app {d : Nat} {Γ : Ctx n d} {a b t u} :
      HasType F Γ t (.arr a b) → HasType F Γ u a → HasType F Γ (.app t u) b

inductive Term (F : Fragment) {n : Nat} : {d : Nat} → Ctx n d → Ty n → Type where
  | var {d : Nat} {Γ : Ctx n d} (i) : Term F Γ (Γ i)
  | global {d : Nat} {Γ : Ctx n d} (r : Ref F n) : Term F Γ r.type
  | bool {d : Nat} {Γ : Ctx n d} (b : Bool) : Term F Γ .bool
  | lam {d : Nat} {Γ : Ctx n d} {a b} (body : Term F (Γ.push a) b) : Term F Γ (.arr a b)
  | app {d : Nat} {Γ : Ctx n d} {a b} (fn : Term F Γ (.arr a b)) (arg : Term F Γ a) :
      Term F Γ b

variable {Γ : Ctx n d} {a b : Ty n}

/-- Use a resolved instance at a separately computed expected type. -/
def Ref.term (r : Ref F n) (h : r.type = a) : Term F Γ a := h ▸ Term.global r

def Term.erase {d : Nat} {Γ : Ctx n d} {a : Ty n} : Term F Γ a → Linked F n d
  | .var i => .var i
  | .global r => .global r
  | .bool b => .bool b
  | .lam (a := dom) t => .lam dom t.erase
  | .app t u => .app t.erase u.erase

abbrev Inferred (F : Fragment) (Γ : Ctx n d) := Σ a, Term F Γ a

def Inferred.app? : Inferred F Γ → Inferred F Γ → Option (Inferred F Γ)
  | ⟨.arr a b, fn⟩, ⟨c, arg⟩ =>
      if h : c = a then some ⟨b, .app fn (h ▸ arg)⟩ else none
  | _, _ => none

/-- Recover the type and intrinsic term, rejecting non-functions and wrong domains. -/
def Linked.infer {d : Nat} (Γ : Ctx n d) : Linked F n d → Option (Inferred F Γ)
  | .var i => some ⟨_, .var i⟩
  | .global r => some ⟨_, .global r⟩
  | .bool b => some ⟨_, .bool b⟩
  | .lam a t => do
      let ⟨b, body⟩ ← t.infer (Γ.push a)
      return ⟨.arr a b, .lam body⟩
  | .app t u => do
      let fn ← t.infer Γ
      let arg ← u.infer Γ
      fn.app? arg

/-- Check a linked body against a declared monotype. -/
def Linked.check (Γ : Ctx n d) (l : Linked F n d) (a : Ty n) : Option (Term F Γ a) := do
  let ⟨b, t⟩ ← l.infer Γ
  if h : b = a then some (h ▸ t) else none

def Linked.map (f : Hom F G) {d : Nat} : Linked F n d → Linked G n d
  | .var i => .var i
  | .global r => .global (r.map f)
  | .bool b => .bool b
  | .lam a t => .lam a (t.map f)
  | .app t u => .app (t.map f) (u.map f)

def Term.map (f : Hom F G) {d : Nat} {Γ : Ctx n d} {a : Ty n} : Term F Γ a → Term G Γ a
  | .var i => .var i
  | .global r => .global (r.map f)
  | .bool b => .bool b
  | .lam t => .lam (t.map f)
  | .app t u => .app (t.map f) (u.map f)

abbrev Env (δ : TyEnv n) (Γ : Ctx n d) := ∀ i, Val δ (Γ i)

def Env.push {δ : TyEnv n} (ρ : Env δ Γ) (x : Val δ a) : Env δ (Γ.push a) :=
  Fin.cases x ρ

/-- Compositional total semantics. Lambda closes over the current environment. -/
def Term.eval (M : Model F) (δ : TyEnv n) {d : Nat} {Γ : Ctx n d} {a : Ty n} :
    Term F Γ a → Env δ Γ → Val δ a
  | .var i, ρ => ρ i
  | .global r, _ => r.eval M δ
  | .bool b, _ => b
  | .lam t, ρ => fun x => t.eval M δ (ρ.push x)
  | .app t u, ρ => t.eval M δ ρ (u.eval M δ ρ)

/-- A monomorphic local definition. The binder is in scope only in the body. -/
def Term.letIn (rhs : Term F Γ a) (body : Term F (Γ.push a) b) : Term F Γ b :=
  .app (.lam body) rhs

/-- Shallow Lean value of a declaration with no free term variables. -/
def Term.value (M : Model F) (t : Term F (Fin.elim0 : Ctx n 0) a)
    (δ : TyEnv n) : Val δ a :=
  t.eval M δ (fun i => i.elim0)

/-- A nonrecursive batch of declarations over the previously linked fragment. -/
abbrev Definitions (F G : Fragment) :=
  ∀ s, G.Const s → Term F (Fin.elim0 : Ctx s.arity 0) s.body

def Definitions.model (defs : Definitions F G) (M : Model F) : Model G :=
  fun s c => (defs s c).value M

def Definitions.extend (defs : Definitions F G) (M : Model F) : Model (F.sum G) :=
  M.sum (defs.model M)

end Silmaril.Logic.Lem.Core
