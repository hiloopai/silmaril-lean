module

public import Silmaril.Logic.Lem.Indreln.Binders.Thms

/-! # Capture-avoiding substitution and one-pass expansion of linked Lem templates -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Inline

open Core Indreln.Binders

variable {F G : Fragment} {n m d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k} {a b : Ty n}

abbrev Sub (F : Fragment) (Γ : Ctx n d) (Δ : Ctx n k) := ∀ i, Term F Δ (Γ i)

/-- Skip the freshly bound variable in every argument. -/
def shift (Γ : Ctx n d) (a : Ty n) : Ren Γ (Γ.push a) := fun i => ⟨i.succ, rfl⟩

def Sub.push (s : Sub F Γ Δ) (a : Ty n) : Sub F (Γ.push a) (Δ.push a) :=
  Fin.cases (.var 0) fun i => rename (shift Δ a) (s i)

def subst {d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k} {a : Ty n}
    (s : Sub F Γ Δ) : Term F Γ a → Term F Δ a
  | .var i => s i
  | .global r => .global r
  | .bool x => .bool x
  | .lam t => .lam (subst (s.push _) t)
  | .app t u => .app (subst s t) (subst s u)

/-- Contract one head redex. A partially applied template retains its remaining binders. -/
def apply (f : Term F Γ (.arr a b)) (x : Term F Γ a) : Term F Γ b :=
  match f with
  | .lam t => subst (Fin.cases x Term.var) t
  | _ => .app f x

/-- Expose a lambda body. Weaken any other term before applying it
to index zero so its free variables keep their original binders. -/
def etaBody (f : Term F Γ (.arr a b)) : Term F (Γ.push a) b :=
  match f with
  | .lam u => u
  | _ => .app (rename (shift Γ a) f) (.var 0)

/-- Introduce all missing trailing formals, stopping at the first
non-arrow result. Higher-order arguments themselves are unchanged. -/
def eta {d : Nat} {Γ : Ctx n d} : {a : Ty n} → Term F Γ a → Term F Γ a
  | .arr _ _, t => .lam (eta (etaBody t))
  | _, t => t

/-- A replacement at each resolved instance. Identity entries can use a global directly. -/
abbrev Templates (F G : Fragment) (n : Nat) :=
  (r : Ref F n) → Term G (Fin.elim0 : Ctx n 0) r.type

/-- Visit the original syntax once. A template is closed over local variables and is
never revisited, including when its globals mention the same source symbol. -/
def expand (rep : Templates F G n) {d : Nat} {Γ : Ctx n d} {a : Ty n} :
    Term F Γ a → Term G Γ a
  | .var i => .var i
  | .global r => rename (fun i => i.elim0) (rep r)
  | .bool x => .bool x
  | .lam t => .lam (expand rep t)
  | .app t u => apply (expand rep t) (expand rep u)

/-- The only obligation for externally supplied term representations on common
carriers. Each *primitive instance*, including phantom arguments, must agree. -/
def Represents {T : TypeModel} (rep : Templates F G n) (M : Model F) (N : Model G) : Prop :=
  ∀ (δ : TyEnv n) r, (rep r).value N δ = r.eval M δ

/-- Keep the order of term binders when specializing type parameters. -/
abbrev InstCtx (σ : Fin n → Ty m) (Γ : Ctx n d) (Δ : Ctx m d) :=
  ∀ i, Δ i = (Γ i).subst σ

theorem InstCtx.push {σ : Fin n → Ty m} {Δ : Ctx m d}
    (h : InstCtx σ Γ Δ) (a : Ty n) : InstCtx σ (Γ.push a) (Δ.push (a.subst σ)) :=
  Fin.cases rfl h

def instRef (σ : Fin n → Ty m) (r : Ref F n) : Ref F m :=
  ⟨r.scheme, r.sym, fun i => (r.args i).subst σ⟩

/-- Instantiate a rank-one body, composing substitutions at all global occurrences. -/
def instantiate (σ : Fin n → Ty m) {d : Nat} {Γ : Ctx n d} {Δ : Ctx m d}
    (h : InstCtx σ Γ Δ) {a : Ty n} : Term F Γ a → Term F Δ (a.subst σ)
  | .var i => h i ▸ Term.var i
  | .global r => (instRef σ r).term (r.scheme.body.subst_comp r.args σ).symm
  | .bool x => .bool x
  | .lam t => .lam (instantiate σ (h.push _) t)
  | .app t u => .app (instantiate σ h t) (instantiate σ h u)

/-- Turn the newest batch of nonrecursive definitions into templates. All older
symbols retain their identity. This eliminates the extension from the signature. -/
def definitions (defs : Definitions F G) : Templates (F.sum G) F n
  | ⟨s, .inl c, σ⟩ => .global ⟨s, c, σ⟩
  | ⟨s, .inr c, σ⟩ => instantiate σ (fun i => i.elim0) (defs s c)

/-- A partial table of typed templates for *existing* canonical symbols. -/
abbrev Rules (F : Fragment) :=
  ∀ s, F.Const s → Option (Term F (Fin.elim0 : Ctx s.arity 0) s.body)

def Rules.templates (rules : Rules F) : Templates F F n := fun r =>
  match rules r.scheme r.sym with
  | none => .global r
  | some body => instantiate r.args (fun i => i.elim0) body

/-- Only replaced declarations need an equation at the polymorphic scheme. -/
def Rules.Agrees {T : TypeModel} (rules : Rules F) (M : Model F) : Prop :=
  ∀ s c body, rules s c = some body → body.value M = M s c

end Silmaril.Logic.Lem.Directives.Inline
