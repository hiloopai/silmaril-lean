module

public import Silmaril.Logic.HOL4.Definition.Thms
public import Silmaril.Logic.Lem.Core.ToHOL.Thms

@[expose] public section

/-! # Translating linked Lem expressions to resolved HOL4 terms -/

namespace Silmaril.Logic.HOL4.FromLem

open Lem

variable {O : TypeOps} {S : Signature O} {F : Core.Fragment} {n m d : Nat}

/-- A resolved type operator and its already specialized numeric arguments. -/
abbrev Nominal := Σ c : Core.TypeCtor, Fin c.numArity → Nat

/-- The operator declarations needed for the types of the total Lem core.
In particular, natural numbers are `num$num`, distinct from `min$ind`. -/
structure Library (O : TypeOps) where
  num : O ⟨"num", "num"⟩ = some 0
  list : O ⟨"list", "list"⟩ = some 1
  prod : O ⟨"pair", "prod"⟩ = some 2
  name : Nominal → QName
  arity : ∀ x, O (name x) = some x.1.arity
  external : ∀ x, (name x).thy ≠ "min"

/-- Sufficient separation for interpreting every source type model. -/
structure Library.Separated (B : Library O) : Prop where
  inj : Function.Injective B.name
  num : ∀ x, B.name x ≠ ⟨"num", "num"⟩
  list : ∀ x, B.name x ≠ ⟨"list", "list"⟩
  prod : ∀ x, B.name x ≠ ⟨"pair", "prod"⟩

def saturate : (k : Nat) → Fam O n k → (Fin k → Ty O n) → Ty O n
  | 0, f, _ => f
  | k + 1, f, xs => saturate k (.arg f (xs 0)) (fun i => xs i.succ)

theorem subst_saturate {k : Nat} (f : Fam O n k) (xs : Fin k → Ty O n) (σ : Fin n → Ty O m) :
    (saturate k f xs).subst σ = saturate k (f.subst σ) (fun i => (xs i).subst σ) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih (.arg f (xs 0)) (fun i => xs i.succ)

variable (B : Library O)

def ty : Core.Ty n → Ty O n
  | .param i => .var i
  | .bool => .bool
  | .nat => .op _ 0 B.num (by decide)
  | .list a => .arg (.op _ 1 B.list (by decide)) (ty a)
  | .prod a b => .arg (.arg (.op _ 2 B.prod (by decide)) (ty a)) (ty b)
  | .arr a b => .arr (ty a) (ty b)
  | .named c sizes args =>
      let x : Nominal := ⟨c, sizes⟩
      saturate c.arity (.op (B.name x) _ (B.arity x) (B.external x)) (fun i => ty (args i))

theorem ty_subst (a : Core.Ty n) (σ : Fin n → Core.Ty m) :
    ty B (a.subst σ) = (ty B a).subst (fun i => ty B (σ i)) := by
  induction a <;> simp [ty, Core.Ty.subst, Core.mappedArgs_eq, subst_saturate, Fam.subst, *]

def scheme (s : Core.Scheme) (h : ∀ i, i ∈ (ty B s.body).vars) : Scheme O :=
  ⟨s.arity, ty B s.body, h⟩

/-- A linker must discharge scheme coverage and qualified lookup.
Parameter order is shared by the source declaration and target scheme. -/
structure Link (F : Core.Fragment) (S : Signature O) where
  key : ∀ s, F.Const s → QName
  covers : ∀ s, F.Const s → ∀ i, i ∈ (ty B s.body).vars
  declared : ∀ s c, S.lookup (key s c) = some (scheme B s (covers s c))

variable {B} (L : Link B F S)

def reference (r : Core.Ref F n) : Instance O n :=
  ⟨L.key _ r.sym, scheme B _ (L.covers _ r.sym), fun i => ty B (r.args i)⟩

theorem reference_type (r : Core.Ref F n) : (reference L r).type = ty B r.type :=
  (ty_subst B r.scheme.body r.args).symm

/-- Resolved slots for the free variables of an open source expression. -/
abbrev Slots (B : Library O) (Γ : Core.Ctx n d) (Δ : List (Ty O n)) :=
  ∀ i, Var Δ (ty B (Γ i))

def Slots.push {Γ : Core.Ctx n d} {Δ : List (Ty O n)} (v : Slots B Γ Δ) (a : Core.Ty n) :
    Slots B (Γ.push a) (ty B a :: Δ) :=
  Fin.cases .here fun i => .there (v i)

/-- The target term implementing a resolved global at its actual arguments.
The context is arbitrary so the translation also works beneath binders. -/
abbrev Globals (B : Library O) (F : Core.Fragment) (S : Signature O) (n : Nat) :=
  ∀ (Δ : List (Ty O n)) (r : Core.Ref F n), Term S Δ (ty B r.type)

def Link.globals : Globals B F S n :=
  fun _ r => reference_type L r ▸ .const (reference L r) (L.declared _ r.sym)

def translateWith (g : Globals B F S n) {d : Nat} {Γ : Core.Ctx n d} {Δ : List (Ty O n)} {a : Core.Ty n} :
    Core.Term F Γ a → Slots B Γ Δ → Term S Δ (ty B a)
  | .var i, v => .var (v i)
  | .global r, _ => g Δ r
  | .bool b, _ => .bool b
  | .app f x, v => .app (translateWith g f v) (translateWith g x v)
  | .lam (a := dom) body, v => .lam (ty B dom) (translateWith g body (v.push dom))

def translate {d : Nat} {Γ : Core.Ctx n d} {Δ : List (Ty O n)} {a : Core.Ty n} :
    Core.Term F Γ a → Slots B Γ Δ → Term S Δ (ty B a) :=
  translateWith L.globals

def closed {a : Core.Ty n} (t : Core.Term F Fin.elim0 a) : Term S [] (ty B a) :=
  translate L t fun i => i.elim0

/-- A checked Lem body introduces a fresh nonrecursive HOL4 definition. -/
def definition (q : QName) (ext : q.external) (fresh : S.lookup q = none)
    (s : Core.Scheme) (covers : ∀ i, i ∈ (ty B s.body).vars)
    (body : Core.Term F Fin.elim0 s.body) : Definition S :=
  ⟨q, ext, fresh, scheme B s covers, closed L body⟩

/-- Check a resolved but extrinsically typed body using the Lem checker.
Linking, declaration freshness and parameter coverage remain explicit. -/
def definition? (q : QName) (ext : q.external) (fresh : S.lookup q = none)
    (s : Core.Scheme) (covers : ∀ i, i ∈ (ty B s.body).vars)
    (body : Core.Linked F s.arity 0) : Option (Definition S) :=
  (body.check Fin.elim0 s.body).map (definition L q ext fresh s covers)

/-- Pointed interpretation of an open type template. Actual type arguments
will replace the slots before the term reaches sorted HOL. -/
def interpret (H : Families O) (δ : Core.TyEnv n) {k : Nat} :
    Fam O n k → HOL.DenoteKind (kind k)
  | .var i => δ i
  | .bool => ⟨Bool, false⟩
  | .ind => ⟨Nat, 0⟩
  | .arr a b => Core.arrCarrier (interpret H δ a) (interpret H δ b)
  | .op q k h e => H.op q k h e
  | .arg f a => interpret H δ f (interpret H δ a)

/-- Each qualified operator has its source interpretation on pointed arguments. -/
structure Standard [Core.TypeModel] (B : Library O) (H : Families O) : Prop where
  num : H.op _ _ B.num (by decide) = ⟨Nat, 0⟩
  list : H.op _ _ B.list (by decide) = Core.listCarrier
  prod : H.op _ _ B.prod (by decide) = Core.prodCarrier
  named : ∀ x, H.op (B.name x) _ (B.arity x) (B.external x) =
    Core.ToHOL.curry x.1.arity (Core.TypeModel.interpret x.1 x.2)

def pointed (H : Families O) (A : Ty O 0) : HOL.Pointed :=
  @HOL.DenoteFam _ H.toHOL _ A.lower

def params (H : Families O) (σ : Fin n → Ty O 0) : Core.TyEnv n :=
  fun i => pointed H (σ i)

/-- Agreement is required only on linked declarations. Heterogeneous equality
accounts for the type translation, including at functional types. -/
def Agrees {types : Core.TypeModel} (M : @Core.Model types F) (N : Model S) : Prop :=
  ∀ s c (σ : Fin s.arity → Ty O 0),
    HEq (N.value (L.key s c) _ (L.declared s c) σ) (M s c (params N.families σ))

/-- Compare one primitive instance at the actual composed substitution. -/
def AgreesAt {types : Core.TypeModel} (M : @Core.Model types F) (N : Model S)
    (σ : Fin n → Ty O 0) (r : Core.Ref F n) : Prop :=
  let τ := fun i => (ty B (r.args i)).subst σ
  HEq (N.value (L.key _ r.sym) _ (L.declared _ r.sym) τ) (M _ r.sym (params N.families τ))

/-- A replacement must agree independently of the surrounding term binders. -/
def Globals.AgreesAt (g : Globals B F S n) {types : Core.TypeModel} (M : @Core.Model types F)
    (N : Model S) (σ : Fin n → Ty O 0) (r : Core.Ref F n) : Prop :=
  ∀ Δ (η : Env N.families (Δ.map (Fam.subst σ))),
    HEq (((g Δ r).subst σ).denote N η) (r.eval M (params N.families σ))

/-- Obligations at the leaves of the typed term. -/
def OnUses (P : Core.Ref F n → Prop) {d : Nat} {Γ : Core.Ctx n d} {a : Core.Ty n} :
    Core.Term F Γ a → Prop
  | .global r => P r
  | .bool _ | .var _ => True
  | .lam t => OnUses P t
  | .app t u => OnUses P t ∧ OnUses P u

/-- Injectivity is sufficient for realizing *arbitrary* source interpretations.
Translation itself allows aliases if the imported values agree. -/
def Link.name (x : Σ s, F.Const s) : QName := L.key x.1 x.2

end Silmaril.Logic.HOL4.FromLem
