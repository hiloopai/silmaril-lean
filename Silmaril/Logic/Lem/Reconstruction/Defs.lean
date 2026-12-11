module

public import Silmaril.Logic.Lem.Elaboration.File.Defs

/-! # Extrinsic typing of scoped Lem files and linked developments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction
open Core Elaboration

/-- A linked Boolean candidate. A schema retains its actual binders and matrix. -/
inductive Matrix (F : Fragment) where
  | concrete (body : Linked F 0 0)
  | schema (ls : List String) (ds : Domains ls.length) (src : Surface.ExprNode)
      (body : Linked F ds.params.length ls.length)

/-- Lowering is a judgment on the source and the linked tree. In particular,
the body must have Boolean type in the original declaration's scope. -/
def Matrix.Typed (w : World) (ns : Namespace) (e : Surface.ExprNode) : Matrix w.frag → Prop
  | .concrete b => Lowers w ns [] [] Fin.elim0 e .bool b
  | .schema ls ds src b =>
    Closes w ns e ls ds src ∧ Lowers w ns ds.params ls ds.ctx src .bool b

def Matrix.Names (rs : NameRestriction.Table) (ns : Namespace) (e : Surface.ExprNode)
    {F : Fragment} : Matrix F → Prop
  | .concrete b => NameRestriction.Safe rs ns [] Fin.elim0 e b
  | .schema ls ds src b =>
    (∀ i, NameRestriction.Allowed rs (ds.ctx i) (ls.get i)) ∧ NameRestriction.Safe rs ns ls ds.ctx src b

/-- Uniqueness of the domain and instance annotations omitted by the implicit tree. -/
def UniqueInstance {F n d} (Γ : Ctx n d) (u : Inference.Expr F d) (a : Ty n) : Prop :=
  ∀ x y, HasType F Γ x a → HasType F Γ y a → Inference.forget x = u → Inference.forget y = u → x = y

/-- Principality stated over extrinsically typed instances of the implicit tree. -/
def PrincipalType (w : World) (ns : Namespace) (e : Surface.ExprNode)
    (s : Scheme) (b : Linked w.frag s.arity 0) : Prop :=
  let u := Inference.forget b
  Resolved w ns [] e u ∧ ∀ (m : Nat) (a : Ty m),
    ((∃ l, HasType w.frag Fin.elim0 l a ∧ Inference.forget l = u) ↔
      ∃ args, s.body.subst args = a) ∧ UniqueInstance Fin.elim0 u a

/-- A proposed scheme must also lower, as required by `Equation.lowers`. -/
def SignatureOK (w : World) (ns : Namespace) (e : Surface.ExprNode) (spec : Option Signature)
    (sig : Signature) (b : Linked w.frag sig.params.length 0) : Prop :=
  Agrees spec sig ∨ (spec = none ∧ (PrincipalType w ns e sig.scheme b ∨ (Annotated e sig ∨ InferredFormals w ns e sig) ∨
    (Annotation.Proposable ns e sig.scheme ∧ sig.UsesParams) ∨
    (QuantifiedProjection e sig ∧ QuantifiedProjection.binds b) ∨ SchemeAlias w ns e sig.scheme b ∨
    AppliedScheme w ns e sig b ∨ Phantom.Forwarded w ns e sig.params b))

/-- Any interpretation of this linked body as a Core term must give the
indicated world. `lowers` proves existence independently of this condition. -/
structure Equation (w u : World) (k : Key) (ns : Namespace) (spec : Option Signature)
    (e : Surface.Expr) (sig : Signature) (b : Linked w.frag sig.params.length 0) : Prop where
  lowers : Lowers w ns sig.params [] Fin.elim0 e.val sig.result b
  agrees : SignatureOK w ns e.val spec sig b
  fresh : w.lookup k = none ∧ w.familyAt k = none
  next : ∀ a : Body w.frag sig.scheme, a.erase = b → w.extend k sig.scheme a (Shape.exportKey w ns spec e sig) = u

/-- The exact declaration policy, including lowered premises if the rule
uses them. Its extension is data because it selects the map on symbols. -/
def Authorized (w u : World) (s : Scope) (d : Surface.Decl) (p : Publication) : Prop :=
  ∃ r, w.rules = some r ∧
    (r.declaration w.frame s d p u.frame ∨ ∃ cs,
      r.declarationStep w.frame s d p u.frame cs ∧ ∀ c ∈ cs, DeclPremise.Lowered (w := w) c)

/-- A candidate over the original jobs. It can contain ill-typed applications,
unjustified publications or the wrong successor world. -/
inductive Script : World → List Job → World → Type 1 where
  | done (w : World) : Script w [] w
  | install {w u v s d p jobs} (f : Extension w u) (rest : Script u jobs v) :
      Script w (.install s d p :: jobs) v
  | defn {w u v k ns spec e jobs} (sig : Signature) (body : Linked w.frag sig.params.length 0)
      (rest : Script u jobs v) : Script w (.definition k ns spec e :: jobs) v
  | claim {w v k ns kind e jobs} (body : Matrix w.frag) (rest : Script w jobs v) :
      Script w (.claim k ns kind e :: jobs) v

def Script.Typed {w jobs v} : Script w jobs v → Prop
  | .done _ => True
  | .install (u := u) (s := s) (d := d) (p := p) _ tail =>
    Authorized w u s d p ∧ p.provided s w u ∧ tail.Typed
  | .defn (u := u) (k := k) (ns := ns) (spec := spec) (e := e) sig b tail =>
    Equation w u k ns spec e sig b ∧ tail.Typed
  | .claim (ns := ns) (e := e) b tail => b.Typed w ns e.val ∧ tail.Typed

def Script.Names {w jobs v} (rs : NameRestriction.Table) : Script w jobs v → Prop
  | .done _ => True
  | .install (u := u) (s := s) (d := d) (p := p) _ tail =>
    NameRestriction.InstallOK rs s d.val p u ∧ tail.Names rs
  | .defn (ns := ns) (e := e) _ b tail => NameRestriction.Safe rs ns [] Fin.elim0 e.val b ∧ tail.Names rs
  | .claim (ns := ns) (e := e) b tail => b.Names rs ns e.val ∧ tail.Names rs

/-- Supply the original text and source tree separately to `File.Typed`. -/
structure File (w v : World) where
  name : String
  finalScope : Scope
  jobs : List Job
  script : Script w jobs v

def File.register {w v} (reg : Registry) (a : File w v) : Registry :=
  (a.name, ⟨a.finalScope.exports, accessible reg a.finalScope.requests,
    a.jobs.flatMap NameRestriction.introduced⟩) :: reg

structure File.Typed {w v} (t : Surface.Target) (reg : Registry) (f : Surface.File) (a : File w v) : Prop where
  named : moduleName f = some a.name
  fresh : reg.lookup a.name = none
  ready : Ready reg f
  layout : Layout t (fileScope reg w f a.name) f.decls a.finalScope a.jobs
  typed : a.script.Typed
  names : nameRules reg f a.jobs ≠ [] → a.script.Names (nameRules reg f a.jobs) ∧
    NameRestriction.Inspected t (nameRules reg f a.jobs) a.jobs v (fileScope reg w f a.name) f.decls a.finalScope

/-- Each edge uses exactly the interface and world exported by the preceding file. -/
inductive Chain : Registry → World → List Surface.File → Registry → World → Type 1 where
  | nil (reg : Registry) (w : World) : Chain reg w [] reg w
  | cons {reg w f u fs out v} (a : File w u) (tail : Chain (a.register reg) u fs out v) :
      Chain reg w (f :: fs) out v

def Chain.Typed {reg w fs out v} (t : Surface.Target) : Chain reg w fs out v → Prop
  | .nil .. => True
  | .cons (f := f) a tail => a.Typed t reg f ∧ tail.Typed t

end Silmaril.Logic.Lem.Reconstruction
