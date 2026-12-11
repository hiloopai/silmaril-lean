module

public import Silmaril.Logic.Lem.Elaboration.Code.Application
public import Silmaril.Logic.Lem.Elaboration.Code.Formals
public import Silmaril.Logic.Lem.Elaboration.Layout.Defs
public import Silmaril.Logic.Lem.Elaboration.Shape.Expression

/-! # Typed definition chains and named Boolean claims -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

/-- Signature agreement for the explicit or monomorphic checker. -/
def Agrees : Option Signature → Signature → Prop
  | some required, actual => required = actual
  | none, actual => actual.params = []

/-- Independent evidence for a proposed scheme. The original source lowers
at the rigid parameters of this type. This makes no principality claim. -/
structure Proposed (w : World) (ns : Namespace) (e : Surface.ExprNode)
    (sig : Signature) (b : Body w.frag sig.scheme) : Prop where
  annotations : Annotation.Proposable ns e sig.scheme
  used : sig.UsesParams
  lowers : Lowers w ns sig.params [] Fin.elim0 e sig.result b.erase

/-- Projecting one of two distinct unrestricted names forces its type
to Bool and leaves one domain parameter absent from the result type.
The original query must still lower under that rigid parameter. -/
inductive QuantifiedProjection : Surface.ExprNode → Signature → Prop where
  | pair {all loc} {x y z : Surface.Name} (distinct : x.val ≠ y.val)
      (picked : z.val = x.val ∨ z.val = y.val) :
      QuantifiedProjection (.quant all [.name x, .name y] ⟨loc, .ident ⟨z, []⟩⟩)
        ⟨inferredNames 1, .bool⟩

/-- Require a binder at the parameter in the lowered term as well.
An overriding hook that specialized both names has no such evidence. -/
def QuantifiedProjection.binds {F n} : {d : Nat} → Linked F n d → Bool
  | _, .lam (.param _) _ => true
  | _, .lam _ b => binds b
  | _, .app f x => binds f || binds x
  | _, _ => false

theorem QuantifiedProjection.scheme_eq {e sig} (h : QuantifiedProjection e sig) :
    sig.scheme = ⟨1, .bool⟩ := by cases h; rfl

/-- The result alone cannot determine a use-site instantiation. -/
theorem QuantifiedProjection.ambiguous {e sig} (h : QuantifiedProjection e sig) :
    ∃ σ τ : Fin sig.scheme.arity → Ty 0, sig.scheme.body.subst σ = sig.scheme.body.subst τ ∧ σ ≠ τ := by
  rw [h.scheme_eq]
  exact ⟨fun _ => .bool, fun _ => .nat, rfl, fun eq => by cases congrFun eq 0⟩

/-- An unsigned bare name forwards the entire registered scheme. The
identity substitution retains even parameters absent from its result. -/
def SchemeAlias (w : World) (ns : Namespace) (e : Surface.ExprNode)
    (s : Scheme) (b : Linked w.frag s.arity 0) : Prop :=
  ∃ (p : Surface.Path) (k : Key) (c : w.frag.Const s), e = .ident p ∧
    ns.Resolves (components p) k ∧ w.lookup k = some ⟨s, c⟩ ∧ b = .global ⟨s, c, Ty.param⟩

/-- Only unsigned jobs admit generalization. Quantified projections and
forwarded scheme parameters have separate rules. Ordinary proposals still
require every parameter to occur in the result. -/
def Admitted (w : World) (ns : Namespace) (e : Surface.ExprNode)
    (spec : Option Signature) (sig : Signature) (b : Body w.frag sig.scheme) : Prop :=
  Agrees spec sig ∨ (spec = none ∧
    (Principal w ns e sig.scheme b ∨ (Annotated e sig ∨ InferredFormals w ns e sig) ∨ Proposed w ns e sig b ∨
      (QuantifiedProjection e sig ∧ QuantifiedProjection.binds b.erase) ∨ SchemeAlias w ns e sig.scheme b.erase ∨
      AppliedScheme w ns e sig b.erase ∨ Phantom.Forwarded w ns e sig.params b.erase))

/-- Every recorded key in the incoming world describes a bound symbol. -/
def World.inferredBound (w : World) : Prop :=
  ∀ k b, w.inferred.lookup k = some b → ∃ c, w.lookup k = some ⟨b.scheme, c⟩

/-- Freeze a key at the ordinary definition's complete, rigid scheme
in the *preceding* world. Signed and uniquely grouped schemes already
have keys available without this table. -/
def Shape.inferExport (w : World) (ns : Namespace) (spec : Option Signature)
    (e : Surface.Expr) (sig : Signature) :
    Option {k : Shape.Scheme sig.scheme // Shape.Of w ns sig.params [] Fin.elim0 (.empty _) e.val k} :=
  if spec.isSome || TupleShape.clear sig.result then none else
    Shape.readNode w ns sig.params [] Fin.elim0 (.empty _) (4 * e.span.stop.offset + 1) e.val sig.result

def Shape.exportKey (w : World) (ns : Namespace) (spec : Option Signature)
    (e : Surface.Expr) (sig : Signature) : Option (Shape.Scheme sig.scheme) :=
  (inferExport w ns spec e sig).map Subtype.val

/-- A typed program indexed by its exact source obligations and endpoints. -/
inductive Code : World → List Job → World → Type 1 where
  | install {w v s d p jobs} (i : CheckedInstallation w s d p) (ok : p.provided s w i.world)
      (rest : Code i.world jobs v) : Code w (.install s d p :: jobs) v
  | done (w) : Code w [] w
  | defn {w v k ns spec e jobs} (sig : Signature)
      (term : Checked w ns sig.params [] Fin.elim0 e.val sig.result)
      (agreement : Admitted w ns e.val spec sig term.term)
      (fresh : w.lookup k = none ∧ w.familyAt k = none)
      (rest : Code (w.extend k sig.scheme term.term (Shape.exportKey w ns spec e sig)) jobs v) :
      Code w (.definition k ns spec e :: jobs) v
  | claim {w v k ns kind e jobs} (term : ClaimBody w ns e.val)
      (rest : Code w jobs v) : Code w (.claim k ns kind e :: jobs) v

variable {w v u : World} {jobs : List Job}

def Code.extension {w v : World} {jobs : List Job} : Code w jobs v → Extension w v
  | .install i _ rest => i.extension.comp rest.extension
  | .done _ => .id _
  | .defn sig t _ fresh rest => .comp (.add _ _ sig.scheme t.term fresh.1 _) rest.extension
  | .claim _ rest => rest.extension

/-- Keep the source scope and checked body at the point of declaration. -/
structure Claim (w : World) where
  key : Key
  kind : Surface.ClaimKind
  source : Surface.Expr
  scope : Namespace
  origin : World
  checked : Checked origin scope [] [] Fin.elim0 source.val .bool
  extension : Extension origin w

def Claim.job (c : Claim w) : Job := .claim c.key c.scope c.kind c.source

def Job.isClaim : Job → Bool
  | .claim .. => true
  | .definition .. | .install .. => false

def Claim.term (c : Claim w) : ClosedBool w.frag := c.checked.term.map c.extension.hom

def Claim.value [TypeModel] (c : Claim w) : Bool := c.term.value w.model Fin.elim0

/-- Use the certified, target-specific interpretation, including named carriers. -/
def Claim.run (c : Claim w) : Bool :=
  @Term.value _ w.types _ _ w.runtime c.term Fin.elim0

def Claim.map (f : Extension w v) (c : Claim w) : Claim v :=
  {c with extension := c.extension.comp f}

/-- All selected claims, including those requiring universal closure. -/
structure Obligation (w : World) where
  key : Key
  kind : Surface.ClaimKind
  source : Surface.Expr
  scope : Namespace
  origin : World
  body : ClaimBody origin scope source.val
  extension : Extension origin w

def Obligation.job (c : Obligation w) : Job := .claim c.key c.scope c.kind c.source

def Obligation.map (f : Extension w v) (c : Obligation w) : Obligation v :=
  {c with extension := c.extension.comp f}

def Claim.obligation (c : Claim w) : Obligation w :=
  ⟨c.key, c.kind, c.source, c.scope, c.origin, .concrete c.checked, c.extension⟩

def Obligation.concrete? (c : Obligation w) : Option (Claim w) :=
  match c.body with
  | .concrete t => some ⟨c.key, c.kind, c.source, c.scope, c.origin, t, c.extension⟩
  | .schema .. => none

def Code.obligations {w v : World} {jobs : List Job} : Code w jobs v → List (Obligation v)
  | .install _ _ rest => rest.obligations
  | .done _ => []
  | .defn _ _ _ _ rest => rest.obligations
  | .claim (k := k) (ns := ns) (kind := kind) (e := e) t rest =>
    ⟨k, kind, e, ns, _, t, rest.extension⟩ :: rest.obligations

/-- Concrete Boolean observations. A schema is never sampled at a default type. -/
def Code.claims (code : Code w jobs v) : List (Claim v) :=
  code.obligations.filterMap Obligation.concrete?

/-- Extensional specification of a linked global. Its body lowers in a world
where the key is still absent. The final symbol denotes that body's value at
every type interpretation and parameter assignment. -/
def Defines (v : World) (key : Key) (ns : Namespace) (spec : Option Signature)
    (e : Surface.Expr) : Prop :=
  ∃ (sig : Signature) (w : World) (b : Body w.frag sig.scheme)
    (f : Extension w v) (c : v.frag.Const sig.scheme),
    Admitted w ns e.val spec sig b ∧ w.lookup key = none ∧
    Lowers w ns sig.params [] Fin.elim0 e.val sig.result b.erase ∧
    Lowers v ns sig.params [] Fin.elim0 e.val sig.result (b.map f.hom).erase ∧
    v.lookup key = some ⟨sig.scheme, c⟩ ∧
    (∀ δ, v.runtimeAt f.types_eq sig.scheme c δ = @Term.value _ w.types _ _ w.runtime b δ) ∧
    ∀ (D : TypeModel) (δ : TyEnv sig.scheme.arity),
      letI := D
      v.model sig.scheme c δ = b.value w.model δ

/-- Recover the original scope, rigid parameters, term and grouping
for a key that is still visible in the final canonical table. -/
def Shape.InferredOrigin (v : World) (k : Key) (ns : Namespace)
    (rhs : Surface.Expr) (b : Shape.Binding) : Prop :=
  ∃ (w : World) (sig : Signature) (t : Body w.frag sig.scheme) (x : Shape.Scheme sig.scheme)
    (f : Extension (w.extend k sig.scheme t (some x)) v),
    w.lookup k = none ∧ b = ⟨sig.scheme, x⟩ ∧ Admitted w ns rhs.val none sig t ∧
    Lowers w ns sig.params [] Fin.elim0 rhs.val sig.result t.erase ∧
    Shape.Of w ns sig.params [] Fin.elim0 (.empty _) rhs.val x ∧
    v.lookup k = some ⟨sig.scheme, f.hom _ (.inr .fresh)⟩

/-- The actual installation satisfies its policy. Every advertised value
survives subsequent files at the pending signature, when there was one. -/
def Installed (v : World) (s : Scope) (d : Surface.Decl) (p : Publication) : Prop :=
  ∃ (w : World) (i : CheckedInstallation w s d p) (f : Extension i.world v),
    (∀ x ∈ p.values, w.lookup (s.key x) = none ∧ ∃ c, i.world.lookup (s.key x) = some c ∧
      v.lookup (s.key x) = some (c.map f.hom) ∧ ∀ sig ∈ s.pending.lookup x, sig.scheme = c.1) ∧
    (∀ x ∈ p.families, w.familyAt (s.key x) = none ∧ ∃ b, i.world.familyAt (s.key x) = some b ∧
      v.familyAt (s.key x) = some (b.map f.hom) ∧
      ∀ sig ∈ s.pendingFamilies.lookup x, sig.profile = b.profile) ∧
    ∀ a ∈ p.aliases,
      (((w.lookup a.2).isSome ∨ a.2 ∈ p.values.map s.key) ∧
        ∃ c, i.world.lookup a.2 = some c ∧ v.lookup a.2 = some (c.map f.hom)) ∨
      (((w.familyAt a.2).isSome ∨ a.2 ∈ p.families.map s.key) ∧
        ∃ b, i.world.familyAt a.2 = some b ∧ v.familyAt a.2 = some (b.map f.hom))

/-- A source occurrence handled by the policy, including its publication
and the evidence for the resulting typed world. -/
def Adapted (v : World) (k : Key) (d : Surface.DeclNode) : Prop :=
  ∃ s span p, s.path = k ∧ p.valid s ∧ Installed v s ⟨span, d⟩ p

end Silmaril.Logic.Lem.Elaboration
