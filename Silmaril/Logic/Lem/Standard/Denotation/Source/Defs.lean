module

public import Silmaril.Logic.Lem.Standard.Denotation.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Installed

/-! # Original source equations for ordinary and qualified Lem definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Denotation
open Core Elaboration CrossTarget.Scheduled Reconstruction.Expression

/-- Values of source forms at the lexical imports. A handler receives
child meanings as functions of their local environments. -/
abbrev Meaning (w : World) {ps} (X : Forms ps) :=
  ∀ (M : Interpretation w.frag) (δ : TyEnv ps.length),
    letI := M.types
    Handler X (Reconstruction.Expression.Site.Value δ)

/-- Dictionary telescopes are indexed by the qualified scheme, whereas
a source tree is indexed by the lengths of its lists of names. The
constructor identifies the two without reordering either telescope. -/
inductive Scoped (w : World) (ns : Namespace) (ps ls : List String) (e : Surface.ExprNode)
    (X : Forms ps) : {n l : Nat} → Ctx n l → Ty n → Type 1 where
  | mk {Γ a} (tree : Tree w.lookup ns ps X ls Γ e a) : Scoped w ns ps ls e X Γ a

namespace Scoped
variable {w : World} {ns : Namespace} {ps ls : List String} {e : Surface.ExprNode}
  {X : Forms ps} {n l : Nat} {Γ : Ctx n l} {a : Ty n}

def emit (r : Scoped w ns ps ls e X Γ a) (code : Handler X (Reconstruction.Expression.Site.Code w.frag)) :
    Term w.frag Γ a :=
  match r with | .mk tree => tree.emit code

def meets (r : Scoped w ns ps ls e X Γ a) (code : Handler X (Reconstruction.Expression.Site.Code w.frag))
    (ok : Condition X w.frag) : Prop :=
  match r with | .mk tree => tree.Meets code ok

def denote (r : Scoped w ns ps ls e X Γ a) (μ : Meaning w X) (M : Interpretation w.frag) :
    (δ : TyEnv n) → @Env _ _ M.types δ Γ → @Val _ M.types δ a :=
  letI := M.types
  match r with | .mk tree => fun δ => tree.denote M.terms δ (μ M δ)

/-- Only the forms and child terms actually used by this tree. The
obligation ranges over *open* environments, including branch binders. -/
def laws (r : Scoped w ns ps ls e X Γ a) (code : Handler X (Reconstruction.Expression.Site.Code w.frag))
    (μ : Meaning w X) (M : Interpretation w.frag) : Prop :=
  letI := M.types
  HasData w M ∧ M.terms.reduct w.lists = Lists.model ∧
    ∀ δ, ∃ ok, r.meets code ok ∧ Realizes M.terms δ code ok (μ M δ)

end Scoped

variable {t : Surface.Target} {ss : Sources} {d : CrossTarget.Spine t ss} {k : Key} {a : Origin d k}

/-- The original expression is typed with *this* declaration's locals.
The extension forms can have a different, independently specified
vocabulary from the lowering, provided the emitted syntax matches. -/
abbrev Mixed (x : Input a) (X : Forms x.params) :=
  Scoped a.site.before a.site.scope.visible x.params (Classes.Adapter.slots a.q) x.rhs.val X a.q.ctx a.q.plain.body

open Classes.Adapter in
/-- A method of the original class after target selection. Its
canonical body must project this field, including for partial classes. -/
structure Projection (d : CrossTarget.Spine t ss) (k : Key) where
  site : CrossTarget.Scheduled.Site d.world
  job : site ∈ sites d.development.files
  published : k ∈ site.pub.values.map site.scope.key
  original : Classes.Class
  source : Classes.Source.ClassIn site.scope.visible site.scope.path site.decl.val original
  cls : Classes.Class
  selected : cls = targetClass original (activeFields t site.decl.val original)
  field : cls.Field
  key : methodKey cls field = k
  sym : d.world.frag.Const (cls.signature field).lower
  found : d.world.lookup k = some ⟨_, sym⟩
  saved : Stored d.world k (s := (cls.signature field).lower) (cls.selector field d.world.data)

open Classes.Adapter in
/-- Syntactic check at a published canonical method key. -/
def projection? (d : CrossTarget.Spine t ss) (k : Key) (fuel := 512) : Option (Projection d k) :=
  (sites d.development.files).attach.findSome? fun ⟨a, job⟩ => do
    if pub : k ∈ a.pub.values.map a.scope.key then
      let .ok ⟨c, hc⟩ := Classes.Source.readClassIn a.scope.visible fuel a.scope.path a.decl | none
      let dst := targetClass c (activeFields t a.decl.val c)
      (List.finRange dst.methods.length).findSome? fun i => do
        if key : methodKey dst i = k then
          let some ⟨sym, found⟩ := Classes.Link.qualified? d.world k (dst.signature i) | none
          let some saved := checkStored d.world k (s := (dst.signature i).lower) (dst.selector i d.world.data) | none
          return ⟨a, job, pub, c, hc, dst, rfl, i, key, sym, found, saved.down⟩
        else none
    else none

/-- A foreign specification implemented by a wrapper over incoming basis
symbols. Opaque primitive batches do not have such a certificate. -/
structure Catalogue (d : CrossTarget.Spine t ss) (k : Key) where
  site : CrossTarget.Scheduled.Site d.world
  job : site ∈ sites d.development.files
  published : k ∈ site.pub.values.map site.scope.key
  op : Library.Adapter.Symbol
  spec : Library.Adapter.SpecifiesExternal site.scope.visible site.scope.path op site.decl.val
  key : op.key = k
  incoming : Hom Library.Adapter.fragment (World.start d.policy d.types).frag
  sym : d.world.frag.Const op.scheme
  found : d.world.lookup k = some ⟨_, sym⟩
  saved : Stored d.world k (s := op.scheme) (op.body.map (incoming.comp d.development.files.extension.hom))

/-- Reproduce the carrier transport used by the scalar installer. -/
def libraryHereWith (p : Prepared t) {r : Rules} (inc : Component p.rules r p.types)
    {w : World} (hr : w.rules = some r) (hd : w.types = p.types) :
    Library.Adapter.Imports p.types w (hd.trans p.scalars.eq_types.symm) :=
  let h := p.scalars.eq_types.symm
  let lib := Library.Adapter.rules t p.types
  let part : Component lib r p.types := p.scalarPart (p.expressionPart.trans inc)
  let b := h ▸ part.primitives
  includeThrough (w.includes hr (hd.trans h)) (includeThrough b (Library.Adapter.ownBasis t p.types))

def libraryHere (p : Prepared t) {w : World} (hr : w.rules = some p.rules) (hd : w.types = p.types) :
    Library.Adapter.Imports p.types w (hd.trans p.scalars.eq_types.symm) :=
  libraryHereWith p (.refl _) hr hd

def libraryAt (p : Prepared t) :
    Library.Adapter.Imports p.types (World.start p.rules p.types) p.scalars.eq_types.symm :=
  libraryHere p rfl rfl

/-- The original scalar and Boolean symbol slots of a Standard link. -/
def libraryImports (p : Prepared t) : Hom Library.Adapter.fragment (World.start p.rules p.types).frag :=
  letI := Library.Scalar.types p.types
  (libraryAt p).hom

/-- Match the canonical specification and exact original template. -/
def catalogue? (d : CrossTarget.Spine t ss)
    (i : Hom Library.Adapter.fragment (World.start d.policy d.types).frag) (k : Key) (fuel := 512) :
    Option (Catalogue d k) :=
  (sites d.development.files).attach.findSome? fun ⟨a, job⟩ => do
    if pub : k ∈ a.pub.values.map a.scope.key then
      let .ok ⟨op, spec⟩ := Library.Adapter.checkSpec a.scope.visible a.scope.path fuel a.decl | none
      if key : op.key = k then
        let some ⟨sym, hc⟩ := Classes.Link.qualified? d.world k ⟨op.scheme, []⟩ | none
        let some saved := checkStored d.world k (s := op.scheme) (op.body.map (i.comp d.development.files.extension.hom)) | none
        return ⟨a, job, pub, op, spec, key, i, sym, hc, saved.down⟩
      else none
    else none

/-- The incoming primitive named by one catalogue operation. -/
def catalogueSlot : (op : Library.Adapter.Symbol) → Library.Adapter.fragment.Const op.scheme
  | .scalar e => .inl (.external e)
  | .failwith => .inl .failwith
  | .boolean o => .inr (.op o)

/-- The scalar carriers and the full incoming library table are standard.
The remaining nominal carriers can depend on the candidate. -/
def Catalogue.basis (p : Catalogue d k) (N : Interpretation d.world.frag) (base : TypeModel) : Prop :=
  (N.reduct d.development.files.extension.hom).reduct p.incoming = ⟨_, Library.Adapter.model base⟩

/-- A syntactic certificate. In particular no equation on the final
model or the value of an installed function occurs here. -/
inductive Clause (d : CrossTarget.Spine t ss) (k : Key) : Type 2 where
  | method (p : Projection d k)
  | catalogue (p : Catalogue d k)
  | ordinary {ns spec rhs} (job : Job.definition k ns spec rhs ∈ d.jobs) (w : World)
      (sig : Elaboration.Signature) (b : Checked w ns sig.params [] Fin.elim0 rhs.val sig.result)
      (ok : Elaboration.Admitted w ns rhs.val spec sig b.term) (fresh : w.lookup k = none)
      (tail : Extension (w.extend k sig.scheme b.term (Shape.exportKey w ns spec rhs sig)) d.world)
      {X : Forms sig.params} (tree : Scoped w ns sig.params [] rhs.val X Fin.elim0 sig.result)
      (code : Handler X (Reconstruction.Expression.Site.Code w.frag)) (μ : Meaning w X)
      (exactTerm : tree.emit code = b.term)
  | direct {a : Origin d k} (x : Input a) (B : Classes.Backend a.site.before.frag)
      (u : Body (Classes.source a.site.before.frag) a.q.plain)
      (table : Classes.Adapter.Installed a.site.before a.site.prior.context.factories B.instances)
      (source : Classes.Adapter.Admitted a.site.before a.site.prior.context a.site.scope.visible x.rhs x.spec B a.q u)
      (v : Term a.site.before.frag a.q.ctx a.q.plain.body)
      (data : B.data = a.site.before.data) (ins : Classes.Adapter.Inserts B a.q u v)
      (saved : Stored a.site.after k (s := a.q.lower)
        ((Classes.abstractArgs (a.q.domains Ty.param) v).map a.site.install.extension.hom))
  | mixed {a : Origin d k} (x : Input a) {X : Forms x.params} (tree : Mixed x X)
      (code : Handler X (Reconstruction.Expression.Site.Code a.site.before.frag)) (μ : Meaning a.site.before X)
      (saved : Stored a.site.after k (s := a.q.lower)
        ((Classes.abstractArgs (a.q.domains Ty.param) (tree.emit code)).map a.site.install.extension.hom))

namespace Clause

/-- Assumptions about the primitive operations in the preceding scope. -/
def laws (r : Clause d k) (N : Interpretation d.world.frag) : Prop :=
  match r with
  | .ordinary _ _ _ _ _ _ tail tree code μ _ => tree.laws code μ (N.reduct (Hom.left.comp tail.hom))
  | .catalogue p =>
    HEq ((N.reduct d.development.files.extension.hom).terms _ (p.incoming _ (catalogueSlot p.op)))
      (p.op.meaning N.types)
  | .method .. | .direct .. => HasData d.world N
  | .mixed (a := a) _ tree code μ _ => tree.laws code μ (N.reduct a.site.through.hom)

/-- The caller reads the exported identity. The right side interprets
the original syntax at the preceding reduct, with no final-table search. -/
def holds (r : Clause d k) (N : Interpretation d.world.frag) : Prop :=
  letI := N.types
  match r with
  | .catalogue p => HEq (N.terms _ p.sym) (p.op.meaning N.types)
  | .method p =>
    ∀ (δ : TyEnv 1) (ds : Val δ (p.cls.dict (.param 0))), N.terms _ p.sym δ ds =
      (p.cls.field_param p.field ▸ Classes.Dictionary.get δ ds p.field : Val δ (p.cls.methods.get p.field).2)
  | .ordinary _ _ sig _ _ _ tail tree _ μ _ =>
    ∀ δ, N.terms sig.scheme (tail.hom _ (.inr .fresh)) δ =
      tree.denote μ (N.reduct (Hom.left.comp tail.hom)) δ (fun i => i.elim0)
  | .direct x B u table source .. => (RHS.direct (x := x) B u table source).Agrees N
  | .mixed (a := a) _ tree _ μ _ =>
    ∀ δ ds, Curried.uncurry δ (a.q.domains Ty.param) a.q.plain.body (N.terms _ a.final δ) ds =
      tree.denote μ (N.reduct a.site.through.hom) δ (Indreln.Binders.extend (fun i => i.elim0) ds)

end Clause
end Silmaril.Logic.Lem.Standard.Denotation
