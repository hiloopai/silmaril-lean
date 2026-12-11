module

public import Silmaril.Logic.Lem.Directives.Linker.Declaration

/-! # Directive policy for the shared Lem linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker
open Elaboration

/-- A local promise or a visible unavailable signature at the canonical
key suffices for presentation. Neither supplies a runtime value. -/
def known (w : Frame) (s : Scope) (sym : Subject) : Bool :=
  match sym.kind with
  | .function => (w.lookup sym.key).isSome || (w.familyAt sym.key).isSome ||
      localPromise s sym.key || (s.visible.unavailableAt sym.key).isSome
  | .ty | .mod => true
  | .field => false

def moduleRename (t : Surface.Target) : Surface.DeclNode → Bool
  | .directive (.renameModule ts _) | .directive (.rename ts .mod ..) => raw t ts
  | _ => false

def renameFree (t : Surface.Target) (s : Scope) (d : Surface.DeclNode) (sym : Subject) : Bool :=
  let previous := match d with
    | .directive (.rename _ .mod p _) =>
      sources s.visible p sym.key ++ within s.visible (components p) sym.key
    | _ => annotations s.visible sym.key
  sym.kind != .mod || !(previous.any (moduleRename t))

/-- Administrative jobs and checked type representations must preserve the frame. -/
inductive Preserves (t : Surface.Target) (w : Frame) (s : Scope) (d : Surface.Decl) :
    Publication → Frame → Prop where
  | spec {x y sig shape} : Plans t s d.val (.spec x y sig shape) → Preserves t w s d (specPub x y sig shape) w
  | typeRep {k} : Plans t s d.val (.typeRep k) → Preserves t w s d (annotateKey k) w
  | ignore : Plans t s d.val .ignore → Preserves t w s d {} w
  | metadata {sym op} : Plans t s d.val (.admin sym op) → known w s sym →
      renameFree t s d.val sym → Preserves t w s d (adminPub s sym op) w

/-- An unrestricted ASCII site refers to one key in both namespaces.
An immediate symbol survives in the final world. A local promise must
be discharged at its original full scheme or numeric profile. -/
def LinkedAlias (v : World) (owner : Key) (p : Surface.Path) (name : String) : Prop :=
  ∃ (s : Scope) (k : Key) (pub : Publication), s.path = owner ∧
    Address s.visible .function p k ∧ simpleAscii name ∧ pub.valid s ∧
    let out := s.install pub (.directive (.asciiRep .all .function p name))
    out.visible.values.lookup name = some k ∧ out.exports.values.lookup name = some k ∧
    (((∀ x, k = s.key x → s.pending.lookup x = none ∧ s.pendingFamilies.lookup x = none) ∧
      ((v.lookup k).isSome ∨ (v.familyAt k).isSome)) ∨
     (∃ x sig c, k = s.key x ∧ s.pending.lookup x = some sig ∧ v.lookup k = some ⟨sig.scheme, c⟩) ∨
     (∃ x sig f, k = s.key x ∧ s.pendingFamilies.lookup x = some sig ∧
       v.familyAt k = some f ∧ sig.profile = f.profile))

/-- A source spelling for a type-only signature. In a separated build
neither ordinary nor numeric calls can obtain an implementation. -/
def UnavailableAlias (v : World) (owner : Key) (p : Surface.Path) (name : String) : Prop :=
  ∃ (s : Scope) (k : Key) (sig : Signature), s.path = owner ∧
    Address s.visible .function p k ∧ simpleAscii name ∧ s.visible.unavailableAt k = some sig ∧
    let pub := Unavailable.aliasPub k name
    let out := s.install pub (.directive (.asciiRep .all .function p name))
    pub.valid s ∧ out.visible.values.lookup name = some k ∧ out.exports.values.lookup name = some k ∧
      v.lookup k = none ∧ v.familyAt k = none

/-- A stored symbol in the resulting frame must mean the value of the
original closed, typed RHS in the preceding frame at every assignment. -/
def Denotes (w v : Frame) (key : Key) (sig : Signature) (b : Body w.frag sig.scheme) : Prop :=
  ∃ (e : v.types = w.types) (c : v.frag.Const sig.scheme), v.lookup key = some ⟨sig.scheme, c⟩ ∧
    v.runtimeAt e sig.scheme c = @Core.Term.value _ w.types _ _ w.runtime b

def premise (w : Frame) (s : Scope) (sig : Signature) (e : Surface.Expr) (b : Body w.frag sig.scheme) :
    DeclPremise w.frag := ⟨s.visible, sig.params, [], Fin.elim0, e.val, sig.result, b⟩

/-- One closed RHS judgment, checked against the preceding lexical scope.
The replacement case retains the whole frame, including symbol identity. -/
inductive Installs (t : Surface.Target) (w : Frame) (s : Scope) (d : Surface.Decl) :
    Publication → Frame → List (DeclPremise w.frag) → Prop where
  | fresh {x count rhs sig v} (b : Body w.frag sig.scheme) :
      Plans t s d.val (.template (s.key x) (some x) count rhs) →
      w.lookup (s.key x) = none → count ≤ arity sig.result →
      (s.pending.lookup x = none ∨ s.pending.lookup x = some sig) →
      Denotes w v (s.key x) sig b →
      Installs t w s d (templatePub (s.key x) (some x)) v [premise w s sig rhs b]
  | replace {k count rhs sig} (b : Body w.frag sig.scheme) :
      Plans t s d.val (.template k none count rhs) → count ≤ arity sig.result →
      Denotes w w k sig b →
      Installs t w s d (templatePub k none) w [premise w s sig rhs b]

/-- A source template in the final development. Its body still lowers
in the original scope and implements the symbol for every assignment. -/
def Realized (t : Surface.Target) (s : Scope) (d : Surface.DeclNode) (p : Publication)
    (v : World) : Prop :=
  ∃ k x count rhs, TemplateAt t s d k x count rhs ∧ p = templatePub k x ∧
    ∃ (sig : Signature) (b : Body v.frag sig.scheme),
      count ≤ arity sig.result ∧ Lowers v s.visible sig.params [] Fin.elim0 rhs.val sig.result b.erase ∧
      Denotes v.frame v.frame k sig b

/-- The originally selected expression defines the promised scheme.
No equality with the other selection or foreign token is required. -/
def DefinesPromise (t dst : Surface.Target) (s : Scope) (x : String) (id : Surface.Path)
    (xs : List Surface.Name) (e : Surface.Expr) (v : World) : Prop :=
  (t == dst) ∧ Address s.visible .function id (s.key x) ∧
    formalsOK s.visible (xs.map variablePattern) ∧ locked t s.visible id (s.key x) = false ∧
    Inactive.Replacement.quoted e = false ∧ ∃ sig, PlainPromise s x sig ∧ xs.length ≤ arity sig.result ∧
      ∃ b : Body v.frag sig.scheme,
        Lowers v s.visible sig.params [] Fin.elim0 (curry (xs.map variablePattern) e).val sig.result b.erase ∧
        Denotes v.frame v.frame (s.key x) sig b

def rules (t : Surface.Target) : Rules where
  target := t
  reserved ns e := inlineHead t ns [] e
  expression := Unfold t
  step := Apply t
  declaration := Preserves t
  declarationStep := Installs t

/-- For inversion of a composed policy on one source node. Other components
may have arbitrarily many expression rules and unrelated declaration rules. -/
structure Accounts (t : Surface.Target) (r : Rules) (d : Surface.DeclNode) : Prop where
  direct : ∀ {w s l p v}, r.declaration w s ⟨l, d⟩ p v → Preserves t w s ⟨l, d⟩ p v
  step : ∀ {w s l p v cs}, r.declarationStep w s ⟨l, d⟩ p v cs → Installs t w s ⟨l, d⟩ p v cs

theorem Accounts.self {t d} : Accounts t (rules t) d := ⟨fun h => h, fun h => h⟩

theorem Accounts.union {t d r q} (hr : Accounts t r d) (hq : Accounts t q d)
    (eq : r.target = q.target) : Accounts t (r.union q eq) d :=
  ⟨fun h => h.elim hr.direct hq.direct, fun h => h.elim hr.step hq.step⟩

end Silmaril.Logic.Lem.Directives.Linker
