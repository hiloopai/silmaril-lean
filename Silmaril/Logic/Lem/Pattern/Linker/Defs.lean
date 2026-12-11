module

public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Guard
public import Silmaril.Logic.Lem.Pattern.Linker.Declaration.Check
public import Silmaril.Logic.Lem.Pattern.Linker.Keys.Results.Defs
public import Silmaril.Logic.Lem.Pattern.Primitives.Symbols

/-! # Pattern rules and hooks for the standard Lem file linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker

open Core Elaboration

structure Imports (f : Frame) where
  dataLaw : @Model.reduct f.types _ _ f.data f.runtime = @Data.model f.types
  tests : @Includes f.types _ _ f.runtime (@Primitives.model f.types)

/-- A known constructor without certified operators must fail specialization,
including a bare nullary name. -/
def Imports.resolver {f : Frame} (lib : Imports f) (ns : Namespace) (ps : List String)
    (obs : @Observations f.types := @instObservations f.types) :
    @Resolver f.types obs _ f.runtime ps.length :=
  letI := f.types
  { data := ⟨f.data, lib.dataLaw⟩
    primitives := lib.tests
    annotation? := fun t => (lowerTypeIn ns ps (t.span.stop.offset + 1) t).toOption.map (·.val)
    partialAnnotation := fun t a => (Annotation.check ns ps (t.span.stop.offset + 1) t a).isSome
    head? := fun p => (ns.constructorAt (components p)).map fun _ => ⟨0, fun _ => none⟩ }

/-- A policy fixes the interpretation of additional pattern names before
checking. A client can require faithful imports of its own primitive model
and supply one observation family across all rows. -/
structure Profile where
  Evidence : Frame → Type
  observations {f : Frame} : Evidence f → @Observations f.types := fun _ => @instObservations f.types
  extend {f : Frame} (h : Evidence f) (ns : Namespace) (ps : List String) :
    @Resolver f.types (observations h) _ f.runtime ps.length →
    @Resolver f.types (observations h) _ f.runtime ps.length

structure ImportAt (f : Frame) {D : TypeModel} {F : Fragment} (M : @Model D F) where
  types : f.types = D
  symbols : @Includes D _ _ (f.runtimeAt types) M

/-- Use a library on fixed carriers. Different copies of that library in a
combined policy must all have its specified interpretation. -/
def Profile.on {D : TypeModel} {F : Fragment} (M : @Model D F) (obs : @Observations D)
    (extend : ∀ {G : Fragment} {N : @Model D G}, @Includes D _ _ N M → Namespace → (ps : List String) →
      @Resolver D obs _ N ps.length → @Resolver D obs _ N ps.length) : Profile where
  Evidence f := ImportAt f M
  observations h := h.types.symm ▸ obs
  extend := fun {f} h => by
    obtain ⟨hd, symbols⟩ := h
    cases hd
    exact extend symbols

def Profile.standard : Profile where
  Evidence _ := Unit
  extend _ _ _ := id

def Profile.resolver (P : Profile) {f : Frame} (h : P.Evidence f) (lib : Imports f)
    (ns : Namespace) (ps : List String) :=
  P.extend h ns ps (lib.resolver ns ps (P.observations h))

def step (P : Profile) (f : Frame) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (e : Surface.ExprNode) (a : Ty ps.length) (t : Term f.frag Γ a) (cs : List (Premise f.frag ps)) :
    Prop :=
  ∃ (lib : Imports f) (h : P.Evidence f) (l : Locals ps.length) (s : SameScope l ls Γ),
    Denotes (P.resolver h lib ns ps) l e (s.inward t) cs

/-- These forms cannot use an ordinary expression rule. Later patterned
parameters can also be reached beneath ordinary lambdas. -/
def needsStep : Surface.ExprNode → Prop
  | .cases .. => True
  | .lambda (p :: _) _ => simple p = none
  | .letIn b _ => bindingRhs b = none
  | _ => False

/-- A lowered node and all recursively justified children in the final world.
The relational first-match judgment uses the original scope and model. -/
def Origin (P : Profile) (v : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (node : Surface.ExprNode) (a : Ty ps.length) (code : Linked v.frag ps.length ls.length) : Prop :=
  ∃ (w : World) (f : Extension w v) (t : Term w.frag Γ a) (cs : List (Premise w.frag ps)),
    code = (t.map f.hom).erase ∧ step P w.frame ns ps ls Γ node a t cs ∧
    ∀ c ∈ cs, Lowers v ns ps c.locals c.ctx c.node c.type (c.term.map f.hom).erase

/-- A required pattern node, possibly beneath leading function parameters
or transparent source wrappers. -/
inductive Encloses : Surface.ExprNode → Prop where
  | here {e} : needsStep e → Encloses e
  | lam {p qs rhs} : Encloses (curry qs rhs).val → Encloses (.lambda (p :: qs) rhs)
  | paren {e} : Encloses e.val → Encloses (.paren e)
  | block {e} : Encloses e.val → Encloses (.block e)
  | typed {e ty} : Encloses e.val → Encloses (.typed e ty)

/-- An ordinary binder contributes an actual Core lambda. The suffix
must reach a pattern origin, possibly before all simple binders are stripped. -/
inductive EnclosedOrigin (P : Profile) (v : World) (ns : Namespace) (ps : List String) :
    List String → Surface.ExprNode → {n d : Nat} → {Γ : Ctx n d} → {a : Ty n} →
      Term v.frag Γ a → Prop where
  | here {ls Γ e a} {u : Term v.frag Γ a} :
      Origin P v ns ps ls Γ e a u.erase → EnclosedOrigin P v ns ps ls e u
  | lam {ls p qs rhs x a b} {Γ : Ctx ps.length ls.length} {u : Term v.frag (Γ.push a) b} :
      distinct (p :: qs) → DomainIn ns ps p x a →
      EnclosedOrigin P v ns ps (x :: ls) (curry qs rhs).val u →
      EnclosedOrigin P v ns ps ls (.lambda (p :: qs) rhs) (.lam u)
  | paren {ls e} {Γ : Ctx ps.length ls.length} {a} {u : Term v.frag Γ a} :
      EnclosedOrigin P v ns ps ls e.val u → EnclosedOrigin P v ns ps ls (.paren e) u
  | block {ls e} {Γ : Ctx ps.length ls.length} {a} {u : Term v.frag Γ a} :
      EnclosedOrigin P v ns ps ls e.val u → EnclosedOrigin P v ns ps ls (.block e) u
  | typed {ls e ty} {Γ : Ctx ps.length ls.length} {a} {u : Term v.frag Γ a} :
      Annotation.Fits ns ps ty a → EnclosedOrigin P v ns ps ls e.val u →
      EnclosedOrigin P v ns ps ls (.typed e ty) u

def declaration {ps : List String} (P : Profile) (f : Frame) (s : Scope) (d : Surface.Decl) (p : Publication)
    (v : Frame) (c : Premise f.frag ps) : Prop :=
  ∃ (lib : Imports f) (h : P.Evidence f) (src : Surface.Pattern) (rhs : Surface.Expr),
    lhs? s.visible d.val = some (src, rhs) ∧
      Destructures (P.resolver h lib s.visible ps) s src rhs p v c

/-- Generalization belongs to the entire initializer. An individual
projection can omit any of these parameters from its result type. -/
abbrev Quantifies (p : Publication) (ps : List String) (a : Ty ps.length) : Prop :=
  ps = [] ∨ (p.values ≠ [] ∧ (Signature.mk ps a).UsesParams)

structure Initializer (F : Fragment) (p : Publication) where
  params : List String
  child : Premise F params
  quantifies : Quantifies p params child.type

/-- A source occurrence has a checked RHS before any of its names are
defined. The simultaneous matching law holds in the final runtime. -/
def SourceBindings (P : Profile) (v : World) (k : Key) (d : Surface.DeclNode) : Prop :=
  ∃ (w : World) (f : Extension w v) (s : Scope) (span : Surface.Span) (p : Publication)
    (c : Initializer w.frag p),
    s.path = k ∧ p.valid s ∧ (∀ x ∈ p.values, w.lookup (s.key x) = none) ∧
    Justified w s.visible c.child ∧
    Lowers v s.visible c.params c.child.locals c.child.ctx c.child.node c.child.type (c.child.term.map f.hom).erase ∧
    declaration P w.frame s ⟨span, d⟩ p v.frame c.child

def rulesWith (P : Profile) (target : Surface.Target) (D : TypeModel) : Rules where
  target := target
  basis := Basis.onWith (@Primitives.model D) Primitives.symbolEq
  reserved := reserved
  step := step P
  declarationStep w s d p v cs :=
    ∃ c : Initializer w.frag p, cs = [⟨s.visible, c.params, c.child⟩] ∧ declaration P w s d p v c.child

def rules := rulesWith .standard

variable {P : Profile} {target : Surface.Target} {D : TypeModel} {r : Rules} {w : World}

/-- Invert a composed policy at a specific node. A direct rule has no
child premises and therefore cannot justify a pattern expression. -/
structure GovernedExpr (P : Profile) (r : Rules) (e : Surface.ExprNode) : Prop where
  direct {f ns ps ls Γ a t} : ¬ r.expression f ns ps ls Γ e a t
  children {f ns ps ls Γ a t cs} : r.step f ns ps ls Γ e a t cs → step P f ns ps ls Γ e a t cs

/-- A destructuring job must justify exactly its original RHS in the
preceding world, including when it publishes no values. -/
structure Governed (P : Profile) (r : Rules) (d : Surface.DeclNode) : Prop where
  direct {f s span p v} : ¬ r.declaration f s ⟨span, d⟩ p v
  children {f s span p v cs} : r.declarationStep f s ⟨span, d⟩ p v cs →
    ∃ c : Initializer f.frag p, cs = [⟨s.visible, c.params, c.child⟩] ∧ declaration P f s ⟨span, d⟩ p v c.child

theorem GovernedExpr.self {e} : GovernedExpr P (rulesWith P target D) e :=
  ⟨fun h => h, fun h => h⟩

theorem Governed.self {d} : Governed P (rulesWith P target D) d :=
  ⟨fun h => h, fun h => h⟩

theorem GovernedExpr.union {q e} (hr : GovernedExpr P r e) (hq : GovernedExpr P q e)
    (eq : r.target = q.target) : GovernedExpr P (r.union q eq) e :=
  ⟨fun h => h.elim hr.direct hq.direct, fun h => h.elim hr.children hq.children⟩

theorem Governed.union {q d} (hr : Governed P r d) (hq : Governed P q d)
    (eq : r.target = q.target) : Governed P (r.union q eq) d :=
  ⟨fun h => h.elim hr.direct hq.direct, fun h => h.elim hr.children hq.children⟩

/-- A component supplies a reference embedding, even in a larger policy. -/
def imports (i : Component (rulesWith P target D) r D) (hr : w.rules = some r) (hd : w.types = D) :
    Imports w.frame :=
  match D, hd with
  | _, rfl =>
    letI := w.types
    ⟨w.dataLaw (by simp [hr]), includeThrough (i.includes hr rfl) (Basis.onSelf Primitives.model)⟩

def expressionHookWith (i : Component (rulesWith P target D) r D) (hr : w.rules = some r)
    (hd : w.types = D) (h : P.Evidence w.frame)
    (ns : Namespace) (ps : List String) (go : Recur w ns ps) (keys : Option (Keys.Context w ns ps))
    (ls : List String) (Γ : Ctx ps.length ls.length) (e : Surface.Expr) (hint : Option (Ty ps.length))
    (maker : Option (Maker w) := none) : Option (Check (Synth w ns ps ls Γ e.val)) :=
  let required := reserved ns e.val
  let guide := hint.isNone && (e.val matches .lambda ..)
  let localFn := !required && (e.val matches .letIn ⟨.function .., _, _⟩ _ | .letIn ⟨_, _, ⟨_, .lambda ..⟩⟩ _)
  if required || guide || localFn then do
    let lib := imports i hr hd
    let ⟨l, s⟩ := locals ls Γ
    let R := P.resolver h lib ns ps
    let guided := if guide then guidedWith? R go l keys e.span e.val
      else if localFn then localFunctionWith? R go l keys e.span hint e.val else none
    let check ← guided <|> if required then some (checkWithMaker R go l keys e.span hint maker e.val) else none
    return do
      let v ← check
      let t := s.outward v.term
      have rule : step P w.frame ns ps ls Γ e.val v.type t v.children :=
        ⟨lib, h, l, s, (s.in_out v.term).symm ▸ v.denotes⟩
      let ok := i.rules.2.2.2 _ _ _ _ _ _ _ _ _ rule
      return ⟨v.type, Checked.adaptStep t v.children hr ok v.checked⟩
  else none

def expressionHook (i : Component (rulesWith P target D) r D) (hr : w.rules = some r)
    (hd : w.types = D) (h : P.Evidence w.frame) (maker : Option (Maker w) := none) : ExpressionHook w :=
  fun ns ps go ls Γ e hint => expressionHookWith i hr hd h ns ps go none ls Γ e hint maker

def expressionHookKeys (i : Component (rulesWith P target D) r D) (hr : w.rules = some r)
    (hd : w.types = D) (h : P.Evidence w.frame)
    (ns : Namespace) (ps : List String) (go : RecurKeys w ns ps)
    (ls : List String) (Γ : Ctx ps.length ls.length) (δ : Shape.Locals Γ)
    (e : Surface.Expr) (hint group : Option (Ty ps.length)) (maker : Option (Maker w) := none) :
    Option (Check (Synth w ns ps ls Γ e.val)) :=
  let unkeyed : Recur w ns ps := fun xs ctx t a => go xs ctx (δ.forward (ls := ls) xs ctx) t a none
  Keys.checkResult δ e group <|
    Keys.inferParameter go δ e hint group <|>
    expressionHookWith i hr hd h ns ps unkeyed (some ⟨go, ls, Γ, δ, group⟩) ls Γ e hint maker

def hooksWith (i : Component (rulesWith P target D) r D)
    (evidence : (w : World) → w.rules = some r → w.types = D → P.Evidence w.frame)
    (maker : (w : World) → w.rules = some r → w.types = D → Option (Maker w) := fun _ _ _ => none)
    (certify : (w : World) → w.rules = some r → w.types = D → HitCheck w := fun w _ _ => autoHit w) :
    Hooks (some r) D where
  plan := plan
  installStep w hr hd s d p go :=
    match shape : lhs? s.visible d.val with
    | none => none
    | some (src, rhs) => some <| do
      let lib := imports i hr hd
      let h := evidence w hr hd
      let view := P.resolver h lib s.visible
      let ⟨ps,hint⟩ := inputPlan view s src rhs p
      let v ← destructureAt (view ps) s src rhs p (go ps) hint (certify w hr hd)
      let .isTrue used := (inferInstance : Decidable (Quantifies p ps v.premise.type))
        | reject src.span "unused type parameter in pattern initializer"
      let cs : List (DeclPremise w.frag) := [⟨s.visible, ps, v.premise⟩]
      let rule := i.declarationStep w.frame s d p v.world.frame cs
        ⟨⟨ps,v.premise,used⟩, rfl, lib, h, src, rhs, shape, v.semantics⟩
      return Installation.step v.extension hr cs rule
        (by simpa only [cs, List.forall_mem_singleton, DeclPremise.Lowered, Justified] using v.checked)
  expression w hr hd := expressionHook i hr hd (evidence w hr hd) (maker w hr hd)
  expressionGroup w hr hd ns ps go ls Γ δ e hint group :=
    expressionHookKeys i hr hd (evidence w hr hd) ns ps go ls Γ δ e hint group (maker w hr hd)
  propose w hr hd ns e :=
    Constraints.proposeWithSignatures (P.resolver (evidence w hr hd) (imports i hr hd) ns []) ns e

def adapter (target : Surface.Target) (D : TypeModel) : Adapter (rules target D) D :=
  fun _ i => hooksWith i (fun _ _ _ => ())

/-- Give a pattern profile access to a companion's imports. Both components
see the same containing policy, even inside another combination. -/
def attach {a : Rules} (base : Adapter a D) (P : Profile)
    (supply : ∀ {r}, Component a r D → (w : World) →
      w.rules = some r → w.types = D → P.Evidence w.frame) :
    Adapter (a.union (rulesWith P a.target D) rfl) D := fun r i =>
  have eq : a.target = (rulesWith P a.target D).target := rfl
  let owner := (Component.left eq).trans i
  (base r owner).orElse (hooksWith ((Component.right eq).trans i) (supply owner))

end Silmaril.Logic.Lem.Pattern.Linker
