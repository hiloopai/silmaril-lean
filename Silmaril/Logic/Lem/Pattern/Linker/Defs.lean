module

public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Check
public import Silmaril.Logic.Lem.Pattern.Linker.Declaration.Check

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

def declaration (P : Profile) (f : Frame) (s : Scope) (d : Surface.Decl) (p : Publication)
    (v : Frame) (c : Premise f.frag []) : Prop :=
  ∃ (lib : Imports f) (h : P.Evidence f) (src : Surface.Pattern) (rhs : Surface.Expr),
    lhs? s.visible d.val = some (src, rhs) ∧
      Destructures (P.resolver h lib s.visible []) s src rhs p v c

/-- A source occurrence has a checked RHS before any of its names are
defined. The simultaneous matching law holds in the final runtime. -/
def SourceBindings (P : Profile) (v : World) (k : Key) (d : Surface.DeclNode) : Prop :=
  ∃ (w : World) (f : Extension w v) (s : Scope) (span : Surface.Span) (p : Publication)
    (c : Premise w.frag []),
    s.path = k ∧ p.valid s ∧ (∀ x ∈ p.values, w.lookup (s.key x) = none) ∧
    Justified w s.visible c ∧
    Lowers v s.visible [] c.locals c.ctx c.node c.type (c.term.map f.hom).erase ∧
    declaration P w.frame s ⟨span, d⟩ p v.frame c

def rulesWith (P : Profile) (target : Surface.Target) (D : TypeModel) : Rules where
  target := target
  basis := Basis.on (@Primitives.model D)
  reserved := reserved
  step := step P
  declarationStep w s d p v cs :=
    ∃ c, cs = [⟨s.visible, [], c⟩] ∧ declaration P w s d p v c

def rules := rulesWith .standard

variable {P : Profile} {target : Surface.Target} {D : TypeModel} {r : Rules} {w : World}

/-- A component supplies a reference embedding, even in a larger policy. -/
def imports (i : Component (rulesWith P target D) r D) (hr : w.rules = some r) (hd : w.types = D) :
    Imports w.frame :=
  match D, hd with
  | _, rfl =>
    letI := w.types
    ⟨w.dataLaw (by simp [hr]), includeThrough (i.includes hr rfl) (Basis.onSelf Primitives.model)⟩

def expressionHook (i : Component (rulesWith P target D) r D) (hr : w.rules = some r)
    (hd : w.types = D) (h : P.Evidence w.frame) : ExpressionHook w := fun ns ps go ls Γ e hint =>
  let required := reserved ns e.val
  let guide := hint.isNone && (e.val matches .lambda ..)
  if required || guide then do
    let lib := imports i hr hd
    let ⟨l, s⟩ := locals ls Γ
    let R := P.resolver h lib ns ps
    let guided := if guide then guided? R go l e.span e.val else none
    let check ← guided <|> if required then some (checkNode R go l e.span hint e.val) else none
    return do
      let v ← check
      let t := s.outward v.term
      have rule : step P w.frame ns ps ls Γ e.val v.type t v.children :=
        ⟨lib, h, l, s, (s.in_out v.term).symm ▸ v.denotes⟩
      let ok := i.rules.2.2.2 _ _ _ _ _ _ _ _ _ rule
      return ⟨v.type, Checked.adaptStep t v.children hr ok v.checked⟩
  else none

def hooksWith (i : Component (rulesWith P target D) r D)
    (evidence : (w : World) → w.rules = some r → w.types = D → P.Evidence w.frame) :
    Hooks (some r) D where
  plan := plan
  installStep w hr hd s d p go :=
    match shape : lhs? s.visible d.val with
    | none => none
    | some (src, rhs) => some <| do
      let lib := imports i hr hd
      let h := evidence w hr hd
      let v ← destructure (P.resolver h lib s.visible []) s src rhs p (go [])
      let cs : List (DeclPremise w.frag) := [⟨s.visible, [], v.premise⟩]
      let rule := i.declarationStep w.frame s d p v.world.frame cs
        ⟨v.premise, rfl, lib, h, src, rhs, shape, v.semantics⟩
      return Installation.step v.extension hr cs rule
        (by simpa only [cs, List.forall_mem_singleton, DeclPremise.Lowered, Justified] using v.checked)
  expression w hr hd := expressionHook i hr hd (evidence w hr hd)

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
