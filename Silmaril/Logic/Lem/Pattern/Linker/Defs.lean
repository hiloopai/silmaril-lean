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

def declaration (P : Profile) (f : Frame) (s : Scope) (d : Surface.Decl) (p : Publication)
    (v : Frame) (c : Premise f.frag []) : Prop :=
  ∃ (lib : Imports f) (h : P.Evidence f) (src : Surface.Pattern) (rhs : Surface.Expr),
    lhs? s.visible d.val = some (src, rhs) ∧
      Destructures (P.resolver h lib s.visible []) s src rhs p v c

def rulesWith (P : Profile) (target : Surface.Target) (D : TypeModel) : Rules where
  target := target
  basis := Basis.on (@Primitives.model D)
  reserved := reserved
  step := step P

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
  if reserved ns e.val then some <| do
    let lib := imports i hr hd
    let ⟨l, s⟩ := locals ls Γ
    let v ← checkNode (P.resolver h lib ns ps) go l e.span hint e.val
    let t := s.outward v.term
    have rule : step P w.frame ns ps ls Γ e.val v.type t v.children :=
      ⟨lib, h, l, s, (s.in_out v.term).symm ▸ v.denotes⟩
    let ok := i.rules.2.2.2 _ _ _ _ _ _ _ _ _ rule
    return ⟨v.type, Checked.adaptStep t v.children hr ok v.checked⟩
  else none

def hooksWith (i : Component (rulesWith P target D) r D)
    (evidence : (w : World) → w.rules = some r → w.types = D → P.Evidence w.frame) :
    Hooks (some r) D where
  expression w hr hd := expressionHook i hr hd (evidence w hr hd)

def adapter (target : Surface.Target) (D : TypeModel) : Adapter (rules target D) D :=
  fun _ i => hooksWith i (fun _ _ _ => ())

end Silmaril.Logic.Lem.Pattern.Linker
