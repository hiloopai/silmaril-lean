module

public import Silmaril.Logic.Lem.Sugar.Source.Link
public import Silmaril.Logic.Lem.Elaboration.Adapter.Defs

/-! # Rules for higher expressions in the common file linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Adapter
open Core Pattern
open Elaboration (Frame Namespace World Rules Premise)

variable {n : Nat} {F : Fragment} {ps : List String}

/-- Index zero in the linker is the first name in the pattern locals. -/
def locals : (ls : List String) → Ctx n ls.length → Locals n
  | [], _ => []
  | x :: xs, Γ => (x, Γ 0) :: locals xs (fun i => Γ i.succ)

abbrev Context (n : Nat) := Σ d, Ctx n d

def context (l : Locals n) : Context n := ⟨l.length, l.ctx⟩

/-- A child must appear with its exact syntax, ordered names, types and
intrinsic term in the premise list supplied to Lowers.step. -/
def Used (cs : List (Premise F ps)) : Source.Child F ps.length :=
  fun l src a t => ∃ (Γ : Ctx ps.length (l.map Prod.fst).length) (u : Term F Γ a),
    HEq Γ l.ctx ∧ HEq u t ∧ ⟨l.map Prod.fst, Γ, src.val, a, u⟩ ∈ cs

def Valid (w : World) (ns : Namespace) (ps : List String) (cs : List (Premise w.frag ps)) : Prop :=
  ∀ c ∈ cs, Elaboration.Lowers w ns ps c.locals c.ctx c.node c.type c.term.erase

/-- A combined policy can require further evidence for constructor views,
such as a model inclusion and agreement of nominal pattern observations. -/
abbrev ViewLaws := (f : Frame) → @Observations f.types → Type

/-- The seed or another certified library supplies the interpretation laws.
No global name or scheme alone certifies an implementation. -/
structure Kit (f : Frame) (views : ViewLaws) where
  observations : @Observations f.types := inferInstance
  views? : Option (views f observations) := none
  data : @Includes f.types _ _ f.runtime (@Data.model f.types)
  lists : @Includes f.types _ _ f.runtime (@Lists.model f.types)
  primitives : @Includes f.types _ _ f.runtime (@Primitives.model f.types)
  sets : @Sets.Codec f.types _ f.runtime
  full? : Option (@Full f.types _ f.runtime) := none
  arbitrary? : Option (f.frag.Const arbitraryScheme) := none

/-- Check `t 'a` in the module itself, using the same rigid variable and
declaration-time alias expansion as an ordinary signature. -/
abbrev unaryT := Elaboration.Shape.unaryT

abbrev MonadType (md : Namespace) :=
  {t : Ty 1 // Elaboration.TypeIn md ["a"] unaryT.val t}

def monadType (md : Namespace) : Option (MonadType md) :=
  (Elaboration.lowerTypeIn md ["a"] 2 unaryT).toOption

def defaultResolver {views : ViewLaws} (f : Frame) (ns : Namespace) (ps : List String) (k : Kit f views) :
    @Resolver f.types k.observations _ f.runtime ps.length :=
  letI := f.types
  letI := k.observations
  { data := k.data, primitives := k.primitives
    annotation? := fun ty => (Elaboration.lowerTypeIn ns ps 256 ty).toOption.map Subtype.val
    head? := fun p => (ns.constructorAt (Elaboration.components p)).map fun _ =>
      ⟨0, fun _ => none⟩ }

/-- Optional lexical splitting and selector types for inference. These
callbacks cannot authorize a source expression or install a symbol. -/
structure RecordHints where
  project? : Namespace → List String → Surface.ExprNode → Option Surface.ExprNode
  field? : Namespace → Surface.Path → Option Scheme

/-- These choices are fixed before a development is checked. The default
resolver rejects constructors for which it has no inverse view. -/
structure Profile where
  monadType? : (md : Namespace) → Option (MonadType md) := monadType
  views : ViewLaws := fun _ _ => Empty
  resolver : (f : Frame) → Namespace → (ps : List String) → (k : Kit f views) →
    @Resolver f.types k.observations _ f.runtime ps.length := defaultResolver
  hints : Namespace → (ps : List String) → Surface.Expr → Source.Hints ps.length :=
    fun _ _ _ _ => none
  records? : Option RecordHints := none

/-- Select operations by their real, possibly re-exported, identities. -/
def Profile.resolveMonad (p : Profile) (f : Frame) (ns : Namespace) (path : Surface.Path) :
    Option (Source.MonadInfo f.frag) := do
  let md := (← ns.moduleAt (Elaboration.components path)).val
  let t ← p.monadType? md
  let ret ← f.lookup (← md.values.lookup "return")
  let bind ← f.lookup (← md.values.lookup "bind")
  Source.monadInfo t.val ret bind

/-- Source requirements for the qualified module in a do block. -/
def Exports (f : Frame) (ns : Namespace) (path : Surface.Path)
    (m : Source.MonadInfo f.frag) : Prop :=
  ∃ md r b, ns.ContainsModule (Elaboration.components path) md ∧
    Elaboration.TypeIn md ["a"] unaryT.val m.t ∧
    md.values.lookup "return" = some r ∧ f.lookup r = some ⟨_, m.ret⟩ ∧
    md.values.lookup "bind" = some b ∧ f.lookup b = some ⟨_, m.bind⟩

def Profile.config (p : Profile) (f : Frame) (ns : Namespace) (ps : List String) (k : Kit f p.views) :
    @Source.Config f.types k.observations _ f.runtime ps.length :=
  letI := f.types
  letI := k.observations
  { ns, patterns := p.resolver f ns ps k, lists := k.lists, full? := k.full?
    sets := .nominal k.sets
    monad? := p.resolveMonad f ns, arbitrary? := k.arbitrary? }

/-- These forms have no competing rule in the ordinary linker. -/
def extensionOnly : Surface.ExprNode → Bool
  | .set _ | .quant .. | .comprehension .. | .doBlock .. => true
  | _ => false

/-- Ordinary Boolean calls keep their actual linked definitions. -/
def handles : Surface.ExprNode → Bool
  | .list _ => true
  | e => extensionOnly e

def Step (p : Profile) (f : Frame) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (src : Surface.ExprNode) (a : Ty ps.length)
    (t : Term f.frag Γ a) (cs : List (Premise f.frag ps)) : Prop :=
  letI := f.types
  handles src = true ∧ ∃ k : Kit f p.views,
    letI := k.observations
    ∃ e : Expr f.runtime (locals ls Γ) a,
    Source.From (p.config f ns ps k) (Used cs) (locals ls Γ) src e ∧
    HEq t (e.lower (p.config f ns ps k).library)

def rules (target : Surface.Target) (p : Profile := {}) : Rules where
  target
  builtins := Sets.head :: Elaboration.scalarTypes
  step := Step p

/-- Inversion under a combined policy needs the converse of inclusion
on the four extension-only forms. No other expressions are restricted. -/
def Governed (p : Profile) (r : Rules) : Prop :=
  ∀ f ns ps ls Γ node, extensionOnly node = true → ∀ a t,
    ¬r.expression f ns ps ls Γ node a t ∧
    (∀ cs, r.step f ns ps ls Γ node a t cs → Step p f ns ps ls Γ node a t cs)

/-- The term carries both the one-step syntax rule and derivations of every
premise in the actual preceding world. -/
abbrev Checked (p : Profile) (w : World) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (src : Surface.ExprNode) :=
  Σ a, {t : Term w.frag Γ a // ∃ cs, Step p w.frame ns ps ls Γ src a t cs ∧ Valid w ns ps cs}

/-- The source judgment is indexed by the actual premises. Its value
is specified without mentioning the adapter algorithm or its expansion. -/
def Meaning (p : Profile) (f : Frame) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (src : Surface.ExprNode) (a : Ty ps.length)
    (t : Term f.frag Γ a) (cs : List (Premise f.frag ps)) : Prop :=
  letI := f.types
  ∃ k : Kit f p.views,
    letI := k.observations
    ∃ e : Expr f.runtime (locals ls Γ) a,
      Source.From (p.config f ns ps k) (Used cs) (locals ls Γ) src e ∧
      ∀ (δ : TyEnv ps.length) (ρ : Env δ Γ), ∃ σ : Env δ (locals ls Γ).ctx,
        HEq σ ρ ∧ ∀ v, t.eval f.runtime δ ρ = v ↔ e.Denotes δ σ v

/-- A lowering of a new form points back to one particular declaration-time
world. Even the premises have lowering derivations in the final world. -/
def Origin (p : Profile) (v : World) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (src : Surface.ExprNode) (a : Ty ps.length)
    (code : Linked v.frag ps.length ls.length) : Prop :=
  ∃ (w : World) (f : Elaboration.Extension w v) (t : Term w.frag Γ a) (cs : List (Premise w.frag ps)),
    code = (t.map f.hom).erase ∧ Meaning p w.frame ns ps ls Γ src a t cs ∧
    ∀ c ∈ cs, Elaboration.Lowers v ns ps c.locals c.ctx c.node c.type (c.term.map f.hom).erase

open Core.ToHOL in
/-- The same source relation gives the entire graph both at the destination
runtime and in its induced sorted HOL model. -/
def Transported (p : Profile) {w v : World} (f : Elaboration.Extension w v)
    (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (src : Surface.ExprNode) (a : Ty ps.length) (t : Term w.frag Γ a)
    (cs : List (Premise w.frag ps)) : Prop :=
  letI := w.types
  let N := v.runtimeAt f.types_eq
  let moved := t.map f.hom
  ∃ k : Kit w.frame p.views,
    letI := k.observations
    ∃ e : @Expr w.frame.types k.observations _ _ w.frame.runtime (locals ls Γ) a,
      Source.From (p.config w.frame ns ps k) (Used cs) (locals ls Γ) src e ∧
      ∀ (δ : TyEnv ps.length) (ρ : Env δ Γ), ∃ σ : Env δ (locals ls Γ).ctx,
        HEq σ ρ ∧ (∀ y, moved.eval N δ ρ = y ↔ e.Denotes δ σ y) ∧
        ∀ free z,
          @HOL.Eval _ _ (families v.frag δ) (primitives N δ) _ (ctx v.frag Γ) free (env v.frag δ ρ)
            (term moved.erase) (ty v.frag a) z ↔
              ∃ y, e.Denotes δ σ y ∧ z = encode v.frag δ a y

end Silmaril.Logic.Lem.Sugar.Adapter
