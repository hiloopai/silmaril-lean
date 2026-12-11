module

public import Silmaril.Logic.Lem.Reconstruction.Language.Transport
public import Silmaril.Logic.Lem.Reconstruction.Language.Extras
public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Thms

/-! # A fixed source judgment for open Lem terms and declaration operands -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration Expression

/-- These alternatives are available recursively. The caller supplies
signatures and lexical scope, never an extension rule. -/
def forms (g : Store) (ns : Namespace) (ps : List String)
    (sizes : List (String × Nat)) (foreign : Bool) : Forms ps :=
  Forms.sum (Patterns.Form ns ps sizes g.values g.ordinary)
    (Forms.sum (Extras.Form g ns ps sizes foreign) (Qualified.Form g ns ps sizes))

def Demand.forms (c : Demand) (g : Store) (ns : Namespace) :=
  Language.forms g ns c.params c.sizes c.foreign

def Demand.Typed (c : Demand) (g : Store) (ns : Namespace) (e : Surface.ExprNode) : Prop :=
  Expression.Typed g.known ns c.params (c.forms g ns) c.locals c.ctx e c.type

abbrev Demand.Tree (c : Demand) (g : Store) (ns : Namespace) (e : Surface.ExprNode) :=
  Expression.Tree g.lookup ns c.params (c.forms g ns) c.locals c.ctx e c.type

variable {c : Demand} {g : Store} {ns : Namespace} {e : Surface.ExprNode} {d : Surface.Decl}

theorem Demand.typed_iff : c.Typed g ns e ↔ Nonempty (c.Tree g ns e) := Store.typed_iff

def Plan.Typed (p : Plan d) (g : Store) (s : Scope) : Prop :=
  ∀ i ν, ((p i).context ν).Typed g s.visible ((Whole.operands d.val).get i).val

abbrev Plan.Trees (p : Plan d) (g : Store) (s : Scope) :=
  ∀ i ν, ((p i).context ν).Tree g s.visible ((Whole.operands d.val).get i).val

theorem Plan.typed_iff {p : Plan d} {s : Scope} : p.Typed g s ↔ Nonempty (p.Trees g s) :=
  ⟨fun h => ⟨fun i ν => Classical.choice (Demand.typed_iff.mp (h i ν))⟩,
   fun ⟨t⟩ i ν => Demand.typed_iff.mpr ⟨t i ν⟩⟩

/-- Primitive observations are shared by expressions, patterns and
declaration equations. The valuation of named symbols is separate. -/
structure Inputs (D : TypeModel) where
  tokens : TokenEnv D
  ops : ∀ {n} (δ : TyEnv n), @Extras.Inputs D n δ

structure Valuation (D : TypeModel) (g : Store) where
  plain : @Model D g.frag
  qualified : @Model D (Qualified.fragment g)

variable {D : TypeModel} {w v : World}

noncomputable def Inputs.handler {ps sizes foreign} (I : Inputs D) (A : Valuation D g) (δ : TyEnv ps.length) :
    Handler (forms g ns ps sizes foreign) (Site.Value δ) :=
  Handler.sum (Patterns.meaning (I.ops δ).patterns)
    (Handler.sum (Extras.meaning A.plain I.tokens (I.ops δ)) (Qualified.meaning A.qualified δ))

noncomputable def Demand.denote (t : c.Tree g ns e) (I : Inputs D) (A : Valuation D g) :
    c.Value (D := D) :=
  fun δ => t.denote A.plain δ (I.handler A δ)

noncomputable def Plan.denote {p : Plan d} {s : Scope} (ts : p.Trees g s) (I : Inputs D)
    (A : Valuation D g) : p.Value (D := D) :=
  fun i ν => Demand.denote (ts i ν) I A

structure Symbols (g : Store) (w : World) where
  plain : Hom g.frag w.frag
  found : g.lookup.Preserves w.lookup plain
  qualified : Hom (Qualified.fragment g) w.frag
  fits : Qualified.Fits w qualified

def Symbols.after (f : Symbols g w) (i : Extension w v) : Symbols g v :=
  ⟨f.plain.comp i.hom, preserves_after f.found i, f.qualified.comp i.hom, f.fits.after i⟩

def Symbols.read (f : Symbols g w) (M : @Model D w.frag) : Valuation D g :=
  ⟨M.reduct f.plain, M.reduct f.qualified⟩

theorem Symbols.read_after (f : Symbols g w) (i : Extension w v) (M : @Model D v.frag) :
    (f.after i).read M = f.read (M.reduct i.hom) := rfl

/-- Only the selected extension steps need implementations. The right
hand side uses the original tree and the fixed source operations. -/
theorem Demand.preserves (t : c.Tree g ns e) (f : Symbols g w) (i : Extension w v)
    (I : Inputs D) (M : @Model D v.frag) (δ : TyEnv c.params.length) (ρ : Env δ c.ctx)
    {code : Handler (c.forms g ns) (Site.Code w.frag)} {ok : Condition (c.forms g ns) w.frag}
    (data : (M.reduct i.hom).reduct w.data = Data.model)
    (lists : (M.reduct i.hom).reduct w.lists = Lists.model)
    (steps : (t.linkSymbols f.found).Meets code ok)
    (law : Realizes (M.reduct i.hom) δ code ok (I.handler ((f.after i).read M) δ)) :
    (((t.linkSymbols f.found).emit code).map i.hom).eval M δ ρ =
      Demand.denote t I ((f.after i).read M) δ ρ :=
  ((t.linkSymbols f.found).linked_eval i M δ _ data lists law steps ρ).trans
    (congrFun (link_denote f.found t _ δ _) ρ)

end Silmaril.Logic.Lem.Reconstruction.Language
