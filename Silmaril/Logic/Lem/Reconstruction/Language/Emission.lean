module

public import Silmaril.Logic.Lem.Reconstruction.Language.Scopes

/-! # Local implementations of the forms used in a chosen source derivation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration Expression
variable {w v : World} {g : Store} {ns : Namespace} {ps : List String}
    {D : TypeModel} {c : Demand} {e : Surface.ExprNode}

/-- Decorate only the extension steps used by the source derivation.
The source rule already fixes the parent and all typed children. -/
structure Step (w : World) (X : Forms ps) (q : Site ps) {n : Nat} (qs : Fin n → Site ps) where
  source : X q qs
  build : (∀ i, (qs i).Code w.frag) → q.Code w.frag

def Step.forget {X : Forms ps} : Forms.Map (Step w X) X := fun op => op.source

/-- A common vocabulary for a Whole history with different lexical
stores. Each occurrence travels with its own verified symbol map. -/
structure Packet (w : World) (ns : Namespace) (ps : List String) (q : Site ps)
    {n : Nat} (qs : Fin n → Site ps) where
  store : Store
  symbols : Symbols store w
  sizes : List (String × Nat)
  foreign : Bool
  step : Step w (forms store ns ps sizes foreign) q qs

def Packet.pack (f : Symbols g w) : Forms.Map (Step w (c.forms g ns)) (Packet w ns c.params) :=
  fun op => ⟨g, f, c.sizes, c.foreign, op⟩

def Packet.emit : Handler (Packet w ns ps) (Site.Code w.frag) := fun op => op.step.build

noncomputable def Packet.meaning (I : Inputs D) (M : @Model D w.frag) (δ : TyEnv ps.length) :
    Handler (Packet w ns ps) (Site.Value δ) :=
  fun op => I.handler (op.symbols.read M) δ op.step.source

def Packet.agrees (I : Inputs D) (M : @Model D w.frag) : Condition (Packet w ns ps) w.frag :=
  fun op children => ∀ δ,
    (op.step.build children).eval M δ = Packet.meaning I M δ op (fun i => (children i).eval M δ)

def Packet.permitted : Condition (Packet w ns ps) w.frag := fun {q _ qs} op children =>
  (∀ i, (qs i).Lowered w ns (children i)) → q.Lowered w ns (op.step.build children)

/-- Forgetting implementations must give back the exact same source
tree, including hidden instances, pattern readings and class evidence. -/
structure Emission (t : c.Term g ns e) (f : Symbols g w) where
  decorated : Tree g.lookup ns c.params (Step w (c.forms g ns)) c.locals c.ctx e c.type
  original : decorated.mapForms Step.forget = t.val

namespace Emission
variable {t : c.Term g ns e} {f : Symbols g w} (a : Emission t f)

def tree : Tree w.lookup ns c.params (Packet w ns c.params) c.locals c.ctx e c.type :=
  (a.decorated.linkSymbols f.found).mapForms (Packet.pack f)

def code : Term w.frag c.ctx c.type := a.tree.emit Packet.emit

def Permitted : Prop := a.tree.Meets Packet.emit Packet.permitted

theorem lowers (ok : a.Permitted) : Lowers w ns c.params c.locals c.ctx e c.type a.code.erase :=
  a.tree.lowers (fun _ _ h sub => h sub) ok

def Realized (I : Inputs D) (M : @Model D w.frag) : Prop :=
  M.reduct w.data = Data.model ∧ M.reduct w.lists = Lists.model ∧
    a.tree.Meets Packet.emit (Packet.agrees I M)

theorem denote (I : Inputs D) (M : @Model D w.frag) (δ : TyEnv c.params.length) :
    a.tree.denote M δ (Packet.meaning I M δ) = Demand.denote t.val I (f.read M) δ := by
  unfold tree Demand.denote
  rw [Tree.denote_mapForms, link_denote, ← a.original]
  exact (a.decorated.denote_mapForms (f.read M).plain δ Step.forget (I.handler (f.read M) δ)).symm

theorem eval {I : Inputs D} {M : @Model D w.frag} (h : a.Realized I M) (δ : TyEnv c.params.length) :
    a.code.eval M δ = Demand.denote t.val I (f.read M) δ :=
  (a.tree.eval_emit h.1 h.2.1 (fun _ _ law => law δ) h.2.2).trans (a.denote I M δ)

theorem eval_after {I : Inputs D} (i : Extension w v) (M : @Model D v.frag)
    (h : a.Realized I (M.reduct i.hom)) (δ : TyEnv c.params.length) (ρ : Env δ c.ctx) :
    (a.code.map i.hom).eval M δ ρ = Demand.denote t.val I ((f.after i).read M) δ ρ :=
  (Term.eval_map _ _ _ _ _).trans (congrFun (a.eval h δ) ρ)

end Emission

namespace Plan
variable {s : Scope} {d : Surface.Decl} {p : Plan d}

abbrev Emissions (xs : p.Terms g s) (f : Symbols g w) :=
  ∀ i ν, Emission (xs i ν) f

variable {xs : p.Terms g s} {f : Symbols g w}

def values (bs : Emissions xs f) (M : @Model D w.frag) : p.Value (D := D) :=
  fun i ν δ => (bs i ν).code.eval M δ

theorem values_eq (bs : Emissions xs f) {I : Inputs D} {M : @Model D w.frag}
    (h : ∀ i ν, (bs i ν).Realized I M) :
    values bs M = denote (fun i ν => (xs i ν).val) I (f.read M) :=
  funext fun i => funext fun ν => funext fun δ => (bs i ν).eval (h i ν) δ

end Plan
end Silmaril.Logic.Lem.Reconstruction.Language
