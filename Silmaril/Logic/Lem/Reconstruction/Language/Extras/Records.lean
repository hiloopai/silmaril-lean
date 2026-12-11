module

public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Paths
public import Silmaril.Logic.Lem.Reconstruction.Expression.Profiles
public import Silmaril.Logic.Lem.Reconstruction.Language.Pattern

/-! # Source record layouts, selections and updates -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Extras
open Core Elaboration Expression

variable {n : Nat} {ns : Namespace} {ps ls : List String}

open Patterns (Selector)

/-- The complete list of fields comes from one preceding declaration.
Each selector is checked in that module against the same parent. -/
structure RecordLayout (ns : Namespace) (a : Ty n) where
  head : TypeCtor
  nominal : ∃ sizes args, a = .named head sizes args
  fields : List (Surface.Name × Surface.Ty)
  types : Fin fields.length → Ty n
  distinct : (fields.map (·.1.val)).Nodup
  declared : ∃ path m ds d, ns.ContainsModule path m ∧
    (head.modulePath ++ [head.name], Surface.DeclNode.types ds) ∈ m.symbols.sources ∧
    d ∈ ds ∧ d.name.val = head.name ∧ d.body = .record fields ∧
    ∀ j, Selector m ⟨(fields.get j).1, []⟩ (head.modulePath ++ [(fields.get j).1.val]) a (types j)

def RecordLayout.key {a : Ty n} (r : RecordLayout ns a) (j : Fin r.fields.length) : Key :=
  r.head.modulePath ++ [(r.fields.get j).1.val]

abbrev Fields := List (Surface.Path × Surface.Expr)

/-- Written positions map injectively to declaration slots. Introduction
requires surjectivity too. An update can retain unmentioned slots. -/
structure Supplied {a : Ty n} (r : RecordLayout ns a) (fs : Fields) where
  slot : Fin fs.length → Fin r.fields.length
  visible : ∀ i, Selector ns (fs.get i).1 (r.key (slot i)) a (r.types (slot i))
  unique : Function.Injective slot
  nonempty : fs ≠ []

def Supplied.sites {a : Ty ps.length} {r : RecordLayout ns a} {fs : Fields}
    (x : Supplied r fs) (ls : List String) (Γ : Ctx ps.length ls.length)
    (i : Fin fs.length) : Site ps :=
  ⟨ls, Γ, (fs.get i).2.val, r.types (x.slot i)⟩

inductive Records (ns : Namespace) (ps : List String) : Forms ps where
  | split {ls Γ e e' a} : Datatype.Adapter.Projects ns ls e e' →
      Records ns ps ⟨ls, Γ, e, a⟩ (fun _ : Fin 1 => ⟨ls, Γ, e', a⟩)
  | get {ls Γ e p k a b} : Datatype.Adapter.Projects.Terminal ns ls (.field e p) →
      Selector ns p k a b →
      Records ns ps ⟨ls, Γ, .field e p, b⟩ (fun _ : Fin 1 => ⟨ls, Γ, e.val, a⟩)
  | make {ls Γ fs a} (r : RecordLayout ns a) (x : Supplied r fs) :
      Function.Surjective x.slot → Records ns ps ⟨ls, Γ, .record none fs, a⟩ (x.sites ls Γ)
  | update {ls Γ e fs a} (r : RecordLayout ns a) (x : Supplied r fs) :
      Records ns ps ⟨ls, Γ, .record (some e) fs, a⟩ (Fin.cons ⟨ls, Γ, e.val, a⟩ (x.sites ls Γ))

variable {D : TypeModel} {δ : TyEnv n}

abbrev Selectors (δ : TyEnv n) := (k : Key) → (a b : Ty n) → Val δ a → Val δ b
abbrev RecordLayout.Values {a : Ty n} (r : RecordLayout ns a) (δ : TyEnv n) :=
  (j : Fin r.fields.length) → Val δ (r.types j)

def RecordLayout.read {a : Ty n} (r : RecordLayout ns a) (get : Selectors (D := D) δ) (v : Val δ a) :
    r.Values (D := D) δ := fun j => get (r.key j) a (r.types j) v

abbrev Constructors (δ : TyEnv n) :=
  ∀ {ns a} (r : RecordLayout ns a), r.Values (D := D) δ → Val δ a

/-- Required only at layouts used in a semantic argument. -/
structure RecordLayout.Laws {a : Ty n} (r : RecordLayout ns a)
    (get : Selectors (D := D) δ) (make : Constructors (D := D) δ) : Prop where
  fields : ∀ xs, r.read get (make r xs) = xs
  eta : ∀ v, make r (r.read get v) = v

namespace Supplied
variable {fs : Fields} {a : Ty n} {r : RecordLayout ns a} (x : Supplied r fs)

abbrev Values (δ : TyEnv n) := (i : Fin fs.length) → Val δ (r.types (x.slot i))

noncomputable def entry (xs : x.Values (D := D) δ) {j} (h : ∃ i, x.slot i = j) : Val δ (r.types j) :=
  h.choose_spec ▸ xs h.choose

noncomputable def replace (xs : x.Values (D := D) δ) (old : r.Values (D := D) δ) : r.Values (D := D) δ := fun j =>
  if h : ∃ i, x.slot i = j then x.entry xs h else old j

end Supplied

noncomputable def Records.meaning {δ : TyEnv ps.length} (get : Selectors (D := D) δ) (make : Constructors (D := D) δ) :
    Handler (Records ns ps) (Site.Value δ)
  | _, _, _, .split _, cs, ρ => cs 0 ρ
  | _, _, _, .get (k := k) (a := a) (b := b) _ _, cs, ρ => get k a b (cs 0 ρ)
  | _, _, _, .make r x all, cs, ρ => make r (fun j => x.entry (fun i => cs i ρ) (all j))
  | _, _, _, .update r x, cs, ρ => make r (x.replace (fun i => cs i.succ ρ) (r.read get (cs 0 ρ)))

end Silmaril.Logic.Lem.Reconstruction.Language.Extras
