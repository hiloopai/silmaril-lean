module

public import Silmaril.Logic.Lem.Reconstruction.Language.Thms
public import Silmaril.Logic.Lem.Reconstruction.Language.DatatypesMeaning
public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Realization
public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Meaning
public import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Meaning
public import Silmaril.Logic.Lem.Reconstruction.Language.RetentionDefs

/-! # Models and ordered proof obligations of the source judgment -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration
variable {D : TypeModel} {t : Surface.Target} {g u : Store} {s : Scope}
    {d : Surface.Decl} {p : Publication} {q : Plan d}

/-- Interpret input signatures by canonical key and complete scheme.
A missing assignment cannot discharge an input. All other values are
constrained by the rules of their own declarations. -/
structure Basis (D : TypeModel) where
  external : Settings.Interpretation D
  ops : ∀ {n} (δ : TyEnv n), @Extras.Inputs D n δ
  native : Key → (sig : Scheme) → Option (Settings.Value D sig) := fun _ _ => none

def Basis.inputs (I : Basis D) : Inputs D := ⟨I.external.tokens, I.ops⟩

/-- Rigid generation also observes the ordered recursive calls inside
the actual trees. A values-only comparison cannot discharge that rule. -/
def Header.Means (h : Header t g s d p u q) (I : Basis D) (A : Valuation D g) (B : Valuation D u)
    (operands : q.Value (D := D)) (trees : Option (q.Terms g s) := none) : Prop :=
  match h with
  | .input (x := x) sig .. => I.native (s.key x.val) sig.scheme =
      some (B.plain _ ⟨s.key x.val, by simp [Store.known, Store.add]⟩)
  | .types a => a.Means I.inputs B
  | .groups r => r.Means (fun δ => (I.ops δ).patterns) A.plain B.plain A.qualified B.qualified operands
  | .rigidModes _ m _ => trees.elim False fun xs => m.Means xs I.inputs A B operands
  | .rigidCheckers _ m _ => trees.elim False fun xs => m.Means xs I.inputs A B operands
  | .qualified r => r.Means (fun δ => (I.ops δ).patterns) A.qualified B.qualified operands
  | .settings r => r.Means I.external A.plain B.plain A.qualified B.qualified operands

def Installed.Means (x : Installed t g s d p u) (I : Basis D) (A : Valuation D g) (B : Valuation D u) : Prop :=
  A.Retains B ∧ x.header.Means I A B (Plan.denote (fun i ν => (x.terms i ν).val) I.inputs A) (some x.terms)

/-- Recover the assignment laws for exactly the operand trees of
the declaration in the file trace. -/
theorem Installed.rigidModes_iff {ms rs sp ts} (h : Groups.Relations g s ms rs) (m : Groups.Relations.Rigid.Modes h)
    (on : selected t ts = true) (xs : (h.plan (sp := sp) (ts := ts)).Terms g s)
    (I : Basis D) (A : Valuation D g) (B : Valuation D m.publish) :
    (Installed.mk _ (.rigidModes h m on) xs).Means I A B ↔
      A.Retains B ∧ m.Means xs I.inputs A B (Plan.denote (fun i ν => (xs i ν).val) I.inputs A) :=
  Iff.rfl

theorem Installed.rigidCheckers_iff {ms rs sp ts} (h : Groups.Relations g s ms rs) (m : Groups.Relations.Rigid.Checkers h)
    (on : selected t ts = true) (xs : (h.plan (sp := sp) (ts := ts)).Terms g s)
    (I : Basis D) (A : Valuation D g) (B : Valuation D m.publish) :
    (Installed.mk _ (.rigidCheckers h m on) xs).Means I A B ↔
      A.Retains B ∧ m.Means xs I.inputs A B (Plan.denote (fun i ν => (xs i ν).val) I.inputs A) :=
  Iff.rfl

variable {j : Job} {js : List Job}

def Item.Means (x : Item t g j u) (I : Basis D) (A : Valuation D g) (B : Valuation D u) : Prop :=
  match x with
  | .definition (k := k) (sig := sig) _ b =>
      A.Retains B ∧ ∀ δ, B.plain sig.scheme ⟨k, by simp [Store.known, Store.add]⟩ δ =
        Demand.denote b.val I.inputs A δ (fun i => i.elim0)
  | .claim .. | .sized .. => A = B
  | .install h => h.Means I A B

/-- A false assertion is an unsatisfied obligation. It does not change
the definition of a model of the preceding declarations. -/
abbrev Statements := List (Key × Prop)

def Item.statements (x : Item t g j u) (I : Basis D) (A : Valuation D g) : Statements :=
  match x with
  | .claim (k := k) _ _ b => [(k, ∀ δ ρ, Demand.denote b.val I.inputs A δ ρ = true)]
  | .sized (k := k) q bs => [(k, q.Holds bs I.inputs A)]
  | .definition .. | .install .. => []

def Trace.Models (I : Basis D) {g js u} (xs : Language.Trace t g js u)
    (A : Valuation D g) (B : Valuation D u) (ls : Statements) : Prop :=
  match xs with
  | .nil .. => A = B ∧ ls = []
  | .cons h rest => ∃ C more, h.Means I A C ∧ rest.Models I C B more ∧ ls = h.statements I A ++ more

variable {a : Selection} {reg out : Registry} {f : Surface.File} {b : Outline}

def FileTree.Models (x : FileTree a reg g f b u) (I : Basis D) :=
  x.trace.Models I

def ChainTree.Models (I : Basis D) {reg g fs out u} (xs : ChainTree a reg g fs out u)
    (A : Valuation D g) (B : Valuation D u) (ls : Statements) : Prop :=
  match xs with
  | .nil .. => A = B ∧ ls = []
  | .cons x rest => ∃ C first more, x.Models I A C first ∧ rest.Models I C B more ∧ ls = first ++ more

def Development.Models (x : Language.Development a reg g out u) (I : Basis D) :=
  x.files.Models I

end Silmaril.Logic.Lem.Reconstruction.Language
