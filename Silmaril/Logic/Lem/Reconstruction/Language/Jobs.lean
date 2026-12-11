module

public import Silmaril.Logic.Lem.Reconstruction.Language.Declarations
public import Silmaril.Logic.Lem.Reconstruction.Language.Sized

/-! # Declarations in the source linker's lexical order -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration
variable {g u : Store} {ns : Namespace} {e : Surface.Expr}

/-- Signed definitions must agree with the local promise. Unsigned
definitions may propose a rigid scheme without a principality claim. -/
structure Defines (g : Store) (k : Key) (ns : Namespace) (spec : Option Signature) (sig : Signature) : Prop where
  fresh : g.Vacant k
  variableName : Variable g ns [] (k.getLastD "")
  ordinary : (Qualified.inventory g).specs.lookup k = none
  unsized : (Numeric.Class.specifications g.numeric).lookup k = none
  rigid : sig.params.Nodup
  signed : ∀ a ∈ spec, a = sig

def rhs (sig : Signature) : Demand :=
  {params := sig.params, locals := [], ctx := Fin.elim0, type := sig.result}

def dictionaries {n : Nat} (needs : List (Classes.Requirement n)) : List (String × Ty n) :=
  needs.map fun r => (Classes.Adapter.dictionaryName r, r.goal.dict)

/-- Universals may move to the matrix telescope. The only implicit
locals allowed there are dictionaries of preceding classes. -/
inductive Closure (g : Store) (ns : Namespace) (e : Surface.Expr) :
    (ls : List String) → Domains ls.length → Surface.ExprNode → Prop where
  | written {ls ds src} : MatrixScope ns e.val ls src → ds.params.Nodup → Closure g ns e ls ds src
  | dictionaries {ls ps ctx src} (needs : List (Classes.Requirement ps.length)) :
      MatrixScope ns e.val ls src → ps.Nodup →
      (∀ q ∈ needs, ∃ p, (Qualified.classes g ns).types p = some q.cls) →
      validInputs (Language.dictionaries needs) ls →
      Closure g ns e (inputNames (Language.dictionaries needs) ls) ⟨ps, inputCtx ctx (Language.dictionaries needs)⟩ src

def matrix (ls : List String) (ds : Domains ls.length) : Demand :=
  {params := ds.params, locals := ls, ctx := ds.ctx, type := .bool}

/-- The linker's ordinary obligations and its separately routed size
families keep their different closure rules. -/
inductive JobTyped (t : Surface.Target) : Store → Job → Store → Prop where
  | definition {g k ns spec e sig} : Defines g k ns spec sig → (rhs sig).Judges g ns e.val →
      JobTyped t g (.definition k ns spec e) (g.add [(k, sig.scheme)])
  | claim {g k ns kind e ls ds src} : Closure g ns e ls ds src →
      Shallow.Sized.History.indexed (.claim k ns kind e) = false → (matrix ls ds).Judges g ns src →
      JobTyped t g (.claim k ns kind e) g
  | sized {g k ns kind e} (q : Sized.Schema g ns kind e) : q.Judges → JobTyped t g (.claim k ns kind e) g
  | install {g s d p u} : Installs t g s d p u → JobTyped t g (.install s d p) u

inductive Item (t : Surface.Target) : Store → Job → Store → Type 1 where
  | definition {g k ns spec e sig} : Defines g k ns spec sig → (rhs sig).Term g ns e.val →
      Item t g (.definition k ns spec e) (g.add [(k, sig.scheme)])
  | claim {g k ns kind e ls ds src} : Closure g ns e ls ds src →
      Shallow.Sized.History.indexed (.claim k ns kind e) = false → (matrix ls ds).Term g ns src →
      Item t g (.claim k ns kind e) g
  | sized {g k ns kind e} (q : Sized.Schema g ns kind e) : q.Terms → Item t g (.claim k ns kind e) g
  | install {g s d p u} : Installed t g s d p u → Item t g (.install s d p) u

inductive Checks (t : Surface.Target) : Store → List Job → Store → Prop where
  | nil (g : Store) : Checks t g [] g
  | cons {g u v j js} : JobTyped t g j u → Checks t u js v → Checks t g (j :: js) v

inductive Trace (t : Surface.Target) : Store → List Job → Store → Type 1 where
  | nil (g : Store) : Trace t g [] g
  | cons {g u v j js} : Item t g j u → Trace t u js v → Trace t g (j :: js) v

variable {t : Surface.Target} {js : List Job}

/-- Project the particular incoming and outgoing signatures at an
occurrence, even when two jobs have identical text. -/
def Trace.get {g js u} : Trace t g js u → (i : Fin js.length) → Σ a b, Item t a (js.get i) b
  | .nil _, i => i.elim0
  | .cons x more, i => Fin.cases ⟨_, _, x⟩ more.get i

end Silmaril.Logic.Lem.Reconstruction.Language
