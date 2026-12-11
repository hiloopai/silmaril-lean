module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Defs

/-! # Indexing original Lem declarations by their exact layout jobs -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Elaboration

/-- A module boundary is represented by a child block. Every other
declaration retains its physical span, even if it has no job. -/
inductive Route (t : Surface.Target) (s : Scope) : Surface.Decl → List Job → Prop where
  | inactive {d} : active t d.val = false → Route t s d []
  | spec {span n ascii ty} : Route t s ⟨span, .spec n ascii ty⟩ []
  | modules {span a ps} : Route t s ⟨span, .modules a ps⟩ []
  | alias {span x p} : Route t s ⟨span, .moduleAlias x p⟩ []
  | install {d p} : active t d.val = true → adaptable d.val = true → Route t s d [.install s d p]
  | definition {span ts b x e} : selected t ts = true → bindingRhs b = some (x, e) →
      Route t s ⟨span, .value (.plain ts b)⟩ [.definition (s.key x.val) s.visible (s.pending.lookup x.val) e]
  | claim {span k ts x e} : selected t (claimTargets k ts) = true →
      Route t s ⟨span, .claim k ts x e⟩ [.claim (s.key x.val) s.visible k e]

/-- Data version of the existing layout. The checked actions retain the
original declarations and account for the exact slices of the job list.
No name-based alignment or re-elaboration is needed. -/
inductive Block (t : Surface.Target) : Scope → List Surface.Decl → Scope → List Job → Type where
  | done {s} : Layout t s [] s [] → Block t s [] s []
  | step {s u v ds xs ys} (d : Surface.Decl) : Action t s d.val u xs → Route t s d xs →
      Block t u ds v ys → Block t s (d :: ds) v (xs ++ ys)
  | nest {s inner v body ds xs ys} (span : Surface.Span) (name : Surface.Name) :
      name.val ∉ s.modules → Block t (s.enter name.val body) body inner xs →
      Block t (s.leave name.val inner) ds v ys →
      Block t s (⟨span, .moduleDef name body⟩ :: ds) v (xs ++ ys)

variable {t : Surface.Target}

def Block.erase {s ds u jobs} : Block t s ds u jobs → List Surface.Decl
  | .done _ => []
  | .step d _ _ rest => d :: rest.erase
  | .nest span x _ inner rest => ⟨span, .moduleDef x inner.erase⟩ :: rest.erase

def Block.schedule {s ds u jobs} : Block t s ds u jobs → List (Surface.Decl × Job)
  | .done _ => []
  | .step (xs := xs) d _ _ rest => xs.map (d, ·) ++ rest.schedule
  | .nest _ _ _ inner rest => inner.schedule ++ rest.schedule

/-- Compute the demand from the AST alone, without consulting any jobs. -/
def selectedOperands (t : Surface.Target) : List Surface.Decl → List Surface.Expr
  | [] => []
  | ⟨_, .moduleDef _ body⟩ :: ds => selectedOperands t body ++ selectedOperands t ds
  | d :: ds => (if active t d.val then operands d.val else []) ++ selectedOperands t ds
termination_by ds => sizeOf ds

end Silmaril.Logic.Lem.Reconstruction.Whole
