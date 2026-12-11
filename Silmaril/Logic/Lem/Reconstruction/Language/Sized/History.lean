module

public import Silmaril.Logic.Lem.Reconstruction.Language.Sized
public import Silmaril.Logic.Lem.Shallow.Sized.History.Thms

/-! # Grounding source claim families at a lexical cut in a history -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Sized
open Core Elaboration Expression

variable {g : Store} {ns : Namespace} {kind : Surface.ClaimKind} {e : Surface.Expr}
  {w : World} {src : Surface.ExprNode} {m : Shallow.Sized.Matrix ns src}

def Call.project (x : Shallow.Sized.Conditional.Demand w m) (h : Plain g x.key x.callee.profile) : Call g m :=
  ⟨x.path, x.annotation, x.occurs, x.free, x.key, x.resolves, x.plain, x.available.1,
    x.callee.profile, h, x.domain, x.arrow, x.observed, x.written, x.inst⟩

def Known (g : Store) (q : Shallow.Sized.Conditional.Body w ns src) : Prop :=
  ∀ x ∈ q.demands, Plain g x.key x.callee.profile

theorem Known.observed {q : Shallow.Sized.Conditional.Body w ns src} (h : Known g q) :
    Observed g q.matrix q.sig.scheme.ranges := by
  refine ⟨q.demands.attach.map (fun x => Call.project x.val (h _ x.property)), ?_⟩
  simp [Call.constraints, Call.project, List.flatMap_map]
  rfl

def Schema.ofConditional (logical : kind ≠ .assertion) (q : Shallow.Sized.Conditional.Body w ns e.val)
    (h : Known g q) : Schema g ns kind e where
  logical := logical
  closure := q.matrix
  ranges := q.sig.scheme.ranges
  populated := q.inhabited
  justified := .inl h.observed

def Schema.ofFamily (g : Store) (q : Shallow.Sized.Claim w) : Schema g q.scope q.kind q.source :=
  .all q.logical ⟨q.body.params, q.body.locals, q.body.matrix, q.body.closes⟩

variable {t : Surface.Target} {ss : Sources}

/-- Match the source matrix, preceding world and remaining symbol map.
The compilation check compares *each* sentence to its own grounding.
The two constructors cannot match a fixed obligation. -/
inductive Matches (b : Shallow.Sized.History.Linked t ss) (g : Store) :
    {ns : Namespace} → {kind : Surface.ClaimKind} → {e : Surface.Expr} →
    (s : Schema g ns kind e) → {w : World} → Key → Extension w b.world →
    (s.Index → Sentence w.frag) → Shallow.Sized.History.Goal b.world → Prop where
  | family {w : World} (q : Shallow.Sized.Claim w) (i : Extension w b.world)
      (ground : (Schema.ofFamily g q).Index → Sentence w.frag) :
      (∀ ν, ground ν = q.groundAt (b.operations i) ν.val) →
      Matches b g (Schema.ofFamily g q) q.key i ground (.family q i)
  | conditional {w : World} {key : Key} {ns : Namespace} {kind : Surface.ClaimKind} {e : Surface.Expr}
      (logical : kind ≠ .assertion) (q : Shallow.Sized.Conditional.Body w ns e.val)
      (h : Known g q) (i : Extension w b.world) (ground : (Schema.ofConditional logical q h).Index → Sentence w.frag) :
      (∀ ν, ground ν = q.ground (b.operations i) ν) →
      Matches b g (Schema.ofConditional logical q h) key i ground (.conditional key ns kind logical e q i)

end Silmaril.Logic.Lem.Reconstruction.Language.Sized
