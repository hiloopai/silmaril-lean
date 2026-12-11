module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Observations

/-! # Local operation laws in a candidate lexical model -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models
open Core Elaboration
variable {ps : List String} {F : Fragment} {A D : TypeModel}

/-- Present a term table on the same carriers. -/
def onTypes (h : A = D) (M : @Model A F) : @Model D F := h ▸ M

/-- Only the typed instances occurring here must have the indicated values. -/
def slots {n d : Nat} {Γ : Ctx n d} {a : Ty n} (M N : @Model D F) (t : Term F Γ a) : Prop :=
  ∀ r ∈ ToHOL.refs t, ∀ δ, r.eval M δ = r.eval N δ

/-- Pattern and sugar witnesses were checked at R. A renaming can represent
changed inputs there. It must commute syntactically with this one step and
the renamed inputs must pass the original side condition, including let hits. -/
def recheck {X : Forms ps} (R M : @Model D F) (c : Handler X (Site.Code F)) (ok : Condition X F) :
    Condition X F := fun op xs =>
  ∃ f : Hom F F, slots M (R.reduct f) (c op xs) ∧ (∀ i, slots M (R.reduct f) (xs i)) ∧
    (c op xs).map f = c op (fun i => (xs i).map f) ∧ ok op (fun i => (xs i).map f)

variable {w : World} {t : Surface.Target} {ns : Namespace}

/-- The preferred expansion at this occurrence. Beta reduction needs no law. -/
def inlineLaw (M : @Model D w.frag) : Condition (Inline.Form w t ns ps) w.frag
  | _, _, _, .ref b .., _ => M _ b.sym = b.term.value M
  | _, _, _, .app .., _ => True

variable (p : Standard.Prepared t) {r : Rules} (inc : Component p.rules r p.types)
    (s : Mixed.WorldAt r p.types) (ns : Namespace)
    (h : s.world.types = D) (M : @Model D s.world.frag)

/-- Ordinary names, dictionary evidence and inline references vary with M.
Pattern views and sugar use the source operations of their lexical witnesses. -/
noncomputable def meaning (δ : TyEnv ps.length) :
    Handler (Under.forms p inc s ps ns) (@Site.Value ps D δ) :=
  let e := h.symm.trans (Under.scalarTypes p s)
  let i := Mixed.standardWith p inc s
  let view := Mixed.resolver i ps ns
  Handler.sum
    (Handler.sum
      (Handler.sum (Classes.Reconstruction.meaning M δ) (Classes.Reconstruction.Indexed.meaning M δ))
      (Mixed.onTypes e.symm (Literals.meaning (onTypes e M) δ)))
    (Handler.sum
      (Handler.sum (Inline.meaning M δ)
        (Handler.sum (Handler.sum (Pattern.Source.meaningAt view h δ) (Pattern.Source.Guard.Unary.meaningAt view h δ))
          (Mixed.onTypes (i.vectors.types.symm.trans h) (Numeric.Source.Meaning.Vectors.value p.types δ))))
      (Handler.sum (Mixed.onTypes h (Datatype.Source.Expression.meaning
        (Datatype.Source.Expression.carriers (Under.datatypes p inc s)) δ))
        (Sugar.Source.Meaning.valueAt (Under.config p inc s ps ns) h δ)))

/-- A condition for Tree.Meets. No equation is requested for an unvisited form. -/
def laws : Condition (Under.forms p inc s ps ns) s.world.frag := fun op xs =>
  let i := Mixed.standardWith p inc s
  let dt := Under.datatypes p inc s
  match op with
  | .inl (.inl _) => Under.ready p inc s ps ns op xs
  | .inl (.inr _) =>
    letI := Library.Scalar.types p.types
    (onTypes (h.symm.trans (Under.scalarTypes p s)) M).reduct (Literals.embed (Under.scalars p inc s)) =
      Library.Scalar.model p.types
  | .inr (.inl (.inl name)) => inlineLaw M name xs
  | .inr (.inl (.inr (.inr _))) =>
    letI := Numeric.Vector.types p.types
    (onTypes (h.symm.trans i.vectors.types) M).reduct (Mixed.embed i) = Numeric.Vector.model p.types
  | .inr (.inr (.inl recd)) =>
    Datatype.Source.Expression.aligned dt (Datatype.Source.Expression.carriers dt) (onTypes h.symm M) recd xs
  | .inr (.inl (.inr (.inl pat))) =>
    letI := s.world.types
    let obs := i.patterns.observations i.views
    let N := onTypes h.symm M
    (match pat with
     | .inl a => arms (O := obs) N a
     | .inr u => unary ns N u) ∧
    recheck (s.world.runtimeAt h) M (Under.code p inc s ps ns) (Under.ready p inc s ps ns) op xs
  | .inr (.inr (.inr sug)) =>
    sugar (D := s.world.types) (O := (Under.kit p inc s).observations) (onTypes h.symm M) sug ∧
    recheck (s.world.runtimeAt h) M (Under.code p inc s ps ns) (Under.ready p inc s ps ns) op xs

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models
