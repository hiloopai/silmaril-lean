module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Lowering
public import Silmaril.Logic.Lem.Sugar.Adapter.Thms

/-! # Typed holes in original displays, comprehensions, quantifiers and do blocks -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning
open Core Pattern Reconstruction.Expression

variable {ps : List String} {n : Nat}
  {T : TypeModel} [O : @Observations T] {F : Fragment} {M : Model F}

/-- The linker indexes by the length of the names, the pattern library by
the length of the typed locals. No slot is renamed or dropped. -/
def input (l : Locals ps.length) (e : Surface.Expr) (a : Ty ps.length) : Site ps :=
  ⟨l.map Prod.fst, cast (congrArg (Ctx ps.length) (List.length_map ..).symm) l.ctx, e.val, a⟩

def SiteContext (q : Site ps) : Adapter.Context ps.length := ⟨_, q.ctx⟩

theorem input_context (l : Locals ps.length) (e : Surface.Expr) (a : Ty ps.length) :
    SiteContext (input l e a) = Adapter.context l :=
  Sigma.ext (List.length_map ..) (cast_heq _ _)

variable (qs : Fin n → Site ps)

/-- Select a child by its exact node, ordered names, context and type.
The enclosing form retains the physical span of the occurrence. -/
structure Use (l : Locals ps.length) (e : Surface.Expr) (a : Ty ps.length) where
  index : Fin n
  same : qs index = input l e a

inductive Items (l : Locals ps.length) (a : Ty ps.length) : List Surface.Expr → Type where
  | nil : Items l a []
  | cons {e es} : Use qs l e a → Items l a es → Items l a (e :: es)

variable (R : Config M ps.length)

abbrev Resolved {a : Ty ps.length} (l : Locals ps.length) (s : Surface.Pattern) (p : Pat M a) :=
  ∃ h, R.patterns.resolve l s a = .ok ⟨p, h⟩

/-- Restricted inputs are always in the preceding scope. An inline IN
display can be traversed without a full-domain quantifier or equality. -/
inductive Restriction (l : Locals ps.length) : Binder → {a : Ty ps.length} → Pat M a → Type where
  | name {x a} : LogicAt M a → Restriction l (.name x) (a := a) (.bind x.val)
  | list {s e a p} : Use qs l e (.list a) → Resolved R l s p → Restriction l (.list s e) (a := a) p
  | set {s e a p} : LogicAt M a → Use qs l e (R.sets.type a) → Resolved R l s p →
      Restriction l (.set s e) (a := a) p
  | finite {s e a p es} : SetDisplay R a es e → Items qs l a es → Resolved R l s p →
      Restriction l (.set s e) (a := a) p

inductive Binders : Locals ps.length → List String → List Binder → {b : Ty ps.length} → Query b → Type where
  | test {l seen u e} : Use qs l e .bool → Binders l seen [] (.quant u e)
  | list {l seen e g b} : Use qs l e b → Use qs l g .bool → Binders l seen [] (.list b e g)
  | set {l seen e g b} : EqualityAt M b → Use qs l e b → Use qs l g .bool → Binders l seen [] (.set b e g)
  | quant {l seen s bs a p u e} : Restriction qs R l s (a := a) p → (introduced p seen).Nodup →
      Binders (p.scope l) (introduced p seen) bs (.quant u e) → Binders l seen (s :: bs) (.quant u e)
  | collect {l seen s xs bs a p b e g} : Use qs l xs (.list a) → Resolved R l s (a := a) p →
      (introduced p seen).Nodup → Binders (p.scope l) (introduced p seen) bs (.list b e g) →
      Binders l seen (.list s xs :: bs) (.list b e g)
  | image {l seen s bs a p b e g} : Restriction qs R l s (a := a) p → (introduced p seen).Nodup →
      Binders (p.scope l) (introduced p seen) bs (.set b e g) → Binders l seen (s :: bs) (.set b e g)

inductive Actions (m : MonadInfo F) (b : Ty ps.length) (result : Surface.Expr) :
    Locals ps.length → List (Surface.Pattern × Surface.Expr) → Type where
  | done {l} : Use qs l result (applyT m.t b) → Actions m b result l []
  | bind {l s e bs a p} : Use qs l e (applyT m.t a) → Resolved R l s (a := a) p →
      p.irrefutable = true → Actions m b result (p.scope l) bs → Actions m b result l ((s, e) :: bs)
  | bindCase {l s e bs a p} (miss : F.Const arbitraryScheme) : Use qs l e (applyT m.t a) →
      Resolved R l s (a := a) p → R.arbitrary? = some miss →
      Actions m b result (p.scope l) bs → Actions m b result l ((s, e) :: bs)

/-- The constructor indices describe the written syntax, including nested
patterns and omitted binders. The tag contains no proposed Core body. -/
inductive Form (l : Locals ps.length) : Surface.ExprNode → Ty ps.length → Type 1 where
  | list {es a} : Items qs l a es → Form l (.list es) (.list a)
  | empty {a} : Form l (.set []) (R.sets.type a)
  | set {es a} : EqualityAt M a → Items qs l a es → Form l (.set es) (R.sets.type a)
  | quant {u bs e} : bs ≠ [] → Binders qs R l [] bs (.quant u e) → Form l (.quant u bs e) .bool
  | collect {e bs g b} : bs ≠ [] → Binders qs R l [] bs (.list b e g) →
      Form l (.comprehension true e bs g) (.list b)
  | image {e bs g b} : Binders qs R l [] (setBinders R.ns (l.map Prod.fst) e bs) (.set b e g) →
      Form l (.comprehension false e bs g) (R.sets.type b)
  | action {path bs result m b} : R.monad? path = some m → Actions qs R m b result l bs →
      Form l (.doBlock path bs result) (applyT m.t b)

def forms : Forms ps := fun q {_} children =>
  Form children R (Adapter.locals q.locals q.ctx) q.node q.type

end Silmaril.Logic.Lem.Sugar.Source.Meaning
