module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Written.Thms

/-! # A positional contract for an atomic simultaneous installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written
open Core Reconstruction
open Elaboration (World Scope Extension Publication)

variable {ps : List String} {w : World} {env : Scope} {bs : List Binding} {h : Header w env bs ps} {g : Group w.frag h.sig}

abbrev Jobs (h : Header w env bs ps) (g : Group w.frag h.sig) :=
  (i : Fin bs.length) → Job h g (bs.get i)

abbrev decl (span : Surface.Span) (ts : Surface.Targets) (bs : List Binding) : Surface.Decl :=
  ⟨span, .value (.recursive ts bs)⟩

variable {span : Surface.Span} {ts : Surface.Targets}

def position (i : Fin (Whole.operands (decl span ts bs).val).length) : Fin bs.length :=
  i.cast (List.length_map ..)

theorem body_at (i : Fin (Whole.operands (decl span ts bs).val).length) :
    (Whole.operands (decl span ts bs).val).get i = (bs.get (position i)).body :=
  List.getElem_map ..

def Job.context {src : Binding} (j : Job h g src) : Whole.Context :=
  ⟨ps, j.locals, j.ctx, h.sig.cod j.member, forms h⟩

def plan (js : Jobs h g) : Whole.Plan (decl span ts bs) :=
  fun i => Whole.Family.single (js (position i)).context

def trees (js : Jobs h g) (s : Scope) : (plan (span := span) (ts := ts) js).Trees w s :=
  fun i _ => (body_at i).symm ▸ (js (position i)).rhs.tree

/-- The lexical scope and both frames are those of the *actual*
extension. A private scope is justified by Inputs. The contract
specifies the complete table, including its runtime and public keys. -/
inductive GroupContract (t : Surface.Target) : Whole.Contract where
  | install {w v before : World} (f : Extension w v) {s env : Scope} {span ts bs ps}
      {h : Header before env bs ps} {g : Group before.frag h.sig} (js : Jobs h g)
      (active : Elaboration.selected t ts = true) (prior : before.frame = w.frame)
      (inputs : Inputs before s bs h) (rows : ∀ i, Rows h (h.bindings i) (g.rules i))
      (total : ∀ δ, @Group.Total before.types _ _ _ _ g before.runtime δ)
      (next : v.frame = h.interpreted (@Group.extend before.types _ _ _ _ g before.runtime total)) :
      GroupContract t f s (decl span ts bs) {values := h.names} (plan js)

/-- Law for the particular trees chosen, also when the contract sits
inside a larger union. Frame equality transports only the ambient
lookup. The reference table has the written and target equations. -/
inductive Aligned (t : Surface.Target) {C : Whole.Contract} {w v : World} {f : Extension w v} {s : Scope} :
    {d : Surface.Decl} → {p : Publication} → Whole.Installation C f s d p → Prop where
  | group {before : World} {env : Scope} {span ts bs ps}
      {h : Header before env bs ps} {g : Group before.frag h.sig} (js : Jobs h g)
      {x : Whole.Installation C f s (decl span ts bs) {values := h.names}}
      (active : Elaboration.selected t ts = true) (prior : before.frame = w.frame)
      (inputs : Inputs before s bs h) (rows : ∀ i, Rows h (h.bindings i) (g.rules i))
      (total : ∀ δ, @Group.Total before.types _ _ _ _ g before.runtime δ)
      (next : v.frame = h.interpreted (@Group.extend before.types _ _ _ _ g before.runtime total))
      (contexts : x.plan = plan js) (exactTrees : HEq x.trees (trees (span := span) (ts := ts) js s))
      (laws : letI := before.types
              let N := g.extend before.runtime total
              Equations s.visible g N ∧ GroupTargets g N) :
      Aligned t x

end Silmaril.Logic.Lem.Recursion.Source.Written
