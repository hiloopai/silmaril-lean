module

public import Silmaril.Logic.Lem.Sugar.Adapter.Defs
import Silmaril.Proofs.Logic.Lem.Sugar.Adapter.Premises

/-! # The finite premises of a higher expression -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Adapter
open Core Pattern Source

/-- Resolving a do module finds the actual declared symbols, at their
required schemes, even if the module or the operations were re-exported. -/
theorem Profile.exports {p : Profile} {f : Elaboration.Frame} {ns : Elaboration.Namespace}
    {path : Surface.Path} {m : MonadInfo f.frag}
    (h : p.resolveMonad f ns path = some m) : Exports f ns path m :=
  Proofs.exports h

/-- Invert the independent source judgment from a checked step. The module
types the unary application and exports both operations. The result and
every action are checked under that same type operator. -/
theorem Profile.fromDo {p : Profile} {f : Elaboration.Frame} {ns : Elaboration.Namespace} {ps : List String}
    {k : Kit f p.views} {C : Child f.frag ps.length} {l : Locals ps.length} {a : Ty ps.length}
    {e : @Expr f.types k.observations _ _ f.runtime l a}
    {path : Surface.Path} {bs : List (Surface.Pattern × Surface.Expr)} {r : Surface.Expr}
    (h : From (O := k.observations) (p.config f ns ps k) C l (.doBlock path bs r) e) :
    ∃ m b, Exports f ns path m ∧ ∃ eq : a = applyT m.t b,
      DoOf (O := k.observations) (p.config f ns ps k) C m b r l bs (eq ▸ e) :=
  Proofs.fromDo h

variable {n : Nat} {F : Fragment} {a : Ty n}

theorem locals_names (ls : List String) (Γ : Ctx n ls.length) :
    (locals ls Γ).map Prod.fst = ls := by
  induction ls <;> simp [locals, *]

theorem locals_context (ls : List String) (Γ : Ctx n ls.length) :
    context (locals ls Γ) = ⟨ls.length, Γ⟩ := Proofs.locals_context ls Γ

def restore {ls : List String} {Γ : Ctx n ls.length} (t : Term F (locals ls Γ).ctx a) :
    Term F Γ a :=
  cast (congrArg (fun c : Context n => Term F c.2 a) (locals_context ls Γ)) t

variable {w : Elaboration.World} {ns : Elaboration.Namespace} {ps : List String}
  {T : TypeModel} [O : @Observations T] {M : Model w.frag} {l : Locals ps.length}
  {b : Ty ps.length} {R : Config M ps.length} {e : Expr M l b} {node : Surface.ExprNode}

theorem premises (h : From R (linkedChild w ns ps) l node e) :
    ∃ cs, Valid w ns ps cs ∧ From R (Used cs) l node e := Proofs.premises h

/-- Every admissible step has exactly the relational meaning at the
corresponding term environment, including its original outer variables. -/
theorem Step.meaning {p : Profile} {f : Elaboration.Frame} {ls : List String}
    {Γ : Ctx ps.length ls.length} {u : Term f.frag Γ b}
    {cs : List (Elaboration.Premise f.frag ps)} (h : Step p f ns ps ls Γ node b u cs) :
    Meaning p f ns ps ls Γ node b u cs := Proofs.meaning h

variable {p : Profile} {ls : List String} {Γ : Ctx ps.length ls.length}

/-- This holds under any combined policy. The recursive checker supplies
lowering evidence for all the children used by the independent source rules. -/
theorem Checked.meaning (x : Adapter.Checked p w ns ps ls Γ node) :
    ∃ cs, Valid w ns ps cs ∧ Meaning p w.frame ns ps ls Γ node x.1 x.2.val cs := by
  obtain ⟨cs, rule, valid⟩ := x.2.property
  exact ⟨cs, valid, rule.meaning⟩

/-- Later definitions and typed imports preserve the source value in Core
and the full evaluation relation in the induced sorted HOL model. -/
theorem Meaning.transport {v : Elaboration.World} (f : Elaboration.Extension w v)
    {t : Term w.frag Γ b} {cs : List (Elaboration.Premise w.frag ps)}
    (h : Meaning p w.frame ns ps ls Γ node b t cs) : Transported p f ns ps ls Γ node b t cs :=
  Proofs.transport f h

theorem Governed.self {target : Surface.Target} {basis : (D : TypeModel) → Elaboration.Basis D} :
    Governed p {rules target p with basis} :=
  fun _ _ _ _ _ _ _ _ _ => ⟨id, fun _ => id⟩

theorem Governed.union {r s : Elaboration.Rules} (h : Governed p r) (k : Governed p s)
    (eq : r.target = s.target) : Governed p (r.union s eq) := fun f ns ps ls Γ x hx a t =>
  let l := h f ns ps ls Γ x hx a t
  let u := k f ns ps ls Γ x hx a t
  ⟨fun e => e.elim l.1 u.1, fun cs e => e.elim (l.2 cs) (u.2 cs)⟩

/-- Recover the source rule and complete value relation in a combined
policy. List literals may also use native rules. -/
theorem origin_of_governed {r : Elaboration.Rules} (owns : Governed p r)
    {code : Linked w.frag ps.length ls.length} (h : Elaboration.Lowers w ns ps ls Γ node b code)
    (hr : w.rules = some r) (hs : extensionOnly node = true) :
    Origin p w ns ps ls Γ node b code :=
  Proofs.origin owns h hr hs

/-- The standalone policy governs higher expressions for any primitive basis. -/
theorem origin {target : Surface.Target} {basis : (D : TypeModel) → Elaboration.Basis D}
    {code : Linked w.frag ps.length ls.length} (h : Elaboration.Lowers w ns ps ls Γ node b code)
    (hr : w.rules = some {rules target p with basis}) (hs : extensionOnly node = true) :
    Origin p w ns ps ls Γ node b code :=
  origin_of_governed .self h hr hs

end Silmaril.Logic.Lem.Sugar.Adapter
