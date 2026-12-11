module

public import Silmaril.Logic.Lem.Library.Collections.Ordered.Lex.Defs
public import Silmaril.Logic.Lem.Library.Collections.Ordered.Consumer.Thms
import Silmaril.Proofs.Logic.Lem.Library.Collections.Ordered.Lex.Imports
import Silmaril.Proofs.Logic.Lem.Library.Collections.Ordered.Lex.Fold

/-! # All-input equations for the saved list and set comparisons -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Ordered.Lex
open Core Elaboration Consumer
open Standard.VerifiedTargets.Emitted (Ctor)
open ToIsabelle.Basic.Order (schema tags)
open Directives.Linker.OrderingTokens (name constructorKey)

/-- The combined policy has the same ordering layout and constructor guarantees
as Standard. Check the original installation, including declaration order. -/
theorem exported (p : Standard.Prepared .hol) (arb : Arbitrary) {fs}
    (b : DevelopmentWith (policy p arb) p.types fs) (job : b.files.jobs.any orderingJob)
    {old} (unique : Standard.Variant.Unique p.groups (schema old)) :
    Standard.Variant.Exported b.world (schema old) :=
  Proofs.exported p arb b job unique

/-- Counterpart of Standard's Order.inputs? for the opt-in HOL4 policy. -/
def holInputs? (p : Standard.Prepared .hol) (arb : Arbitrary) {fs}
    (b : DevelopmentWith (policy p arb) p.types fs) : Option (Standard.VerifiedTargets.Emitted.Order.Inputs b.world) := do
  let g ← Structural.findGroup p.groups schema
  if ok : b.files.jobs.any orderingJob ∧ Standard.Variant.Unique p.groups (schema g.val) then
    let E := exported p arb b ok.1 ok.2
    let part : Component p.rules (policy p arb) p.types :=
      Component.right (a := rules (supply p arb) .hol) (b := p.rules) rfl
    let i := p.casePart (p.syntaxPart (p.expressionPart.trans part))
    let v := (Component.left (a := p.viewRules) (b := Pattern.Linker.rulesWith p.patterns .hol p.types) rfl).trans i
    let ops := includeThrough (p.views v _ b.files.extension.rules_eq b.files.extension.types_eq).data.includes
      (Datatype.Adapter.inclusion E.layout)
    let get (o : Ordering) : Option (Ctor b.world (schema g.val) (0 : Fin 1) (tags.symm o) (name o)) := do
      let s ← Lists.Inline.Check.resolve b.world (constructorKey o) constructor
      return ⟨s.sym, s.found⟩
    let l ← get .lt
    let m ← get .eq
    let r ← get .gt
    return ⟨g.val, E, ops, fun o => match o with | .lt => l | .eq => m | .gt => r⟩
  else none

variable {w : World} {T : Standard.VerifiedTargets.Emitted.Order.Inputs w} (v : Checked T)
  (on : w.rules.isSome) (δ : TyEnv 1)

theorem named (o : Ordering) (s : Lists.Inline.Check.Symbol w (constructorKey o) constructor) :
    s.value (fun _ => ⟨Bool, false⟩) = labels T o := Proofs.named T o s

include v on

/-- No hypotheses on the comparator or the type argument. -/
theorem Checked.run (c : (δ 0).carrier → (δ 0).carrier → Label w) (xs ys : List (δ 0).carrier) :
    w.runtime _ v.sym δ c xs ys = labels T (List.compareLex (fun x y => (labels T).symm (c x y)) xs ys) :=
  Proofs.equation T on δ v c xs ys

/-- Any occurrence of the same symbol, including under polymorphic substitutions. -/
theorem Checked.occurrence {n} (θ : TyEnv n) (σ : Fin 1 → Ty n)
    (s : Lists.Inline.Check.Symbol w key fn) :
    letI := w.types
    let α := Val θ (σ 0)
    HEq ((Ref.mk _ s.sym σ).eval w.runtime θ) (fun (c : α → α → Label w) xs ys =>
      labels T (List.compareLex (fun x y => (labels T).symm (c x y)) xs ys)) := by
  have h := eq_of_heq (Sigma.mk.inj (Option.some.inj (s.found.symm.trans v.found))).2
  rw [h]; apply (cast_heq _ _).trans; apply heq_of_eq; funext c xs ys
  exact v.run on (fun i => @Ty.denote _ w.types θ (σ i)) c xs ys

variable (cmp : (δ 0).carrier → (δ 0).carrier → Ordering)

theorem Checked.encoded (xs ys : List (δ 0).carrier) :
    w.runtime _ v.sym δ (fun x y => labels T (cmp x y)) xs ys = labels T (List.compareLex cmp xs ys) := by
  erw [v.run on δ]; simp only [Equiv.symm_apply_apply]; rfl

/-- Singletons detect every discrepancy in an imported or dictionary-selected comparison. -/
theorem Checked.compatible_iff (c : (δ 0).carrier → (δ 0).carrier → Label w) :
    (∀ xs ys : List (δ 0).carrier, w.runtime _ v.sym δ c xs ys = labels T (List.compareLex cmp xs ys)) ↔
      c = fun x y => labels T (cmp x y) := by
  refine ⟨fun h => funext fun x => funext fun y => ?_, fun e => e ▸ v.encoded on δ cmp⟩
  have e := (v.run on δ c [x] [y]).symm.trans (h [x] [y])
  simp [List.compareLex_cons_cons, List.compareLex_nil_nil] at e; exact e

variable {k : Key} (q : Consumer.Checked w k)

omit on in
theorem Checked.function_eq : q.lex.value = w.runtime _ v.sym :=
  congrArg (w.runtime _) (eq_of_heq (Sigma.mk.inj (Option.some.inj (q.lex.found.symm.trans v.found))).2)

theorem Checked.consumer (s t : @Val 1 w.types δ (set elem)) :
    q.consumer.value δ (fun x y => labels T (cmp x y)) s t = labels T (List.compareLex cmp
      (q.convert.value δ (strict cmp) s) (q.convert.value δ (strict cmp) t)) := by
  erw [q.run δ _ s t on, q.strict δ (labels T).toEmbedding (named .lt q.lt).symm cmp,
    v.function_eq q, v.encoded on]; rfl

/-- The two sets may coincide, and the conversion need not be an enumeration.
Use the actual comparator at the occurrence, decoded through the declared tags. -/
theorem Checked.compare (c : (δ 0).carrier → (δ 0).carrier → Label w)
    (s t : @Val 1 w.types δ (set elem)) :
    q.consumer.value δ c s t = labels T (List.compareLex (fun x y => (labels T).symm (c x y))
      (q.convert.value δ (q.less δ c) s) (q.convert.value δ (q.less δ c) t)) := by
  erw [q.run δ c s t on, v.function_eq q, v.run on]

theorem Checked.atSet {n} (θ : TyEnv n) (σ : Fin 1 → Ty n)
    (s : Lists.Inline.Check.Symbol w ["Set_extra", "setCompareBy"] (ty (set elem))) :
    letI := w.types
    let δ := fun i => (σ i).denote θ
    HEq ((Ref.mk _ s.sym σ).eval w.runtime θ) (fun (c : (δ 0).carrier → (δ 0).carrier → Label w)
        (x y : Val δ (set elem)) =>
      labels T (List.compareLex (fun a b => (labels T).symm (c a b))
        (q.convert.value δ (q.less δ c) x) (q.convert.value δ (q.less δ c) y))) := by
  have h := eq_of_heq (Sigma.mk.inj (Option.some.inj (s.found.symm.trans q.consumer.found))).2
  rw [h]; apply (cast_heq _ _).trans; apply heq_of_eq; funext c x y
  exact v.compare on (fun i => @Ty.denote _ w.types θ (σ i)) q c x y

omit v on

section HOL4
variable {p : Standard.Prepared .hol} {arb fs} (b : DevelopmentWith (policy p arb) p.types fs)
  (job : b.files.jobs.any (Client.installs .ordered)) {L : Standard.VerifiedTargets.Emitted.Order.Inputs b.world}
  (a : Checked L) (z : Consumer.Checked b.world k) (h : Carriers b.world.types)
  (s t : @Val 1 b.world.types δ (set elem))
include job a

/-- No restriction on the one HOL4 choice, including on infinite inputs. -/
theorem Checked.hol :
    z.consumer.value δ (fun x y => labels L (cmp x y)) s t =
      labels L (setCompareBy (arb (δ 0)) cmp (h.pred δ elem s) (h.pred δ elem t)) := by
  erw [Consumer.Checked.hol δ b job z h, z.strict δ (labels L).toEmbedding (named .lt z.lt).symm cmp,
    a.function_eq z, a.encoded (by rw [b.files.extension.rules_eq]; rfl)]; rfl

/-- Sharp criterion for equality detection at these operands. -/
theorem Checked.hol_eq [Std.LawfulEqCmp cmp] :
    z.consumer.value δ (fun x y => labels L (cmp x y)) s t = labels L .eq ↔
      arb (δ 0) (strict cmp) (h.pred δ elem s) = arb (δ 0) (strict cmp) (h.pred δ elem t) := by
  erw [Checked.hol δ cmp b job a z h, (labels L).injective.eq_iff, compare_eq]

/-- Sufficient even for a malformed choice everywhere else. No global
finiteness, transitivity or sorting law is needed. -/
theorem Checked.hol_enumerates [Std.LawfulEqCmp cmp]
    (hs : Sets.Enumerates (h.elts δ elem s) (arb (δ 0) (strict cmp) (h.pred δ elem s)))
    (ht : Sets.Enumerates (h.elts δ elem t) (arb (δ 0) (strict cmp) (h.pred δ elem t))) :
    z.consumer.value δ (fun x y => labels L (cmp x y)) s t = labels L .eq ↔ s = t := by
  erw [Checked.hol_eq δ cmp b job a z h]
  refine ⟨fun e => (h.pred δ elem).injective ((Sets.equal_iff _ _).mpr (Set.ext fun x => ?_)), fun e => by rw [e]⟩
  exact (hs.2 x).symm.trans (e ▸ ht.2 x)

/-- Under the opt-in finite interpretation equality detects equal sets. -/
theorem Checked.hol_finite [Std.LawfulEqCmp cmp] (chosen : arb (δ 0) = finite (δ 0))
    (hs : (h.elts δ elem s).Finite) (ht : (h.elts δ elem t).Finite) :
    z.consumer.value δ (fun x y => labels L (cmp x y)) s t = labels L .eq ↔ s = t := by
  erw [Checked.hol δ cmp b job a z h, chosen, (labels L).injective.eq_iff,
    finite_compare_eq _ _ cmp hs ht, (h.pred δ elem).injective.eq_iff]

include h in
/-- The empty choice refutes equality detection on every pair of distinct sets. -/
theorem Checked.hol_empty (chosen : arb (δ 0) = fun _ _ => []) (ne : s ≠ t) :
    ¬ (z.consumer.value δ (fun x y => labels L (cmp x y)) s t = labels L .eq ↔ s = t) := by
  erw [Checked.hol δ cmp b job a z h, chosen, compare_empty]
  exact fun e => ne (e.mp rfl)

end HOL4

section Isabelle
variable {ss} (d : Standard.Linked .isabelle ss) (job : d.development.files.jobs.any (Client.installs .ordered))
  {L : Standard.VerifiedTargets.Emitted.Order.Inputs d.development.world}
  (a : Checked L) (z : Consumer.Checked d.development.world k) (h : Carriers d.development.world.types)
  (s t : @Val 1 d.development.world.types δ (set elem))
  (hs : (h.elts δ elem s).Finite) (ht : (h.elts δ elem t).Finite)
include a job hs ht

theorem Checked.isabelle :
    z.consumer.value δ (fun x y => labels L (cmp x y)) s t =
      labels L (setCompareBy (finite (δ 0)) cmp (h.pred δ elem s) (h.pred δ elem t)) := by
  erw [Consumer.Checked.isabelle δ d job z h _ s t hs ht, z.strict δ (labels L).toEmbedding (named .lt z.lt).symm cmp,
    a.function_eq z, a.encoded (by rw [d.development.files.extension.rules_eq]; rfl),
    setCompareBy, finite_eq _ _ hs, finite_eq _ _ ht]; rfl

theorem Checked.isabelle_eq [Std.LawfulEqCmp cmp] :
    z.consumer.value δ (fun x y => labels L (cmp x y)) s t = labels L .eq ↔ s = t := by
  erw [Checked.isabelle δ cmp d job a z h s t hs ht, (labels L).injective.eq_iff,
    finite_compare_eq _ _ cmp hs ht, (h.pred δ elem).injective.eq_iff]

omit hs ht in
/-- Any lists allowed by Isabelle's printed choice give the same result. -/
theorem Checked.candidates [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] {xs ys}
    (hx : xs ∈ Ordered.candidates (strict cmp) (h.elts δ elem s))
    (hy : ys ∈ Ordered.candidates (strict cmp) (h.elts δ elem t)) :
    z.consumer.value δ (fun x y => labels L (cmp x y)) s t = labels L (List.compareLex cmp xs ys) := by
  erw [Checked.isabelle δ cmp d job a z h s t (candidates_nonempty.mp ⟨_, hx⟩) (candidates_nonempty.mp ⟨_, hy⟩),
    finite_compare_candidates _ _ cmp hx hy]

end Isabelle
end Silmaril.Logic.Lem.Library.Collections.Ordered.Lex
