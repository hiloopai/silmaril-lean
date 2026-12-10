module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Defs

public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline.Check.Proofs
open Core Elaboration Literal
variable {w : World} {n : Nat} {a : Ty n} {k : Key}

theorem term_value (g : Symbol w k a) (δ : TyEnv n) :
    @Term.value _ w.types _ _ w.runtime g.term δ = g.value δ := by
  let _ := w.types
  exact eq_of_heq (Ref.eval_term _ _ w.runtime δ _)

theorem reverse (hw : w.rules.isSome) (g : Binary w .reverse) (δ : TyEnv 1) :
    @Term.value _ w.types _ _ w.runtime (ordinaryReverse g.val.term) δ = List.reverse := by
  let _ := w.types
  funext xs
  simp only [ordinaryReverse, Term.value, Term.eval, Term.eval_map, w.listsLaw hw, Core.Lists.eval_nil]
  change g.val.value δ xs [] = List.reverse xs
  erw [g.property]
  exact List.append_nil _

theorem reverseSteps (g : Binary w .reverse) (ap : Binary w .append) (r : Reverse w) :
    Evidence w.frame g.val.term (reverseAppend r.val.term ap.val.term) := by
  let _ := w.types
  apply Evidence.reverse
  intro δ
  change ReverseSteps (g.val.term.value w.runtime δ) (ap.val.term.value w.runtime δ)
    (r.val.term.value w.runtime δ)
  erw [term_value, term_value, term_value, g.property, ap.property, r.property]
  constructor <;> simp [expected, List.append_assoc]

theorem partitionSteps (p : Part w "partition") (rp : Part w "reversePartition") (r : Reverse w)
    (h : @Term.value _ w.types _ _ w.runtime (partition r.val.term p.term) = rp.value) :
    Evidence w.frame p.term (partition r.val.term rp.term) := by
  let _ := w.types
  apply Evidence.part
  intro δ
  constructor
  · change Function.Involutive (r.val.term.value w.runtime δ)
    erw [term_value, r.property]
    exact List.reverse_reverse
  · intro f l
    change rp.value δ f l = p.value δ f (r.val.value δ l)
    rw [← h]
    rfl

private theorem proj (hw : w.rules.isSome) (snd : Bool) (δ : TyEnv 1) :
    @Term.value _ w.types _ _ w.runtime (projection w hw snd) (fun _ => @Ty.denote _ w.types δ elt.list) =
      component snd := by
  let _ := w.types
  funext x
  cases snd <;>
    simp only [projection, pairBody, Pattern.branch, Term.value, Term.eval, Term.eval_map,
      w.dataLaw hw, Data.eval_fst, Data.eval_snd] <;> rfl

theorem projects (hw : w.rules.isSome) {snd : Bool} (g : Split w) (p : Project w snd)
    (h : @Term.value _ w.types _ _ w.runtime (projection w hw snd) = p.value)
    (δ : TyEnv 1) (i : Nat) (xs : List (δ 0).carrier) :
    @Term.value _ w.types _ _ w.runtime (withProjection g p) δ i xs = component snd (g.value δ i xs) := by
  let _ := w.types
  change p.value (fun _ => elt.list.denote δ) (g.value δ i xs) = _
  erw [← h, proj]
  rfl

end Silmaril.Logic.Lem.Library.Lists.Inline.Check.Proofs
