module

public import Silmaril.Logic.Lem.Datatype.Adapter.Observation.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms

/-! # Transport datatype steps to the world in which the term is evaluated -/

namespace Silmaril.Logic.Lem.Datatype.Adapter.Proofs
open Core Elaboration

variable {P : Prepared} {D : TypeModel} {F G : Fragment} {ps ls : List String}
  {Γ : Ctx ps.length ls.length} {a : Ty ps.length} {ns : Namespace} {fs : Fields}
  {R : Record P D ps.length} {base : Option (Child F Γ R.branch.self)} {j : R.branch.Slot}

private def move (f : Hom F G) (c : Premise F ps) : Premise G ps :=
  { c with term := c.term.map f }

private def child (f : Hom F G) (x : Child F Γ a) : Child G Γ a :=
  (x.1, x.2.map f)

private def input (f : Hom F G) : Input R ns fs base j → Input R ns fs (base.map (child f)) j
  | .supplied k ok t => .supplied k ok (t.map f)
  | .omitted old eq hz => .omitted (child f old) (by rw [eq]; rfl) hz

private theorem position (f : Hom F G) (x : Input R ns fs base j) :
    (input f x).position = x.position := by cases x <;> rfl

private def inputs (f : Hom F G) (xs : Inputs R ns fs base) : Inputs R ns fs (base.map (child f)) :=
  ⟨fun j => input f (xs.slots j), by simpa only [position] using xs.complete, xs.nonempty⟩

private theorem moves (f : Hom F G) (x : Input R ns fs base j) :
    (input f x).children = x.children.map (move f) := by cases x <;> rfl

private theorem children (f : Hom F G) (xs : Inputs R ns fs base) :
    (inputs f xs).children = xs.children.map (move f) := by
  simp only [Inputs.children, inputs, moves, List.map_append, List.map_flatMap]
  cases base <;> rfl

private theorem meaning (f : Hom F G) (N : @Model D G) (δ : TyEnv ps.length)
    (ρ : @Env _ _ D δ Γ) (x : Input R ns fs base j) :
    (input f x).meaning N δ ρ = x.meaning (N.reduct f) δ ρ := by
  cases x <;> simp only [input, Input.meaning, child, Term.eval_map]

private theorem transport {w v : Frame} (hd : v.types = w.types)
    (f : @Pattern.Includes w.types _ _ (v.runtimeAt hd) w.runtime)
    {e t cs} (h : Step P w ns ps ls Γ e a t cs) :
    letI := w.types; Step P v ns ps ls Γ e a (t.map f.hom) (cs.map (move f.hom)) := by
  let V := v
  cases w; cases v; cases hd
  let _ := ‹TypeModel›
  have eq := f.agrees
  simp only [Frame.runtimeAt] at eq
  cases h with
  | split u h => exact .split (child f.hom u) h
  | ctor b t hb hx hk hn law =>
    refine Step.ctor (w := V) (ps := ps) (ls := ls) b _ hb hx hk hn fun δ ρ xs => ?_
    rw [Term.eval_map, eq, law]
  | get R j u t bound law =>
    refine Step.get (w := V) (ps := ps) (ls := ls) R j (child f.hom u) _ bound fun δ ρ => ?_
    simpa only [V, child, Term.eval_map, eq] using law δ ρ
  | @record R fs base xs t law =>
    have same : (base.map (child f.hom)).map Prod.fst = base.map Prod.fst := by
      cases base <;> rfl
    rw [← same, ← children f.hom xs]
    refine Step.record (w := V) (ps := ps) (ls := ls) R (inputs f.hom xs) _ fun δ ρ j => ?_
    simpa only [V, inputs, meaning, Term.eval_map, eq] using law δ ρ j

variable {w v : World} {e : Surface.ExprNode} {t : Term v.frag Γ a}

public theorem stepAfter (f : Extension w v) {u cs}
    (step : Step P w.frame ns ps ls Γ e a u cs)
    (sub : ∀ c ∈ cs, Lowers v ns ps c.locals c.ctx c.node c.type (c.term.map f.hom).erase)
    (code : t.erase = (u.map f.hom).erase) :
    ∃ ds, Step P v.frame ns ps ls Γ e a t ds ∧ Runtime.Lowered v ns ps ds := by
  let _ := w.types
  rw [Term.erase_injective code]
  refine ⟨cs.map (move f.hom), transport (w := w.frame) (v := v.frame)
    f.types_eq ⟨f.hom, f.runtime_reduct⟩ step, ?_⟩
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  exact sub d hd

end Silmaril.Logic.Lem.Datatype.Adapter.Proofs
