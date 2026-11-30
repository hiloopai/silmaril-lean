module

public import Silmaril.Semantics.FunctionBag.Algebra.Defs
public import Silmaril.Semantics.FunctionBag.Atomic.Thms
public import Silmaril.Semantics.FunctionBag.Thms
import Silmaril.Proofs.Semantics.FunctionBag.Algebra

public section

namespace Silmaril.Semantics.FunctionBag

variable {ABI Effect B R C Q D U : Type} {s t : Shape ABI Effect}

theorem Bag.Rel.pointwise_singleton_iff (f : FunctionId) (rows : FunctionId → SetRel B C)
    (residual : SetRel (List R) (List Q)) (left : Bag (s.singleton f) B R)
    (right : Bag (s.singleton f) C Q) :
    (left, right) ∈ Bag.Rel.pointwise (s.singleton f) rows residual ↔
      (left.singletonBody, right.singletonBody) ∈ rows f ∧
      (left.residual, right.residual) ∈ residual :=
  Proofs.pointwise_singleton_iff f rows residual left right

/-- Inclusion of each function relation and the residual relation lifts to
inclusion of whole-bag relations. -/
theorem Bag.Rel.pointwise_mono {rows rows' : FunctionId → SetRel B C}
    {rest rest' : SetRel (List R) (List Q)} (body : ∀ f, rows f ≤ rows' f) (residual : rest ≤ rest') :
    Bag.Rel.pointwise s rows rest ≤ Bag.Rel.pointwise s rows' rest' :=
  fun _ h => ⟨fun f => body f.val (h.1 f), residual h.2⟩

theorem Bag.Rel.pointwise_identity (s : Shape ABI Effect) :
    Bag.Rel.pointwise s (fun _ => (SetRel.id : SetRel B B))
      (SetRel.id : SetRel (List R) (List R)) = SetRel.id := Proofs.pointwise_identity s

/-- Composition is exact at this fixed cut because `Bag` places no joint
constraint on its body rows or residual list. Each composite row already
supplies one middle body. For cross-vocabulary declaration/body pairs this
must be one whole middle definition at a common profile, as in
`ModuleTranslation.CrossVocabulary.Arrow.definition_comp_of_graph`.
Any additional whole-bag invariant needs its own compatible middle witness. -/
theorem Bag.Rel.pointwise_comp (s : Shape ABI Effect)
    (r : FunctionId → SetRel B C) (q : FunctionId → SetRel C D)
    (residual : SetRel (List R) (List Q)) (next : SetRel (List Q) (List U)) :
    (Bag.Rel.pointwise s r residual).comp (Bag.Rel.pointwise s q next) =
      Bag.Rel.pointwise s (fun f => (r f).comp (q f)) (residual.comp next) :=
  Proofs.pointwise_comp s r q residual next

theorem Bag.Rel.pointwise_equivalence (rows : FunctionId → SetRel B B) (rest : SetRel (List R) (List R))
    (bodies : ∀ f, Equivalence (fun x y => (x, y) ∈ rows f))
    (residual : Equivalence (fun x y => (x, y) ∈ rest)) :
    Equivalence (fun x y => (x, y) ∈ Bag.Rel.pointwise s rows rest) :=
  Proofs.pointwise_equivalence rows rest bodies residual

theorem Shape.restrictAPI_valid (valid : s.Valid) (keep : Export ABI Effect → Bool) :
    (s.restrictAPI keep).Valid := Proofs.restrictAPI_valid valid keep

@[simp] theorem Shape.restrictAPI_all (s : Shape ABI Effect) : s.restrictAPI (fun _ => true) = s := by
  cases s
  simp [Shape.restrictAPI, Export.visible]

theorem Shape.restrictAPI_comp (s : Shape ABI Effect) (first second : Export ABI Effect → Bool) :
    (s.restrictAPI first).restrictAPI second = s.restrictAPI (fun o => first o && second o) :=
  Proofs.restrictAPI_comp s first second

theorem Shape.restrictAPI_mono (s : Shape ABI Effect) {keep keep' : Export ABI Effect → Bool}
    (h : ∀ o, keep o → keep' o) : (s.restrictAPI keep).exports ⊆ (s.restrictAPI keep').exports := by
  intro o ho
  simp only [Shape.restrictAPI, List.mem_filter, Export.visible, Bool.or_eq_true] at ho ⊢
  exact ⟨ho.1, ho.2.imp id (h o)⟩

theorem Shape.export_kept_or_hidden (s : Shape ABI Effect) (keep : Export ABI Effect → Bool)
    (o : Export ABI Effect) : o ∈ s.exports ↔
      o ∈ (s.restrictAPI keep).exports ∨ o ∈ s.hiddenExports keep :=
  Proofs.export_kept_or_hidden s keep o

theorem Shape.mem_hiddenExports (s : Shape ABI Effect) (keep : Export ABI Effect → Bool)
    (o : Export ABI Effect) : o ∈ s.hiddenExports keep ↔
      o ∈ s.exports ∧ ¬ o.visible keep := by
  simp [Shape.hiddenExports]

@[simp] theorem Shape.allows_restrictAPI (s : Shape ABI Effect) (keep : Export ABI Effect → Bool)
    (f : FunctionId) (move : Transfer) : (s.restrictAPI keep).Allows f move ↔ s.Allows f move := by
  cases move <;> rfl

@[simp] theorem Bag.step_restrictAPI {State : Type} (bag : Bag s B R)
    (keep : Export ABI Effect → Bool)
    (bodyStep : B → State → List Effect → Transfer → State → Prop) :
    (bag.restrictAPI keep).step bodyStep = bag.step bodyStep := rfl

theorem Bag.Rel.pointwise_restrictAPI (rows : FunctionId → SetRel B C)
    (residual : SetRel (List R) (List Q)) (left : Bag s B R) (right : Bag s C Q)
    (keep : Export ABI Effect → Bool) :
    (left.restrictAPI keep, right.restrictAPI keep) ∈ Bag.Rel.pointwise (s.restrictAPI keep) rows residual ↔
      (left, right) ∈ Bag.Rel.pointwise s rows residual := Iff.rfl

/-- Assemble local body simulations through one matching and state relation.
Coverage and closure at internal handoffs provide the premises of
`Validation.lift`. A reverse executable refinement needs its own simulation. -/
theorem Bag.validation_of_bodies {Src Dst : Type} (m : Matching s t)
    (source : Bag s B R) (target : Bag t C Q)
    {srcStep : B → Src → List Effect → Transfer → Src → Prop}
    {dstStep : C → Dst → List Effect → Transfer → Dst → Prop}
    {reachable : FunctionId → Src → Prop} {related : Src → Dst → Prop}
    (covered : ∀ {f before trace move after}, reachable f before →
      source.step srcStep f before trace move after → s.Allows f move ∧ ∀ e ∈ trace, e ∈ s.effects)
    (handoff : ∀ {f before trace site callee after}, reachable f before →
      source.step srcStep f before trace (.internal site callee) after → reachable callee after)
    (simulate : ∀ (f : {f // f ∈ s.members}) {before other trace move after},
      reachable f.val before → related before other →
      srcStep (source.body f) before trace move after →
      ∃ finish, dstStep (target.body ⟨m.rename.function f.val, m.members _ f.property⟩)
        other trace (m.rename.transfer move) finish ∧ related after finish) :
    Validation m (source.step srcStep) (target.step dstStep) reachable related :=
  Proofs.validation_of_bodies m source target covered handoff simulate

theorem Validation.restrictAPI {Src Dst : Type} {m : Matching s t} {source : Step Src Effect}
    {target : Step Dst Effect} {reachable : FunctionId → Src → Prop} {related : Src → Dst → Prop}
    {keep keep' : Export ABI Effect → Bool} (valid : Validation m source target reachable related)
    (compatible : m.APICompatible keep keep') :
    Validation (m.restrictAPI compatible) source target reachable related :=
  Proofs.validation_restrictAPI valid compatible

end Silmaril.Semantics.FunctionBag
