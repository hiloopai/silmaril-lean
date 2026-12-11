module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Defs
public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Link

public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Proofs
open Core
variable {H : Header}

private theorem child {i : H.Index} {x y : Edge i} (e : x.template = y.template) : x = y := by
  cases x; cases y
  obtain ⟨_, w, a⟩ := Numeric.Ty.named.inj e
  exact congrArg₂ (Indexed.Label.child i) (eq_of_heq w)
    (funext fun j => Subtype.ext (congrFun (eq_of_heq a) j))

private theorem inj {s : Field H} (a b : Code s) (p q : Route s) (e : symbolic a p = symbolic b q) :
    a = b ∧ p = q := by
  induction a with
  | atom => cases b; exact ⟨rfl, rfl⟩
  | member => cases b; exact ⟨rfl, child e⟩
  | prod x y l r =>
    cases b with
    | power => cases e
    | prod =>
      obtain ⟨a, v⟩ := l _ _ _ (Numeric.Ty.prod.inj e).1
      obtain ⟨b, w⟩ := r _ _ _ (Numeric.Ty.prod.inj e).2
      exact ⟨congrArg₂ Code.prod a b, Prod.ext v w⟩
  | list x ih =>
    cases b
    obtain ⟨a, v⟩ := ih _ _ _ (Numeric.Ty.list.inj e)
    exact ⟨congrArg Code.list a, v⟩
  | power d x ih =>
    cases b with
    | prod => cases e
    | power =>
      obtain ⟨a, v⟩ := ih _ _ _ (Numeric.Ty.arr.inj e).2
      exact ⟨congrArg (Code.power d) a, Prod.ext rfl v⟩

theorem schema_eq {s t : Schema indexed} (h : s.layout = t.layout)
    (e : templates s.labels = templates t.labels) : s = t := by
  obtain ⟨H, G, ⟨x⟩⟩ := s
  obtain ⟨T, F, ⟨y⟩⟩ := t
  cases h
  suffices x = y by subst y; rfl
  funext i c j
  have cs := congrFun (List.ofFn_injective e) i
  have js := congrFun (List.ofFn_injective cs) c
  have args := congrFun (List.ofFn_injective js) j
  obtain ⟨a, b⟩ := inj _ _ _ _ (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj args).2)).2)
  exact Prod.ext a b

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Proofs
