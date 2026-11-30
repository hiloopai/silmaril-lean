module

public import Silmaril.Semantics.FunctionBag.Algebra.Defs

public section

namespace Silmaril.Semantics.FunctionBag.Proofs

variable {ABI Effect B R C Q D U : Type} {s t : Shape ABI Effect}

theorem pointwise_singleton_iff (f : FunctionId) (rows : FunctionId → SetRel B C)
    (residual : SetRel (List R) (List Q)) (left : Bag (s.singleton f) B R)
    (right : Bag (s.singleton f) C Q) :
    (left, right) ∈ Bag.Rel.pointwise (s.singleton f) rows residual ↔
      (left.singletonBody, right.singletonBody) ∈ rows f ∧
      (left.residual, right.residual) ∈ residual := by
  constructor
  · rintro ⟨bodies, rest⟩
    exact ⟨bodies ⟨f, List.mem_singleton_self f⟩, rest⟩
  · rintro ⟨body, rest⟩
    refine ⟨fun ⟨g, hg⟩ => ?_, rest⟩
    have same : g = f := List.mem_singleton.mp hg
    subst g
    exact body

theorem pointwise_identity (s : Shape ABI Effect) :
    Bag.Rel.pointwise s (fun _ => (SetRel.id : SetRel B B))
      (SetRel.id : SetRel (List R) (List R)) = SetRel.id := by
  ext ⟨left, right⟩
  change ((∀ f, left.body f = right.body f) ∧ left.residual = right.residual) ↔ left = right
  constructor
  · rintro ⟨bodies, rest⟩
    cases left
    cases right
    cases funext bodies
    cases rest
    rfl
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

theorem pointwise_comp (s : Shape ABI Effect)
    (r : FunctionId → SetRel B C) (q : FunctionId → SetRel C D)
    (residual : SetRel (List R) (List Q)) (next : SetRel (List Q) (List U)) :
    (Bag.Rel.pointwise s r residual).comp (Bag.Rel.pointwise s q next) =
      Bag.Rel.pointwise s (fun f => (r f).comp (q f)) (residual.comp next) := by
  ext ⟨left, right⟩
  constructor
  · rintro ⟨mid, ⟨lb, lr⟩, ⟨rb, rr⟩⟩
    exact ⟨fun f => ⟨mid.body f, lb f, rb f⟩, ⟨mid.residual, lr, rr⟩⟩
  · rintro ⟨bodies, ⟨rest, lr, rr⟩⟩
    let mid : Bag s C Q := ⟨fun f => Classical.choose (bodies f), rest⟩
    exact ⟨mid, ⟨fun f => (Classical.choose_spec (bodies f)).1, lr⟩,
      ⟨fun f => (Classical.choose_spec (bodies f)).2, rr⟩⟩

theorem pointwise_equivalence (rows : FunctionId → SetRel B B) (rest : SetRel (List R) (List R))
    (bodies : ∀ f, Equivalence (fun x y => (x, y) ∈ rows f))
    (residual : Equivalence (fun x y => (x, y) ∈ rest)) :
    Equivalence (fun x y => (x, y) ∈ Bag.Rel.pointwise s rows rest) where
  refl x := ⟨fun f => (bodies f.val).refl _, residual.refl x.residual⟩
  symm h := ⟨fun f => (bodies f.val).symm (h.1 f), residual.symm h.2⟩
  trans h k := ⟨fun f => (bodies f.val).trans (h.1 f) (k.1 f), residual.trans h.2 k.2⟩

theorem restrictAPI_valid (valid : s.Valid) (keep : Export ABI Effect → Bool) :
    (s.restrictAPI keep).Valid := by
  obtain ⟨members, imports, exports, wires, importOK, exportOK⟩ := valid
  exact ⟨members, imports, List.Nodup.sublist (List.filter_sublist.map _) exports,
    wires, importOK, fun o h => exportOK o (List.mem_filter.mp h).1⟩

theorem restrictAPI_comp (s : Shape ABI Effect) (first second : Export ABI Effect → Bool) :
    (s.restrictAPI first).restrictAPI second = s.restrictAPI (fun o => first o && second o) := by
  have same : s.exports.filter (fun o => o.visible second && o.visible first) =
      s.exports.filter (Export.visible (fun o => first o && second o)) := by
    apply List.filter_congr
    intro o _
    cases h : o.cut.fromSite.isSome <;> simp [Export.visible, h, Bool.and_comm]
  simp only [Shape.restrictAPI, List.filter_filter, same]

theorem export_kept_or_hidden (s : Shape ABI Effect) (keep : Export ABI Effect → Bool)
    (o : Export ABI Effect) : o ∈ s.exports ↔
      o ∈ (s.restrictAPI keep).exports ∨ o ∈ s.hiddenExports keep := by
  cases h : o.visible keep <;> simp [Shape.restrictAPI, Shape.hiddenExports, h]

theorem validation_of_bodies {Src Dst : Type} (m : Matching s t)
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
    Validation m (source.step srcStep) (target.step dstStep) reachable related where
  covered := covered
  handoff := handoff
  pointwise := by
    intro f before other trace move after admitted paired step
    obtain ⟨member, localStep⟩ := step
    obtain ⟨finish, targetStep, pairedFinish⟩ := simulate ⟨f, member⟩ admitted paired localStep
    exact ⟨finish, ⟨m.members f member, targetStep⟩, pairedFinish⟩

theorem validation_restrictAPI {Src Dst : Type} {m : Matching s t} {source : Step Src Effect}
    {target : Step Dst Effect} {reachable : FunctionId → Src → Prop} {related : Src → Dst → Prop}
    {keep keep' : Export ABI Effect → Bool} (valid : Validation m source target reachable related)
    (compatible : m.APICompatible keep keep') :
    Validation (m.restrictAPI compatible) source target reachable related where
  covered := by
    intro f before trace move after h step
    cases move <;> exact valid.covered h step
  handoff := valid.handoff
  pointwise := valid.pointwise

end Silmaril.Semantics.FunctionBag.Proofs
