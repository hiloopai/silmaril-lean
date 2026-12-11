module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Separate.Site.Thms

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate.Proofs

open Core Generation
open Elaboration (World Frame Scope Extension)
variable {f : Family} {T : TypeModel} {w v z : World} {s : Scope}
  {rs : List Surface.Relation} {cs : List Surface.Rule} {i : f.Id}

private theorem same {a : Frame} (p q : Pair f i a) : p = q := by
  have sym {k t} (x y : SymbolAt a k t) : x = y :=
    Subtype.ext (eq_of_heq (Sigma.mk.inj (Option.some.inj (x.property.symm.trans y.property))).2)
  cases p; cases q
  congr 1 <;> exact sym _ _

theorem unchanged (p : Pair f i w.frame) (e : Extension w v) (ht : w.types = T) (C : f.Codec T)
    (q : Pair f i v.frame) : q.input (e.types_eq.trans ht) C = p.input ht C := by
  rw [same q (p.after e)]
  have h := e.runtimeAt_reduct ht
  exact congrArg₂ (decode C i)
    (congrFun (congrFun (congrFun h _) p.pred.val) Fin.elim0)
    (congrFun (congrFun (congrFun h _) p.check.val) Fin.elim0)

variable (g : Group f w s rs cs) (C : f.Codec w.types) (Q : Adapter.Full w.types)

theorem exact_inputs (h : ∀ i, (g.prior i).isSome → Certified C w.frame rfl i) :
    (g.site C).ExactInputs := by
  intro i a ha
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨q, ok⟩ := h i (by simp [hp])
  rw [same q p.val] at ok
  exact ok

theorem make_eq (k : Fin cs.length) (ρ : @Env 0 _ w.types Fin.elim0 (g.ctor k).locals.types)
    (sub : ∀ j, f.shape.value w.types Fin.elim0 ((g.ctor k).child j)) :
    letI := w.types
    Curried.uncurry Fin.elim0 (g.childTypes k) (f.wit (g.ctor k).head)
      (Curried.uncurry Fin.elim0 (g.ctor k).locals.types _ (g.make C k) ρ)
      (fun j => C.value _ (sub j)) = C.value _ (.node (g.slot k) ρ sub) := by
  let _ := w.types
  dsimp only [Group.make]
  erw [Curried.uncurry_curry, Curried.uncurry_curry]
  exact congrArg (fun t => C.value _ (.node (g.slot k) ρ t))
    (funext fun j => (C.value _).symm_apply_apply (sub j))

theorem pair_eq (i : f.Id) :
    decode C i (g.predicate C Q i) (g.checker C Q i) =
      ⟨fun xs => (g.site C).accepts Q ⟨i, xs⟩, g.run C Q⟩ := by
  let _ := w.types
  unfold decode Group.predicate Group.checker
  congr 1
  · funext xs
    exact Curried.uncurry_curry _ _ _ _ xs
  · funext tree
    simp only [Equiv.symm_apply_apply, Option.map_map]
    cases g.run C Q tree <;> simp [unpack_bundle]

theorem after (h : g.Represents C Q v.frame) (e : Extension v z) : g.Represents C Q z.frame := by
  obtain ⟨ht, u, hm, keys⟩ := h
  exact ⟨e.types_eq.trans ht, u.comp e.hom,
    (congrArg (@Model.reduct w.types _ _ u) (e.runtimeAt_reduct ht)).trans hm,
    fun c => e.lookup (keys c)⟩

theorem binding {v : Frame} (h : g.Represents C Q v) (ht : v.types = w.types) (j : Fin rs.length) :
    ∃ p : Pair f (g.current j) v, p.input ht C =
      ⟨fun xs => (g.site C).accepts Q ⟨g.current j, xs⟩, g.run C Q⟩ := by
  obtain ⟨_, u, he, keys⟩ := h
  let p : Pair f (g.current j) v := ⟨⟨_, keys ⟨_, .rel j⟩⟩, ⟨_, keys ⟨_, .check j⟩⟩⟩
  refine ⟨p, ?_⟩
  have hp := congrFun (congrFun (congrFun he _) (.inr (.rel j))) Fin.elim0
  have hc := congrFun (congrFun (congrFun he _) (.inr (.check j))) Fin.elim0
  exact (congrArg₂ (decode C (g.current j)) hp hc).trans (pair_eq g C Q _)

theorem certified {v : Frame} (h : g.Represents C Q v) (ht : v.types = w.types)
    (earlier : ∀ i, (g.prior i).isSome → Certified C w.frame rfl i) (j : Fin rs.length) :
    Certified C v ht (g.current j) := by
  obtain ⟨p, hp⟩ := binding g C Q h ht j
  refine ⟨p, fun xs => ?_⟩
  rw [hp]
  have exactTest := (g.site C).accepts_iff Q
  exact ((g.site C).range_iff _ _ (exact_inputs g C earlier) exactTest xs).trans
    (exactTest ⟨g.current j, xs⟩).symm

theorem next (ha : g.Advertised) (on : w.rules.isSome)
    (e : Extension (w.install (g.package C Q ha)) v) (known : List f.Id)
    (prev : ∀ i ∈ known, Certified C w.frame rfl i)
    (used : ∀ i, (g.prior i).isSome → i ∈ known) :
    ∀ i ∈ List.ofFn g.current ++ known, Certified C v.frame e.types_eq i := by
  intro i hi
  rcases List.mem_append.mp hi with new | old
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp new
    exact certified g C Q (after g C Q (g.represents_install C Q ha) e) e.types_eq
      (fun k hk => prev k (used k hk)) j
  · obtain ⟨p, ok⟩ := prev i old
    let later := (Extension.install w (g.package C Q ha) on).comp e
    exact ⟨p.after later, by rw [unchanged p later rfl C]; exact ok⟩

end Silmaril.Logic.Lem.Indreln.Source.Separate.Proofs
