module

public import Silmaril.Semantics.MaurerUB.Category.Defs

public section

namespace Silmaril.Proofs.Semantics.MaurerUB

open CategoryTheory Silmaril.Semantics Silmaril.Semantics.MaurerUB
universe u
variable (H : Machine.{u})

private theorem lift_word
    (cover : ∀ o s t, H.computer.step o s = some t → ∃ a, H.op a = o)
    (w : List H.computer.Op) {s t : H.State} (r : H.computer.run w s = some t) :
    ∃ v : List H.A, v.map H.op = w := by
  induction w generalizing s with
  | nil => exact ⟨[], rfl⟩
  | cons o w ih =>
    obtain ⟨x, e, q⟩ := (MaurerWP.run_cons_some ..).mp r
    obtain ⟨a, ha⟩ := cover o s x e
    obtain ⟨v, hv⟩ := ih q
    exact ⟨a :: v, by rw [List.map_cons, ha, hv]⟩

theorem interpret_full_iff :
    H.interpret.Full ↔ ∀ o s t, H.computer.step o s = some t → ∃ a, H.op a = o := by
  constructor
  · intro h o s t e
    let p : H.interpret.obj s ⟶ H.interpret.obj t :=
      ⟨[o], (MaurerWP.run_singleton _ _ _).trans e⟩
    obtain ⟨q, hq⟩ := h.map_surjective p
    have hw : q.word.map H.op = [o] := congrArg Word.Hom.word hq
    obtain ⟨a, _, ha⟩ := List.mem_map.mp (hw.symm ▸ List.mem_singleton_self o)
    exact ⟨a, ha⟩
  · intro cover
    constructor
    intro s t p
    obtain ⟨v, hv⟩ := lift_word H cover p.word p.arrives
    have r : H.run v s = some t := by rw [H.run_eq, hv]; exact p.arrives
    exact ⟨⟨v, r⟩, Word.Hom.ext hv⟩

private theorem word_injective
    (unique : ∀ a b s t, H.step a s = some t → H.op a = H.op b → a = b)
    (v w : List H.A) {s t : H.State} (r : H.run v s = some t)
    (eq : v.map H.op = w.map H.op) : v = w := by
  induction v generalizing w s with
  | nil => cases w <;> simp_all
  | cons a v ih =>
    cases w with
    | nil => cases eq
    | cons b w =>
      obtain ⟨e, hw⟩ := List.cons.inj eq
      obtain ⟨x, step, q⟩ := (MaurerWP.run_cons_some ..).mp r
      exact congrArg₂ List.cons (unique a b s x step e) (ih w q hw)

theorem interpret_faithful_iff :
    H.interpret.Faithful ↔ ∀ a b s t, H.step a s = some t → H.op a = H.op b → a = b := by
  constructor
  · intro h a b s t e eq
    have eb : H.step b s = some t := (congrFun (congrArg H.computer.step eq.symm) s).trans e
    let p : Word.Hom H.step s t := ⟨[a], (MaurerWP.run_singleton ..).trans e⟩
    let q : Word.Hom H.step s t := ⟨[b], (MaurerWP.run_singleton ..).trans eb⟩
    have he : H.interpret.map p = H.interpret.map q := Word.Hom.ext (congrArg (fun o => [o]) eq)
    exact List.singleton_inj.mp (congrArg Word.Hom.word (h.map_injective he))
  · intro unique
    constructor
    intro s t p q e
    exact Word.Hom.ext (word_injective H unique p.word q.word p.arrives (congrArg Word.Hom.word e))

end Silmaril.Proofs.Semantics.MaurerUB
