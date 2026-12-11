module

public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Recovery
public import Silmaril.Logic.Lem.Recursion.Nominal.Standard

namespace Silmaril.Logic.Lem.Recursion.Examples.Out10.Proofs
open Core Indreln Indreln.Source Indreln.Generation
open Elaboration (World Scope)
variable {w : World} {s : Scope} {ms : List Surface.Relation} {rs : List Surface.Rule}

private theorem select {α : Type} (xs : List α) (c : Choice) (h : c = .pure) (v : Mode.Result α c) :
    Mode.select false xs c ≠ .ok v := by
  cases h
  cases xs with
  | nil => simp [Mode.select]
  | cons _ xs => cases xs <;> simp [Mode.select]

public theorem refutes {g : Group w s ms rs} {i : Fin ms.length} {j : Functions ms i}
    (h : Refused g i j) {T : TypeModel} (C : Adapter.Carriers g T) (M : Model w.frag)
    (δ : TyEnv g.ps.length) (v : Val δ (Adapter.Item.fn (b := g) i j).type) :
    ¬ Adapter.Meaning g C M δ (.fn i j) v := by
  rintro ⟨_, all⟩
  obtain ⟨rows, a, _, _, ok, _⟩ := all (fun k => ((Adapter.Positions.types (g.mode i j) true k).denote δ).point)
  rw [decide_eq_false h.2.2.2.2.2] at ok
  exact select rows _ h.2.2.2.1 a ok

variable (z : Symbols w)

private theorem range_app {d : Nat} {Γ : Ctx 0 d} (x y : Term w.frag Γ tm)
    (ρ : @Env _ _ w.types Fin.elim0 Γ) :
    letI := w.types
    ∃ a b, (application z x y).eval w.runtime Fin.elim0 ρ = z.app.value Fin.elim0 a b := by
  let _ := w.types
  exact ⟨_, _, congrFun (congrFun (Nominal.read_global (M := w.runtime) z.app.sym ρ) _) _⟩

public theorem only_app (xs : Args w.types sig Fin.elim0 0)
    (h : xs ∈ (block z).denotes w.runtime Fin.elim0 0) :
    ∃ a b, xs 0 = z.app.value Fin.elim0 a b := by
  let _ := w.types
  let X : Relations w.types sig Fin.elim0 := fun _ => {ys | ∃ a b, ys 0 = z.app.value Fin.elim0 a b}
  refine (block z).induction w.runtime Fin.elim0 (X := X) ?_ 0 h
  intro r hr
  simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> intro ρ _
  · exact range_app z _ _ ρ
  · exact range_app z _ _ ρ
  · exact range_app z _ _ ρ

public theorem no_total (miss : Apart w.frame) : NoTotal (block z) := by
  obtain ⟨x, no⟩ := miss z.app.sym z.app.found
  rintro ⟨f, hf⟩
  obtain ⟨a, b, eq⟩ := only_app z _ (hf x)
  exact no a b eq

end Silmaril.Logic.Lem.Recursion.Examples.Out10.Proofs
