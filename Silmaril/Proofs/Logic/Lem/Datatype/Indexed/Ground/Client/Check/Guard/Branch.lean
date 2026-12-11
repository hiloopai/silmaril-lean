module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Guard.Defs

/-! # Evaluation under branch assumptions -/

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Guard.Proofs
open Core Elaboration
variable {w v : World} {n d : Nat} {Γ : Context w.types v.types d}
  {ps : List (Tree v d)} {s u z : Tree w d} {s' u' : Tree v d}

theorem app {a b : Types w.types v.types} (f : Under Γ (a.arr b) ps s s') (t : Under Γ a ps u u') :
    Under Γ b ps (.app s u) (.app s' u') := by
  obtain ⟨f, g, rfl, rfl, ef⟩ := f
  obtain ⟨x, y, rfl, rfl, ex⟩ := t
  refine ⟨.app f x, .app g y, rfl, rfl, fun ρ h => ?_⟩
  change b.back (run v.runtime g ρ (run v.runtime y ρ)) = run w.runtime f (Γ.env ρ) (run w.runtime x (Γ.env ρ))
  rw [← ef ρ h, ← ex ρ h]
  exact congrArg (fun i => b.back (run v.runtime g ρ i)) (a.back.symm_apply_apply _).symm

variable {ids : Names w.types v.types n} {γ : Fin d → Shape n}
  (p : Step ids γ ps s) (y : Step ids γ (p.positive ++ ps) u) (b : Step ids γ p.negative z)
  (L : @Sugar.Library w.types _ w.runtime) (R : @Sugar.Library v.types _ v.runtime)
  (hp : p.shape = .bool) (hb : b.shape = y.shape)
  (Γ : Context w.types v.types d) (ctx : ∀ i, Γ.slot i = (γ i).types ids.maps)

include ctx hp hb in
theorem branch :
    let c := Binding.cond ids L R y.shape
    Under Γ (y.shape.types ids.maps) ps (iteTree c.src s u z) (iteTree c.dst p.term y.term b.term) := by
  have a := p.valid Γ ctx
  have e := b.valid Γ ctx
  rw [hp] at a; rw [hb] at e
  obtain ⟨ps', pt, hps, hpt, ep⟩ := a
  obtain ⟨ys, yt, hys, hyt, ey⟩ := y.valid Γ ctx
  obtain ⟨bs, bt, hbs, hbt, eb⟩ := e
  refine ⟨(letI := w.types; Pattern.branch L.data ps' ys bs), (letI := v.types; Pattern.branch R.data pt yt bt), ?_, ?_, ?_⟩
  · simp only [Binding.cond, ids.left, ← hps, ← hys, ← hbs]; rfl
  · simp only [Binding.cond, ids.right, ← hpt, ← hyt, ← hbt]; rfl
  intro ρ h
  have eq : run v.runtime pt ρ = run w.runtime ps' (Γ.env ρ) := ep ρ h
  unfold run at eq ⊢; erw [Sugar.eval_branch, Sugar.eval_branch, ← eq]
  split
  · rename_i hit
    erw [ite_eq_left hit]
    have trueAt : Holds v ρ p.term := ⟨pt, hpt, hit⟩
    exact ey ρ ((Known.cons trueAt (p.forces Γ ctx ρ trueAt)).append h)
  · rename_i miss
    erw [ite_eq_right miss]
    apply eb ρ
    unfold Step.negative
    split
    · rename_i lit
      have e : pt = .bool true := Term.erase_injective (hpt.trans (literal_eq lit))
      exact (miss (by rw [e]; rfl)).elim
    · exact h

include ctx hp in
theorem forces (ρ : @Env _ _ v.types Fin.elim0 Γ.dst)
    (hit : Holds v ρ (iteTree (Binding.cond ids L R y.shape).dst p.term y.term b.term)) :
    Known v ρ (consequent p y b) := by
  unfold consequent
  split
  · rename_i h
    have a := p.valid Γ ctx; rw [hp] at a
    have e := y.valid Γ ctx; rw [h.1] at e
    obtain ⟨_, t, _, ht, _⟩ := a
    obtain ⟨_, f, _, hf, _⟩ := e
    let x := (letI := v.types; Pattern.branch R.data t f (.bool false))
    have erase : x.erase = iteTree (Binding.cond ids L R y.shape).dst p.term y.term b.term := by
      rw [h.1, literal_eq h.2, ← ht, ← hf]; rfl
    have ok : run v.runtime x ρ = true := Holds.eval (erase.symm ▸ hit)
    unfold x run at ok; erw [Sugar.eval_branch] at ok
    split at ok
    · rename_i yes
      have tp : Holds v ρ p.term := ⟨t, ht, yes⟩
      have ty : Holds v ρ y.term := ⟨f, hf, ok⟩
      exact (Known.cons tp (p.forces Γ ctx ρ tp)).append (Known.cons ty (y.forces Γ ctx ρ ty))
    · contradiction
  · exact Known.nil

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Guard.Proofs
