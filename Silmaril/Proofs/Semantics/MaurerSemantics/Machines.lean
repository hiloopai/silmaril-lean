module

public import Silmaril.Semantics.MaurerSemantics.Machines.Defs
import Silmaril.Semantics.MaurerUB.Thms
import Silmaril.Semantics.MaurerSemantics.Thms

public section

namespace Silmaril.Semantics.MaurerSemantics.Proofs

open MaurerWP Operational

theorem projection {α β σ τ : Type*} (m : Model α σ) (n : Model β τ)
    (f : σ → τ) (g : α → β) (h : ∀ a s, (m a s).map f = n (g a) (f s)) :
    Projection (lts m) (lts n) (mapConfig f g) g := by
  constructor
  · rintro ⟨w, s⟩ a ⟨q, t⟩ ⟨rfl, step⟩
    exact ⟨rfl, (h a s).symm.trans (congrArg (Option.map f) step)⟩
  · rintro ⟨w, s⟩ b ⟨q, y⟩ ⟨word, step⟩
    cases w with
    | nil => cases word
    | cons a w =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj word
      obtain ⟨t, edge, rfl⟩ := Option.map_eq_some_iff.mp ((h a s).trans step)
      exact ⟨a, (w, t), ⟨rfl, edge⟩, rfl, rfl⟩

theorem refines_iff {α β σ : Type*} (m : Model α σ) (n : Model β σ)
    (w : List α) (v : List β) (s t : σ) :
    (program m).Refines (w, s) (program n) (v, t) ↔ run m w s = run n v t := by
  constructor
  · rintro ⟨bad, ret⟩
    cases h : run m w s with
    | none => exact ((MaurerSemantics.ub_iff n v t).mp (bad ((MaurerSemantics.ub_iff m w s).mpr h))).symm
    | some x => exact ((returns_iff n v t x).mp (ret ((returns_iff m w s x).mpr h))).symm
  · intro h
    constructor
    · simp only [HasOpSem.UBRefines, MaurerSemantics.ub_iff, h, imp_self]
    · intro o
      change (program m).May (w, s) o → (program n).May (v, t) o
      simp only [MaurerSemantics.may_iff, h, imp_self]

variable (H : MaurerUB.Machine)

theorem withRepliesDecide_eq [DecidableEq H.computer.B] :
    withRepliesDecide H = withReplies H := by
  funext a x
  unfold withRepliesDecide withReplies
  cases H.step a x.1 with
  | none => rfl
  | some t => simp [← H.read_eq_iff]

theorem run_withReplies (w : List H.A) (s : H.State) (log : List Bool) :
    run (withReplies H) w (s, log) =
      (H.run w s).bind (fun t => (H.replies w s).map (fun bs => (t, log ++ bs))) := by
  induction w generalizing s log with
  | nil => simp [MaurerUB.Machine.run, MaurerUB.Machine.replies]
  | cons a w ih =>
    cases h : H.step a s with
    | none => simp [run_cons, withReplies, MaurerUB.Machine.run, h]
    | some t =>
      simp [run_cons, withReplies, h, ih, MaurerUB.Machine.run, MaurerUB.Machine.replies,
        Option.map_map, Function.comp_def]

theorem submodel_withReplies_iff (m n : Model H.computer.Op H.State) :
    Submodel (withReplies (H.withStep m)) (withReplies (H.withStep n)) ↔
      Submodel (H.withStep m).step (H.withStep n).step := by
  constructor
  · intro h a s t step
    have e := h a (s, []) (t, [(H.withStep m).read a t]) (by simp [withReplies, step])
    obtain ⟨x, edge, pair⟩ := Option.map_eq_some_iff.mp e
    exact (Prod.mk.inj pair).1 ▸ edge
  · intro h a x y step
    obtain ⟨t, edge, rfl⟩ := Option.map_eq_some_iff.mp step
    exact Option.map_eq_some_iff.mpr ⟨t, h a x.1 t edge, rfl⟩

end Silmaril.Semantics.MaurerSemantics.Proofs
