module

public import Silmaril.Proofs.Calculi.ForspControlCategory.Driver

/-! # Regions and the two entry conventions -/

public section
namespace Silmaril.Calculi.ForspControlCategory.Proofs

open ForspControl ForspTyped.Partial
open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Tm Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Eval)

variable {α Φ W : Type} {rel : Spec α Φ W} {input : Env α} {instr : Instr α Φ W}
  {A : Approx rel} {e : Bindings α Φ} {xs : Code α Φ} {s t : W} {x v : Value α}
  {k : Nat} {out : Store α Φ W} (H : Exact rel input instr)
include H

private theorem wrap (lib : Library e) (k : Nat) (v : Value α) (s : W) :
    To A ([callOp .inl] ++ List.replicate k (callOp .inr))
      ⟨e, box v :: xs, s⟩ ⟨e, box (transfer k v) :: xs, s⟩ := by
  induction k with
  | zero => exact op H (lib.prim _) (fun _ => Iff.rfl)
  | succ k ih =>
      rw [List.replicate_succ', ← List.append_assoc]
      exact ih.seq (op H (lib.prim _) (fun _ => Iff.rfl))

theorem correct (r : Region Φ) : Correct rel input instr r := by
  induction r with
  | br k a =>
      intro A env d e ctx xs s
      simp only [region, List.append_assoc]
      refine ((term_rule H a ctx xs s).chain (fun x t => (wrap H ctx.lib k x t).at)).effect ?_
      intro ys u
      constructor
      · rintro ⟨v, _, h, rfl, rfl⟩; exact ⟨(k, v), .br h, rfl⟩
      · rintro ⟨⟨_, _⟩, h, rfl⟩; cases h with | br h => exact ⟨_, _, h, rfl, rfl⟩
  | let₁ a _ ih =>
      intro A env d e ctx xs s
      refine ((term_rule H a ctx xs s).chain (fun x t =>
        bind₁ H ctx.lib x (ih A (ctx.bind x) xs t))).effect ?_
      intro ys u
      constructor
      · rintro ⟨_, _, h, z, k, rfl⟩; exact ⟨z, .let₁ h k, rfl⟩
      · rintro ⟨z, h, rfl⟩; cases h with | let₁ h k => exact ⟨_, _, h, z, k, rfl⟩
  | let₂ a _ ih =>
      intro A env d e ctx xs s
      refine ((term_rule H a ctx xs s).chain (fun v t =>
        unpair H ctx.lib v (fun x y => ih A ((ctx.bind x).bind y) xs t))).effect ?_
      intro ys u
      constructor
      · rintro ⟨v, _, h, k⟩
        cases v with
        | pair =>
            obtain ⟨z, k, rfl⟩ := k
            exact ⟨z, .let₂ h k, rfl⟩
        | atom | unit | inl | inr => exact k.elim
      · rintro ⟨z, h, rfl⟩; cases h with | let₂ h k => exact ⟨_, _, h, z, k, rfl⟩
  | case a _ _ il ir =>
      intro A env d e ctx xs s
      refine ((term_rule H a ctx xs s).chain (fun v t =>
        branches H ctx v (fun _ c => il A c xs t) (fun _ c => ir A c xs t))).effect ?_
      intro ys u
      constructor
      · rintro ⟨v, _, h, k⟩
        cases v with
        | inl => obtain ⟨z, k, rfl⟩ := k; exact ⟨z, .case_inl h k, rfl⟩
        | inr => obtain ⟨z, k, rfl⟩ := k; exact ⟨z, .case_inr h k, rfl⟩
        | atom | unit | pair => exact k.elim
      · rintro ⟨z, h, rfl⟩
        cases h with
        | case_inl h k | case_inr h k => exact ⟨_, _, h, z, k, rfl⟩
  | cfg _ _ _ ie ib =>
      intro A env d e ctx xs s
      refine ((ie A ctx xs s).chain (fun z _ =>
        loop_rule (k := z.1) (v := z.2) H ib ctx)).effect ?_
      intro ys u
      constructor
      · rintro ⟨_, _, h, z, k, rfl⟩; exact ⟨z, .cfg h k, rfl⟩
      · rintro ⟨z, h, rfl⟩; cases h with | cfg h k => exact ⟨(_, _), _, h, z, k, rfl⟩

theorem term_iff (a : Tm Φ) :
    denote rules rel (.list (term 0 a)) ⟨library, xs, s⟩ (.ok out) ↔
      ∃ v t, Isotope.LambdaSSA.Semantics.Tm.Eval instr input a s v t ∧
        out = ⟨library, box v :: xs, t⟩ := by
  constructor
  · intro h
    obtain ⟨he, v, hv, eq⟩ := (term_rule (A := full rel) H a initial xs s).back h
    exact ⟨v, _, hv, by cases out; cases he; cases eq; rfl⟩
  · rintro ⟨v, t, h, rfl⟩
    exact adequacy.mpr (term_sound H.supports h xs)

theorem region_iff (r : Region Φ) :
    denote rules rel (.list (region 0 r)) ⟨library, xs, s⟩ (.ok out) ↔
      ∃ k v t, Eval instr input r s k v t ∧ out = ⟨library, box (transfer k v) :: xs, t⟩ := by
  constructor
  · intro h
    obtain ⟨he, ⟨k, v⟩, hv, eq⟩ := (correct H r (full rel) initial xs s).back h
    exact ⟨k, v, _, hv, by cases out; cases he; cases eq; rfl⟩
  · rintro ⟨k, v, t, h, rfl⟩
    exact adequacy.mpr (region_sound H.supports h xs)

theorem entry_iff (r : Region Φ) :
    denote rules rel (.list (entry r)) ⟨library, box x :: xs, s⟩ (.ok out) ↔
      ∃ k v t, Eval instr (extend input x) r s k v t ∧
        out = ⟨library, box (transfer k v) :: xs, t⟩ := by
  have law := bind₁ H (initial (input := input)).lib x (correct H r (full rel) (initial.bind x) xs s)
  constructor
  · intro h
    obtain ⟨he, ⟨k, v⟩, hv, eq⟩ := law.back h
    exact ⟨k, v, _, hv, by cases out; cases he; cases eq; rfl⟩
  · rintro ⟨k, v, t, h, rfl⟩
    exact law.go ⟨rfl, (k, v), h, rfl⟩

end Silmaril.Calculi.ForspControlCategory.Proofs
