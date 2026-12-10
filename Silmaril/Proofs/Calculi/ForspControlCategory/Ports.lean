module

public import Silmaril.Proofs.Calculi.ForspControlCategory.Regions
public import Silmaril.Calculi.ForspControlCategory.Ports.Defs

/-! # Routing and composition in the full store semantics -/

public section
namespace Silmaril.Calculi.ForspControlCategory.Proofs

open CategoryTheory ForspControl
open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Eval)

variable {α Φ W : Type} {rel : Spec α Φ W} {input : Env α} {instr : Instr α Φ W}
  {m n l : Nat} {a : Entries Φ m} {e : Bindings α Φ} {xs : Code α Φ} {s : W} {x : Value α}
  {p q : Program α Φ} {f : Arrow α W m n} {g : Arrow α W n l}

private theorem route (H : Exact rel input instr) (a : Entries Φ m) (i : Fin m)
    (ctx : Context input input 0 e) :
    Rule (full rel) (compile a).val ⟨e, box (transfer i.val x) :: xs, s⟩
      (atEnv e (exits xs (Eval instr (extend input x) (a i) s))) := by
  induction m generalizing e with
  | zero => exact i.elim0
  | succ m ih =>
      cases i using Fin.cases with
      | zero =>
          refine cases_tag (e' := put e .test (box (.inl x))) H ctx.lib true x ?_
          exact bind₁ H (ctx.test _).lib x (correct H (a 0) (full rel) ((ctx.test _).bind x) xs s)
      | succ i =>
          exact cases_tag H ctx.lib false _ (ih (fun i => a i.succ) i (ctx.test _))

theorem compile_realizes (H : Exact rel input instr) (ha : Bounded input instr a n) :
    Realizes rel (compile a) (sourceRel input instr a n) := by
  rintro xs ⟨i, x, s⟩ out
  have law := route (xs := xs) (s := s) (x := x) H a i initial
  constructor
  · intro h
    obtain ⟨he, ⟨k, v⟩, hv, eq⟩ := law.back h
    exact ⟨(⟨k, ha _ _ _ _ _ _ hv⟩, v, out.world), hv, by cases out; cases he; cases eq; rfl⟩
  · rintro ⟨⟨j, y, t⟩, h, rfl⟩
    exact law.go ⟨rfl, (j.val, y), h, rfl⟩

theorem frame_injective (xs : Code α Φ) : Function.Injective (frame (m := m) (W := W) xs) := by
  rintro ⟨⟨i, _⟩, x, s⟩ ⟨⟨j, _⟩, y, t⟩ eq
  simp only [frame, Forsp.Store.mk.injEq, List.cons.injEq, box, Forsp.Obj.data.injEq,
    Data.val.injEq, true_and, and_true] at eq
  obtain ⟨h, rfl⟩ := eq
  have := congrArg decode h
  simp only [decode_transfer, Option.some.injEq, Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  rfl

theorem realizes_eq (h : Realizes rel p f) : targetRel rel p m n = f := by
  apply RelCat.Hom.ext
  apply Set.ext
  rintro ⟨i, j⟩
  change ForspCategory.denote rules rel p (frame [] i) (.ok (frame [] j)) ↔ _
  rw [h]
  constructor
  · rintro ⟨y, hy, eq⟩
    exact (frame_injective [] eq).symm ▸ hy
  · exact fun hj => ⟨j, hj, rfl⟩

theorem realizes_skip : Realizes rel .skip (𝟙 (Port α W m)) := by
  intro xs i out
  constructor
  · exact fun h => ⟨i, rfl, Except.ok.inj h⟩
  · rintro ⟨_, rfl, rfl⟩
    rfl

theorem realizes_seq (hp : Realizes rel p f) (hq : Realizes rel q g) :
    Realizes rel (p.seq q) (f ≫ g) := by
  intro xs i out
  erw [ForspCategory.denote_seq rules rel p q, seq_ok]
  constructor
  · rintro ⟨y, h, k⟩
    obtain ⟨j, hj, rfl⟩ := (hp xs i y).mp h
    obtain ⟨o, ho, eq⟩ := (hq xs j out).mp k
    exact ⟨o, ⟨j, hj, ho⟩, eq⟩
  · rintro ⟨o, ⟨j, hj, ho⟩, eq⟩
    exact ⟨frame xs j, (hp xs i _).mpr ⟨j, hj, rfl⟩, (hq xs j out).mpr ⟨o, ho, eq⟩⟩

end Silmaril.Calculi.ForspControlCategory.Proofs
