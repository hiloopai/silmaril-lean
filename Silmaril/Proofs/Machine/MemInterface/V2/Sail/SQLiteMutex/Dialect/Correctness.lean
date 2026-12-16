module

public import Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Dialect.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Dialect.Proofs

open Silmaril.SSA SimpleProfiles

variable {d : SimpleProfiles.Dialect} {I : Interface.{0, 0}} {T S E A : Type}
  {f : Lower d I} {H : Control.Handler I T E S} {env : S → S → Prop}
  {t : T} {s u : S} {es : List E} {q : Tree d A} {v : A}

private theorem sound (h : Eval f H env t q s es v u) :
    Visible.Runs ((program f t).run H env) (q, s) es (.done v, u) := by
  induction h with
  | done => exact ⟨[], .refl, rfl⟩
  | @env q s u es v w he _ ih =>
    obtain ⟨zs, hz, eq⟩ := ih
    exact ⟨.env :: zs, .stepL (s2 := (q, u)) ⟨rfl, he⟩ hz, eq⟩
  | ask h dec _ ih =>
    obtain ⟨zs, hz, eq⟩ := ih
    exact ⟨.effect t _ :: zs, .stepL ⟨_, _, ⟨rfl, .ask _ _ _ _ _ dec⟩, h⟩ hz,
      congrArg (List.cons _) eq⟩

private theorem complete {x y : Tree d A × S} {zs}
    (run : ((program f t).run H env).MTr x zs y) (endAt : y.1 = .done v) :
    Eval f H env t x.1 x.2 (Visible.events zs) v y.2 := by
  induction run with
  | refl => rw [endAt]; exact .done ..
  | @stepL x z mid zs y h _ ih =>
    have tail := ih endAt
    cases z with
    | silent _ => exact h.1.elim
    | env => rw [h.1]; exact .env h.2 tail
    | effect i e =>
      obtain ⟨q, s⟩ := x
      obtain ⟨q', u⟩ := mid
      obtain ⟨c, r, ⟨rfl, issue⟩, h⟩ := h
      cases issue with
      | ask _ _ _ _ _ dec => exact .ask h dec tail

theorem eval_iff : Eval f H env t q s es v u ↔
    Visible.Runs ((program f t).run H env) (q, s) es (.done v, u) := by
  refine ⟨sound, ?_⟩
  rintro ⟨zs, run, rfl⟩
  exact complete run rfl

private theorem control_put (c : MemoryDialects.Control) (a : State Nat) (k) (b) :
    control c (a.put k b) =
      { control c a with lock := Function.update (control c a).lock k (lock b) } := by
  unfold control
  rw [map_slot]

theorem protocol (c : MemoryDialects.Control) {a : State Nat} {i : Nat}
    (live : (c.thread i).live) (e : Edit a i) :
    match lifecycle e with
    | none => control c e.apply = control c a
    | some op => (control c a).step i op = .ok (control c e.apply) := by
  cases e with
  | keep => rfl
  | depth k _ n h =>
    change control c (a.put k _) = control c a
    rw [control_put]
    have eq : lock (.held (.dynamic true) i n) = (control c a).lock k := by
      simp [control, h, lock]
    rw [eq, Function.update_eq_self]
  | create r h =>
    change (control c a).step i (.newLock a.next) =
      .ok (control c (a.put a.next (.idle (.dynamic r))))
    rw [control_put]
    simp [MemoryDialects.Control.step, control, live, h, lock]
  | retire k _ h | acquire k _ h | release k _ h =>
    simp only [lifecycle, Edit.apply, control_put]
    simp [MemoryDialects.Control.step, control, live, h, lock]

end Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Dialect.Proofs
