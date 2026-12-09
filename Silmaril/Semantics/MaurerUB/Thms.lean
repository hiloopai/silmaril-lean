module

public import Silmaril.Semantics.MaurerUB.Defs
public import Silmaril.Semantics.MaurerWP.Thms
import Silmaril.Proofs.Semantics.MaurerUB.Basic

/-! Execution and readout laws, including reflection of UB. -/

public section

namespace Silmaril.Semantics.MaurerUB

universe u

theorem Word.map_run {A B X Y : Type u} (m : MaurerWP.Model A X) (n : MaurerWP.Model B Y)
    (f : X → Y) (g : A → B) (h : ∀ a s, (m a s).map f = n (g a) (f s))
    (w : List A) (s : X) :
    (MaurerWP.run m w s).map f = MaurerWP.run n (w.map g) (f s) :=
  Proofs.Semantics.MaurerUB.map_run m n f g h w s

namespace Computer

variable (C : Computer.{u})

@[simp] theorem ofOperations_O (O : Set (C.State → Option C.State)) :
    (C.ofOperations O).O = O :=
  Set.ext fun f => ⟨fun ⟨o, e⟩ => e ▸ o.property, fun h => ⟨⟨f, h⟩, rfl⟩⟩

theorem total_step_injective (T : MaurerMachine.Computer.{u}) :
    Function.Injective (total T).step :=
  fun _ _ e => Subtype.ext (funext fun s => Option.some.inj (congrFun e s))

/-- The extensional total operation set is recovered without choosing an inverse. -/
theorem total_mem_iff (T : MaurerMachine.Computer.{u}) (f : T.State → T.State) :
    (fun s => some (f s)) ∈ (total T).O ↔ f ∈ T.O :=
  ⟨fun ⟨o, e⟩ => (show o.val = f from funext fun s => Option.some.inj (congrFun e s)) ▸ o.property,
   fun h => ⟨⟨f, h⟩, rfl⟩⟩

@[simp] theorem total_run (T : MaurerMachine.Computer.{u}) (w : List T.Op) (s : T.State) :
    (total T).run w s = some (T.run w s) :=
  MaurerWP.run_total T.step w s

theorem ub_append {v : List C.Op} {s : C.State} (h : C.run v s = none) (w : List C.Op) :
    C.run (v ++ w) s = none :=
  MaurerWP.run_append_none h w

end Computer

namespace Machine

variable (H : Machine.{u})

theorem run_eq (w : List H.A) (s : H.State) :
    H.run w s = H.computer.run (w.map H.op) s := by
  simpa [run, Computer.run] using
    Word.map_run H.step H.computer.step id H.op (fun _ _ => congrFun Option.map_id _) w s

theorem read_eq_iff (a : H.A) (t : H.State) (b : Bool) :
    H.read a t = b ↔ t.val (H.cell a) = H.encode b := by
  have h : t.val (H.cell a) = H.encode (H.read a t) := (H.reply_valid a t).choose_spec
  rw [h, H.encode_injective.eq_iff]

theorem reply_eq_iff (a : H.A) (s : H.State) (b : Bool) :
    H.reply a s = some b ↔ ∃ t, H.step a s = some t ∧ t.val (H.cell a) = H.encode b := by
  simp [reply, Option.map_eq_some_iff, read_eq_iff]

@[simp] theorem replyDecide_eq [DecidableEq H.computer.B] (a : H.A) (s : H.State) :
    H.replyDecide a s = H.reply a s := by
  simp [replyDecide, reply, ← read_eq_iff]

@[simp] theorem reply_none_iff (a : H.A) (s : H.State) :
    H.reply a s = none ↔ H.step a s = none := by simp [reply]

@[simp] theorem replies_none_iff (w : List H.A) (s : H.State) :
    H.replies w s = none ↔ H.run w s = none :=
  Proofs.Semantics.MaurerUB.replies_none_iff H w s

theorem replies_append (v w : List H.A) (s t : H.State) (h : H.run v s = some t) :
    H.replies (v ++ w) s =
      (H.replies v s).bind (fun bs => (H.replies w t).map (bs ++ ·)) :=
  Proofs.Semantics.MaurerUB.replies_append H v w s t h

theorem ub_append {v : List H.A} {s : H.State} (h : H.run v s = none) (w : List H.A) :
    H.run (v ++ w) s = none ∧ H.replies (v ++ w) s = none :=
  let r := MaurerWP.run_append_none h w
  ⟨r, (H.replies_none_iff _ _).mpr r⟩

variable (T : MaurerMachine.Machine.{u})

@[simp] theorem total_run (w : List T.A) (s : T.State) :
    (total T).run w s = some (T.run w s) :=
  MaurerWP.run_total T.step w s

@[simp] theorem total_reply (a : T.A) (s : T.State) :
    (total T).reply a s = some (T.reply a s) := rfl

@[simp] theorem total_replies (w : List T.A) (s : T.State) :
    (total T).replies w s = some (T.replies w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact congrArg (Option.map (T.reply a s :: ·)) (ih (T.step a s))

end Machine
end Silmaril.Semantics.MaurerUB
