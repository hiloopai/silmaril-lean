module

public import Silmaril.Machine.MemInterface.Partial.Thms

/-!
# Conflicts, compatible joins and backward composition

The caller expects a bit. The target offers a bit-producing command
and a command returning unit.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.Interface.PartialHom.Examples

open CategoryTheory

abbrev caller : Interface := ⟨Unit, fun _ => Bool⟩
abbrev target : Interface := ⟨Bool, fun d => if d then Bool else Unit⟩

/-- The two request graphs conflict even though both reply graphs are empty. -/
theorem request_conflict :
    ¬ ∃ u : PartialHom caller target, requestOnly () true ≤ u ∧ requestOnly () false ≤ u := by
  rintro ⟨u, h, k⟩
  exact Bool.noConfusion (u.request_unique (requestOnly_le_iff.mp h) (requestOnly_le_iff.mp k))

/-- Send the bit-producing command, then apply `k` to its reply. -/
def send (k : Bool → Bool) : PartialHom caller target :=
  ofHom ⟨fun _ => true, fun _ b => k b⟩

@[simp] theorem reply_send (k : Bool → Bool) (b a : Bool) :
    (send k).reply () true b a ↔ k b = a := by
  simp [send, ofHom]

/-- Identical request graphs can disagree on the output for a single reply. -/
theorem reply_conflict :
    ¬ ∃ u, send id ≤ u ∧ send Bool.not ≤ u := by
  rintro ⟨u, h, k⟩
  exact Bool.noConfusion (u.reply_unique (h.2 ((reply_send id true true).2 rfl))
    (k.2 ((reply_send Bool.not true false).2 rfl)))

/-- Their meet retains the request and adapts no replies, even though
both indexed reply types are inhabited. -/
theorem meet_eq_requestOnly :
    send id ⊓ send Bool.not = requestOnly () true := by
  apply ext
  · rintro ⟨⟩ d; simp [send, eq_comm]
  · rintro ⟨⟩ (_ | _) b a <;> cases b <;> cases a <;> simp [send, ofHom]

/-- Intersecting with a constant adapter keeps just one reply input. -/
def keep (bit : Bool) : PartialHom caller target := send id ⊓ send (fun _ => bit)

theorem reply_keep (bit b a : Bool) : (keep bit).reply () true b a ↔ b = a ∧ bit = a := by
  simp [keep]

theorem keep_compatible : Compatible (keep false) (keep true) :=
  compatible_of_le inf_le_left inf_le_left

/-- The two disjoint reply domains together recover the total adapter. -/
theorem union_keep : union (keep false) (keep true) keep_compatible = send id := by
  apply ext
  · rintro ⟨⟩ d; simp [keep, send]
  · rintro ⟨⟩ (_ | _) b a <;> cases b <;> cases a <;> simp [keep, send, ofHom]

def flip : caller ⟶ caller := ⟨id, fun _ => Bool.not⟩

def flipThenKeep : toPartial.obj caller ⟶ toPartial.obj target :=
  toPartial.map flip ≫ keep true

/-- On the way back, `keep true` first rejects false, then `flip` negates
the surviving true bit. -/
theorem reply_flipThenKeep (b a : Bool) :
    flipThenKeep.reply () true b a ↔ b = true ∧ a = false := by
  change ((ofHom flip).comp (keep true)).reply () true b a ↔ _
  cases a <;> simp [reply_comp, keep, send, ofHom, flip]

end Silmaril.Machine.MemInterface.Interface.PartialHom.Examples
