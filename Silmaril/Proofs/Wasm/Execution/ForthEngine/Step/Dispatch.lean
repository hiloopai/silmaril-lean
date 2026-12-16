module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Safety
import Silmaril.Wasm.Execution.ForthEngine.Thms

/-! Balanced opcode lookup and preservation of allocated stack space. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Proofs

theorem choices_pick (tag : Cell) : choices.pick tag = Op.decode tag := by
  by_cases h : tag.toNat < 28
  · have small : ∀ i : Fin 28, choices.pick (BitVec.ofNat 32 i.val) =
        Op.decode (BitVec.ofNat 32 i.val) := by decide
    simpa using small ⟨tag.toNat, h⟩
  · have invalid : Op.decode tag = none := by
      cases hd : Op.decode tag with
      | none => rfl
      | some o =>
        have lt : o.tag.toNat < 28 := by cases o <;> decide
        rw [(Op.decode_eq_some_iff tag o).mp hd] at lt
        contradiction
    rw [invalid]
    simp [choices, Choice.pick, h, show ¬ tag.toNat < 16 by omega,
      show ¬ tag.toNat < 23 by omega, show ¬ tag.toNat < 26 by omega]

private theorem choice_plan (tree : Choice) (b : Bounds) (im : Image) :
    (tree.command b).plan im [] =
      match tree.pick (im (.slot .op (im (.hdr .pc)))) with
      | some op => (instruction b op).plan im []
      | none => .done .badOp := by
  induction tree with
  | leaf _ | invalid => rfl
  | split cut l r il ir =>
    by_cases h : (im (.slot .op (im (.hdr .pc)))).toNat < cut.toNat <;>
      simp [Choice.command, Cmd.plan, Rel.test, Term.eval, pc, Choice.pick, h, il, ir]

theorem stepCmd_plan (b : Bounds) (im : Image) : (stepCmd b).plan im [] = stepPlan b im := by
  by_cases h : (im (.hdr .pc)).toNat < (im (.hdr .len)).toNat <;>
    simp [h, stepCmd, target, Cmd.plan, Rel.test, Term.eval, pc, len,
      choice_plan, choices_pick, stepPlan]
  rfl

variable {im : Image} {pages : Nat} {b : Bounds} {args : List Cell}
  {need : Option Cell} {ws : List (Loc × Cell)}

/-- Only length and depth writes can invalidate the live-slot invariant. -/
private def countFits (pages : Nat) : Loc × Cell → Prop
  | (.slot .., _) | (.hdr .pc, _) => True
  | (.hdr _, v) => v.toNat < pages * 4096

private def writesFit (pages : Nat) : List (Loc × Cell) → Prop
  | [] => True
  | w :: ws => countFits pages w ∧ writesFit pages ws

private theorem writes_live (live : Live im pages) (h : writesFit pages ws) :
    Live (applyWrites im ws) pages := by
  induction ws generalizing im with
  | nil => exact live
  | cons w ws ih =>
    obtain ⟨head, tail⟩ := h
    apply ih _ tail
    rcases w with ⟨loc, v⟩
    cases live
    cases loc with
    | slot _ _ => constructor <;> simp [Image.put] <;> assumption
    | hdr hdr =>
      cases hdr <;> simp only [countFits] at head <;>
        constructor <;> simp [Image.put] <;> assumption

private def Preserves (pages : Nat) : Plan → Prop
  | .commit need ws => (∀ i, need = some i → Room.required i ≤ pages) → writesFit pages ws
  | _ => True

private theorem commit_live {p : Plan} (hp : Preserves pages p) (live : Live im pages)
    (h : p = .commit need ws) (space : ∀ i, need = some i → Room.required i ≤ pages) :
    Live (applyWrites im ws) pages := by
  subst p
  exact writes_live live (hp space)

private theorem successor {v : Cell} (h : Room.required v ≤ pages) :
    (v + 1).toNat < pages * 4096 := by
  unfold Room.required at h
  rw [BitVec.toNat_add]
  change (v.toNat + 1) % 4294967296 < _
  omega

private theorem predecessor {v : Cell} (h : 0 < v.toNat) (hv : v.toNat < pages * 4096) :
    (v - 1).toNat < pages * 4096 := by
  rw [BitVec.toNat_sub_of_le (show (1 : Cell) ≤ v from h)]
  omega

private theorem push_preserves (v : Term) (tail : List Write)
    (ht : writesFit pages (snapshot im args tail)) :
    Preserves pages ((pushCell b v tail).plan im args) := by
  simp only [pushCell, Cmd.plan]
  split
  · intro space
    have inc := successor (space (im (.hdr .sp)) rfl)
    exact ⟨trivial, inc, ht⟩
  · trivial

private theorem test_preserves {op x y yes no}
    (l : Preserves pages (Cmd.plan im args yes)) (r : Preserves pages (Cmd.plan im args no)) :
    Preserves pages ((Cmd.test op x y yes no).plan im args) := by
  simp only [Cmd.plan]
  split <;> assumption

private theorem require_preserves {n : Cell} {body : Cmd} (hn : 0 < n.toNat)
    (k : 0 < (im (.hdr .sp)).toNat → Preserves pages (body.plan im args)) :
    Preserves pages ((require n body).plan im args) := by
  simp only [require, Cmd.plan]
  split
  · trivial
  · rename_i h
    change ¬ decide ((im (.hdr .sp)).toNat < n.toNat) = true at h
    simp at h
    exact k (by omega)

private theorem reduce_preserves (live : Live im pages) {v : Term} (h : 0 < (im (.hdr .sp)).toNat) :
    Preserves pages ((reduce v).plan im args) := by
  intro _
  exact ⟨trivial, predecessor h live.data, trivial, trivial⟩

private theorem pop_preserves (live : Live im pages) (v : Term) (h : 0 < (im (.hdr .sp)).toNat) :
    Preserves pages ((Cmd.commit none [pop, (.hdr .pc, v)]).plan im []) :=
  fun _ => ⟨predecessor h live.data, trivial, trivial⟩

private theorem binary_preserves (live : Live im pages) (op : Bin) :
    Preserves pages ((binary op).plan im args) :=
  require_preserves (n := 2) (by decide) (fun h => reduce_preserves live h)

private theorem flag_preserves (live : Live im pages) (op : Rel) :
    Preserves pages ((flag op).plan im args) :=
  require_preserves (n := 2) (by decide) (fun h =>
    test_preserves (reduce_preserves live h) (reduce_preserves live h))

private theorem push_advance (v : Term) : Preserves pages ((pushCell b v [advance]).plan im args) :=
  push_preserves _ _ ⟨trivial, trivial⟩

private theorem instruction_preserves (live : Live im pages) (op : Op) :
    Preserves pages ((instruction b op).plan im []) := by
  cases op with
  | halt | builtin => trivial
  | lit => exact push_advance imm
  | dup | over => exact require_preserves (by decide) (fun _ => push_advance _)
  | zeroEq =>
    exact require_preserves (n := 1) (by decide) fun _ =>
      test_preserves (fun _ => ⟨trivial, trivial, trivial⟩) (fun _ => ⟨trivial, trivial, trivial⟩)
  | nip => exact require_preserves (n := 2) (by decide) (fun h => reduce_preserves live h)
  | tuck =>
    exact require_preserves (n := 2) (by decide) fun _ =>
      push_preserves _ _ ⟨trivial, trivial, trivial, trivial⟩
  | twoDup =>
    apply require_preserves (n := 2) (by decide)
    intro _
    refine test_preserves ?_ trivial
    intro space
    exact ⟨trivial, trivial, successor (space (im (.hdr .sp) + 1) rfl), trivial, trivial⟩
  | twoDrop =>
    simp only [instruction, require, Cmd.plan]
    split
    · trivial
    · rename_i ok
      have hn : (2 : Cell) ≤ im (.hdr .sp) :=
        Nat.le_of_not_gt fun h => ok (decide_eq_true h)
      have bound : (im (.hdr .sp) - 2).toNat < pages * 4096 := by
        rw [BitVec.toNat_sub_of_le hn]
        exact Nat.lt_of_le_of_lt (Nat.sub_le ..) live.data
      exact fun _ => ⟨bound, trivial, trivial⟩
  | add | sub | mul | and | or | xor => exact binary_preserves live _
  | eq | lt => exact flag_preserves live _
  | div =>
    apply require_preserves (n := 2) (by decide)
    intro h
    exact test_preserves trivial
      (test_preserves (test_preserves trivial (reduce_preserves live h)) (reduce_preserves live h))
  | mod =>
    exact require_preserves (n := 2) (by decide) (fun h =>
      test_preserves trivial (reduce_preserves live h))
  | drop =>
    exact require_preserves (n := 1) (by decide) (pop_preserves live (next pc))
  | swap | rot =>
    apply require_preserves (by decide)
    intro _ _
    simp [snapshot, writesFit, countFits, putCell, advance, Dest.eval]
  | jump => exact test_preserves (fun _ => ⟨trivial, trivial⟩) trivial
  | jz =>
    apply require_preserves (n := 1) (by decide)
    intro h
    exact test_preserves (test_preserves (pop_preserves live imm h) trivial)
      (pop_preserves live (next pc) h)
  | call =>
    refine test_preserves (test_preserves ?_ trivial) trivial
    intro space
    exact ⟨trivial, successor (space (im (.hdr .rp)) rfl), trivial, trivial⟩
  | ret =>
    simp only [instruction, Cmd.plan]
    split
    · trivial
    · rename_i h
      change ¬ (im (.hdr .rp) == 0) = true at h
      have pos : 0 < (im (.hdr .rp)).toNat :=
        Nat.pos_of_ne_zero (fun e => h (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq e)))
      refine test_preserves ?_ trivial
      intro _
      exact ⟨predecessor pos live.returns, trivial, trivial⟩

theorem stepPlan_live (live : Live im pages) (h : stepPlan b im = .commit need ws)
    (space : ∀ i, need = some i → Room.required i ≤ pages) :
    Live (applyWrites im ws) pages := by
  apply commit_live _ live h space
  unfold stepPlan
  split
  · split
    · exact instruction_preserves live _
    · trivial
  · trivial

theorem appendCmd_live (live : Live im pages) (h : (appendCmd b).plan im args = .commit need ws)
    (space : ∀ i, need = some i → Room.required i ≤ pages) :
    Live (applyWrites im ws) pages := by
  apply commit_live _ live h space
  refine test_preserves ?_ trivial
  intro grant
  exact ⟨trivial, trivial, successor (grant (im (.hdr .len)) rfl), trivial⟩

theorem pushCmd_live (live : Live im pages) (h : (pushCmd b).plan im args = .commit need ws)
    (space : ∀ i, need = some i → Room.required i ≤ pages) :
    Live (applyWrites im ws) pages :=
  commit_live (push_preserves _ [] trivial) live h space

theorem resetCmd_live (live : Live im pages) (h : resetCmd.plan im args = .commit need ws) :
    Live (applyWrites im ws) pages := by
  cases h
  have z : (0 : Cell).toNat < pages * 4096 := Nat.lt_of_le_of_lt (Nat.zero_le _) live.code
  exact writes_live live ⟨trivial, z, z, z, trivial⟩

theorem enterCmd_live (live : Live im pages) (h : enterCmd.plan im args = .commit need ws) :
    Live (applyWrites im ws) pages := by
  simp only [enterCmd, target, Cmd.plan] at h
  split at h <;> cases h
  have z : (0 : Cell).toNat < pages * 4096 := Nat.lt_of_le_of_lt (Nat.zero_le _) live.code
  exact writes_live live ⟨trivial, z, trivial⟩

end Silmaril.Wasm.Execution.ForthEngine.Step.Proofs
