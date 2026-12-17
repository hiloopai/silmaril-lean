module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Safety
import Silmaril.Wasm.Execution.ForthEngine.Room.Thms

/-! Guarded access to the resident code and stacks. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Proofs

variable {im : Image} {args : List Cell} {pages more : Nat} {b : Bounds}

private theorem slot_mono {l : Lane} {i : Cell} (fit : (Loc.slot l i).fits pages)
    (hm : pages ≤ more) : (Loc.slot l i).fits more :=
  (Room.slot_fits_iff ..).mpr (Nat.le_trans ((Room.slot_fits_iff ..).mp fit) hm)

private theorem term_mono {t : Term} (ht : t.safe im args pages) (hm : pages ≤ more) :
    t.safe im args more := by
  induction t with
  | const _ | arg _ | hdr _ => exact ht
  | slot l idx ih => exact ⟨ih ht.1, slot_mono ht.2 hm⟩
  | bin op x y ix iy => exact ⟨ix ht.1, iy ht.2.1, ht.2.2⟩

private theorem dest_mono {d : Dest} (hd : d.safe im args pages) (hm : pages ≤ more) :
    d.safe im args more := by
  cases d with
  | hdr _ => exact hd
  | slot _ _ => exact ⟨term_mono hd.1 hm, slot_mono hd.2 hm⟩

private theorem writes_mono {ws : List Write} (hw : WritesSafe im args pages ws) (hm : pages ≤ more) :
    WritesSafe im args more ws := fun w mem =>
  ⟨dest_mono (hw w mem).1 hm, term_mono (hw w mem).2 hm⟩

private theorem fits_after (l : Lane) (i : Cell) : (Loc.slot l i).fits (max pages (Room.required i)) :=
  (Room.slot_fits_iff ..).mpr (Nat.le_max_right _ _)

private theorem cons {ws : List Write} {w : Write} (d : w.1.safe im args pages)
    (v : w.2.safe im args pages) (tail : WritesSafe im args pages ws) :
    WritesSafe im args pages (w :: ws) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · exact ⟨d, v⟩
  · exact tail t h

private theorem nil : WritesSafe im args pages [] := by simp [WritesSafe]

private theorem next_safe {h : Header} : (next (.hdr h)).safe im args pages :=
  ⟨trivial, trivial, trivial⟩

private theorem back_safe {h : Header} {i : Cell} : (back (.hdr h) i).safe im args pages :=
  ⟨trivial, trivial, trivial⟩

private theorem adv : WritesSafe im args pages [advance] :=
  cons trivial next_safe nil

private theorem safe_target {t : Term} {body : Cmd} (safe : t.safe im args pages)
    (h : (t.eval im args).toNat < (im (.hdr .len)).toNat → body.safe im args pages) :
    (target t body).safe im args pages := by
  refine ⟨safe, trivial, ?_⟩
  split
  · rename_i ok; exact h (of_decide_eq_true ok)
  · trivial

private theorem safe_require {n : Cell} {body : Cmd}
    (h : n.toNat ≤ (im (.hdr .sp)).toNat → body.safe im args pages) :
    (require n body).safe im args pages := by
  refine ⟨trivial, trivial, ?_⟩
  split
  · trivial
  · rename_i ok
    apply h
    exact Nat.le_of_not_gt (fun lt => ok (decide_eq_true lt))

private theorem safe_push {v : Term} {tail : List Write} (hb : b.valid)
    (hv : v.safe im args pages) (ht : WritesSafe im args pages tail) :
    (pushCell b v tail).safe im args pages := by
  refine ⟨trivial, trivial, ?_⟩
  split
  · rename_i h
    have ok : (im (.hdr .sp)).toNat < b.data.toNat := of_decide_eq_true h
    have hm := Nat.le_max_left pages (Room.required (im (.hdr .sp)))
    exact ⟨trivial, Nat.lt_of_lt_of_le ok hb.2.1,
      cons ⟨trivial, fits_after ..⟩ (term_mono hv hm)
        (cons trivial next_safe (writes_mono ht hm))⟩
  · trivial

theorem reset_safe (im : Image) (pages : Nat) : resetCmd.safe im [] pages := by
  simp [resetCmd, Cmd.safe, WritesSafe, Dest.safe, Term.safe]

theorem append_safe (hb : b.valid) (op arg : Cell) : (appendCmd b).safe im [op, arg] pages := by
  refine ⟨trivial, trivial, ?_⟩
  split
  · rename_i h
    have ok : (im (.hdr .len)).toNat < b.code.toNat := of_decide_eq_true h
    refine ⟨trivial, Nat.lt_of_lt_of_le ok hb.1, ?_⟩
    refine cons ⟨trivial, fits_after ..⟩ (Nat.zero_lt_succ _) ?_
    refine cons ⟨trivial, fits_after ..⟩ (Nat.lt_succ_self _) ?_
    exact cons trivial next_safe nil
  · trivial

theorem push_safe (hb : b.valid) (x : Cell) : (pushCmd b).safe im [x] pages :=
  safe_push hb (Nat.zero_lt_succ _) nil

theorem enter_safe (im : Image) (pages : Nat) (dest : Cell) : enterCmd.safe im [dest] pages :=
  safe_target (Nat.zero_lt_succ _) fun _ => cons trivial (Nat.zero_lt_succ _) (cons trivial trivial nil)

theorem peek_safe (live : Live im pages) {i : Cell} (hi : i.toNat < (im (.hdr .sp)).toNat) :
    peekCell.safe im [i] pages := by
  refine ⟨⟨back_safe, Nat.zero_lt_succ _, trivial⟩, ?_⟩
  change (Loc.slot .data (im (.hdr .sp) - 1 - i)).fits pages
  rw [Loc.slot_fits_iff, BitVec.toNat_sub, BitVec.toNat_sub]
  have one : (1 : Cell).toNat = 1 := rfl
  have := live.data
  omega

private theorem safe_cell (live : Live im pages) {n : Cell} (hn : 0 < n.toNat)
    (h : n.toNat ≤ (im (.hdr .sp)).toNat) : (cell n).safe im [] pages := by
  refine ⟨back_safe, ?_⟩
  change (Loc.slot .data (im (.hdr .sp) - n)).fits pages
  rw [Loc.slot_fits_iff, BitVec.toNat_sub]
  have := live.data
  omega

private theorem top (live : Live im pages) (h : 1 ≤ (im (.hdr .sp)).toNat) :
    (cell 1).safe im [] pages := safe_cell live (by decide) h

private theorem second (live : Live im pages) (h : 2 ≤ (im (.hdr .sp)).toNat) :
    (cell 2).safe im [] pages := safe_cell live (by decide) h

private theorem safe_reduce (live : Live im pages) (h : 2 ≤ (im (.hdr .sp)).toNat)
    {v : Term} (hv : v.safe im [] pages) : (reduce v).safe im [] pages :=
  cons (second live h) hv (cons trivial back_safe adv)

private theorem safe_binary (live : Live im pages) {op : Bin}
    (h : ∀ x y, op.allowed x y) : (binary op).safe im [] pages := by
  refine safe_require fun h₂ => ?_
  change 2 ≤ (im (.hdr .sp)).toNat at h₂
  exact safe_reduce live h₂ ⟨second live h₂, top live (by omega), h ..⟩

private theorem safe_test {op : Rel} {x y : Term} {a b : Cmd} (hx : x.safe im [] pages)
    (hy : y.safe im [] pages) (ha : a.safe im [] pages) (hb : b.safe im [] pages) :
    (Cmd.test op x y a b).safe im [] pages := by
  refine ⟨hx, hy, ?_⟩
  split <;> assumption

private theorem safe_eq {x : Term} {k : Cell} {a b : Cmd}
    (hx : x.safe im [] pages) (ha : x.eval im [] = k → a.safe im [] pages)
    (hb : x.eval im [] ≠ k → b.safe im [] pages) :
    (Cmd.test .eq x (.const k) a b).safe im [] pages := by
  refine ⟨hx, trivial, ?_⟩
  split
  · rename_i eq; exact ha (beq_iff_eq.mp eq)
  · rename_i ne; exact hb (fun eq => ne (beq_iff_eq.mpr eq))

private theorem safe_flag (live : Live im pages) (op : Rel) : (flag op).safe im [] pages := by
  refine safe_require fun h₂ => ?_
  change 2 ≤ (im (.hdr .sp)).toNat at h₂
  exact safe_test (second live h₂) (top live (by omega))
    (safe_reduce live h₂ trivial) (safe_reduce live h₂ trivial)

private theorem safe_quotient (live : Live im pages) : quotient.safe im [] pages := by
  refine safe_require fun h₂ => ?_
  change 2 ≤ (im (.hdr .sp)).toNat at h₂
  have hx := second live h₂
  have hy := top live (by omega)
  refine safe_eq hy (fun _ => trivial) fun hn => ?_
  refine safe_eq hx (fun _ => ?_) fun hmin => ?_
  · refine safe_eq hy (fun _ => trivial) fun hneg => ?_
    exact safe_reduce live h₂ ⟨hx, hy, hn, fun h => hneg h.2⟩
  · exact safe_reduce live h₂ ⟨hx, hy, hn, fun h => hmin h.1⟩

private theorem safe_return (live : Live im pages) :
    (instruction b .ret).safe im [] pages := by
  refine safe_eq trivial (fun _ => trivial) fun hn => ?_
  change im (.hdr .rp) ≠ 0 at hn
  have pos : 0 < (im (.hdr .rp)).toNat := by
    apply Nat.pos_of_ne_zero
    exact fun h => hn (BitVec.eq_of_toNat_eq h)
  have hr : (Term.slot .ret (back rp 1)).safe im [] pages := by
    refine ⟨back_safe, ?_⟩
    change (Loc.slot .ret (im (.hdr .rp) - 1)).fits pages
    rw [Loc.slot_fits_iff, BitVec.toNat_sub]
    have one : (1 : Cell).toNat = 1 := rfl
    have := live.returns
    omega
  exact safe_target hr fun _ => cons trivial back_safe (cons trivial hr nil)

private theorem safe_call (hb : b.valid) (hi : imm.safe im [] pages) :
    (instruction b .call).safe im [] pages := by
  refine safe_target hi fun _ => ⟨trivial, trivial, ?_⟩
  split
  · rename_i h
    have ok : (im (.hdr .rp)).toNat < b.returns.toNat := of_decide_eq_true h
    have hm := Nat.le_max_left pages (Room.required (im (.hdr .rp)))
    refine ⟨trivial, Nat.lt_of_lt_of_le ok hb.2.2, ?_⟩
    refine cons ⟨trivial, fits_after ..⟩ next_safe ?_
    exact cons trivial next_safe (cons trivial (term_mono hi hm) nil)
  · trivial

private theorem safe_pair (live : Live im pages) (hb : b.valid)
    (two : 2 ≤ (im (.hdr .sp)).toNat) : (duplicatePair b).safe im [] pages := by
  refine ⟨trivial, trivial, ?_⟩
  split
  · rename_i ok
    let n := im (.hdr .sp)
    have bound : b.data.toNat ≤ 268435455 := hb.2.1
    have test : n.toNat < (BitVec.ofNat 32 (b.data.toNat - 1)).toNat := of_decide_eq_true ok
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at test
    have succ : (n+1).toNat = n.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : Cell).toNat = 1 by decide]
      omega
    have hi : (n+1).toNat < 268435455 := by omega
    have high := fits_after (pages := pages) .data (n+1)
    have low : (Loc.slot .data n).fits (max pages (Room.required (n+1))) := by
      rw [Loc.slot_fits_iff] at high ⊢
      omega
    have hm := Nat.le_max_left pages (Room.required (n+1))
    refine ⟨next_safe, hi, ?_⟩
    refine cons ⟨trivial, low⟩ (term_mono (second live two) hm) ?_
    refine cons ⟨next_safe, high⟩ (term_mono (top live (by omega)) hm) ?_
    exact cons trivial ⟨next_safe, trivial, trivial⟩ adv
  · trivial

private theorem safe_instruction (live : Live im pages) (hb : b.valid) (hi : imm.safe im [] pages)
    (op : Op) : (instruction b op).safe im [] pages := by
  cases op with
  | halt | builtin => trivial
  | lit => exact safe_push hb hi adv
  | dup => exact safe_require fun h => safe_push hb (top live h) adv
  | over => exact safe_require fun h => safe_push hb (second live h) adv
  | drop => exact safe_require fun _ => cons trivial back_safe adv
  | swap =>
    refine safe_require fun h => ?_
    change 2 ≤ (im (.hdr .sp)).toNat at h
    have t := top live (by omega)
    have s := second live h
    exact cons t s (cons s t adv)
  | rot =>
    refine safe_require fun h => ?_
    change 3 ≤ (im (.hdr .sp)).toNat at h
    have t := top live (by omega)
    have s := second live (by omega)
    have r := safe_cell live (n := 3) (by decide) h
    exact cons t r (cons s t (cons r s adv))
  | zeroEq =>
    exact safe_require fun h => safe_test (top live h) trivial
      (cons (top live h) trivial adv) (cons (top live h) trivial adv)
  | nip =>
    refine safe_require fun h => ?_
    change 2 ≤ (im (.hdr .sp)).toNat at h
    exact safe_reduce live h (top live (by omega))
  | tuck =>
    refine safe_require fun h => ?_
    change 2 ≤ (im (.hdr .sp)).toNat at h
    have x := top live (by omega)
    have y := second live h
    exact safe_push hb x (cons x y (cons y x adv))
  | twoDup => exact safe_require (safe_pair live hb)
  | twoDrop => exact safe_require fun _ => cons trivial back_safe adv
  | add | sub | mul | and | or | xor => exact safe_binary live fun _ _ => trivial
  | eq | lt => exact safe_flag live _
  | div => exact safe_quotient live
  | mod =>
    refine safe_require fun h => ?_
    change 2 ≤ (im (.hdr .sp)).toNat at h
    have t := top live (by omega)
    exact safe_eq t (fun _ => trivial) fun hn =>
      safe_reduce live h ⟨second live h, t, hn⟩
  | jump => exact safe_target hi fun _ => cons trivial hi nil
  | jz =>
    refine safe_require fun h => safe_test (top live h) trivial ?_ ?_
    · exact safe_target hi fun _ => cons trivial back_safe (cons trivial hi nil)
    · exact cons trivial back_safe adv
  | call => exact safe_call hb hi
  | ret => exact safe_return live

private theorem safe_choice (live : Live im pages) (hb : b.valid) (c : Choice)
    (h : (im (.hdr .pc)).toNat < (im (.hdr .len)).toNat) :
    (c.command b).safe im [] pages := by
  have read (l : Lane) : (Term.slot l pc).safe im [] pages := by
    refine ⟨trivial, (Loc.slot_fits_iff ..).mpr ?_⟩
    exact Nat.lt_of_le_of_lt h live.code
  induction c with
  | leaf op => exact safe_instruction live hb (read .imm) op
  | invalid => trivial
  | split _ _ _ il ir => exact safe_test (read .op) trivial il ir

theorem step_safe (live : Live im pages) (hb : b.valid) :
    (stepCmd b).safe im [] pages :=
  safe_target trivial (safe_choice live hb choices)

end Silmaril.Wasm.Execution.ForthEngine.Step.Proofs
