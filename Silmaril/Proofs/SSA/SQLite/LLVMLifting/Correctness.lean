module

public import Silmaril.SSA.SQLite.LLVMLifting.Defs

public section

namespace Silmaril.Proofs.SSA.SQLite.LLVMLifting

open Silmaril.SSA.SQLite.LLVMLifting
open Silmaril.SSA.SQLite.CallsABI Silmaril.SSA.SimpleProfiles
open Silmaril.MLIR

theorem roundup_eq (x : BitVec 32) (fits : x.saddOverflow 7 = false) :
    roundup? x = some ((x + 7#32) &&& 0xfffffff8#32) := by
  have range : ((x + 7#32) &&& 0xfffffff8#32).toNat < 0xfffffff9 := by
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  unfold roundup? add?
  rw [fits]
  change (if _ then _ else _) = _
  exact ite_eq_left range

variable {obj : Span} {p : BitVec 64} {off : Nat}

theorem gep_address (ok : Inbounds obj p off) :
    (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by
  rcases ok with ⟨_, _, small, _, _, nowrap⟩
  have bound : off < 2^64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt nowrap]

private theorem allowed_shift (grants : List Span) (t : Silmaril.SSA.SQLite.CallsABI.Ty)
    (ok : Inbounds obj p off) :
    Allowed grants t (p + BitVec.ofNat 64 off) 0 ↔ Allowed grants t p off := by
  have ha := gep_address ok
  have hp : p ≠ 0#64 := by
    intro e
    have h := ok.2.1
    rw [e] at h
    exact Nat.not_le_of_gt ok.1 h
  have hq : p + BitVec.ofNat 64 off ≠ 0#64 := by
    intro e
    rw [e] at ha
    have h := ok.1
    have l := ok.2.1
    simp only [BitVec.toNat_zero] at ha
    omega
  simp only [Allowed, window, ha, Nat.add_zero, hp, hq, ne_eq, not_false_eq_true]

theorem load_eq (g : Grants) (h : Heap) (t : Silmaril.SSA.SQLite.CallsABI.Ty)
    {align : Alignment} (ok : Ready obj t p off align) :
    load? obj g h t p off align =
      if Allowed g.reads t p off then some (load h t (p.toNat + off)) else none := by
  simp only [load?, gep?, ite_eq_left ok.1, bind, Option.bind_some, gep_address ok.1,
    allowed_shift g.reads t ok.1, ok.2, true_and]

variable {W E : Type}

theorem lower_correct (b : Silmaril.SSA.SQLite.LLVMLifting.Body) (env : Env)
    (permit : b.Permitted env) (args : b.sig.Args) (src dst : Span) (safe : b.Safe src dst args)
    (g : Grants) (h : Heap) (m : Model W E) :
    b.eval src dst g h m args = b.kind.observe g h m (b.lower env permit args) := by
  cases b with
  | constant => rfl
  | roundup => exact roundup_eq args.1 safe
  | read i f =>
    simp only [Body.eval, Body.kind, Body.lower, Kind.observe, load_eq g h .i32 safe,
      readField, Tree.runMem]
    split <;> rfl
  | readOrZero f =>
    rcases args with ⟨ptr, u⟩
    change BitVec 64 at ptr
    change (if ptr = 0#64 then some (0#32, h)
      else (load? src g h .i32 ptr f.offset f.align).map (fun v => (v, h))) =
      Tree.runMem (α := BitVec 32) g (if ptr = 0#64 then .done 0#32 else readField .i32 ptr f.offset) h
    by_cases null : ptr = 0#64
    · subst ptr
      rfl
    · erw [ite_eq_right null, ite_eq_right null]
      simp only [load_eq g h .i32 (safe null), readField, Tree.runMem]
      split <;> rfl
  | clear out =>
    change Ready dst .i32 (out.ptr args) 0 .four at safe
    simp only [Body.eval, Body.lower, Body.kind, Kind.observe, store?, safe, true_and,
      writeField, Tree.bind, Tree.runMem, Nat.add_zero]
    split <;> rfl
  | copySize =>
    rcases args with ⟨p, q, u⟩
    change BitVec 64 at p q
    change Ready src .i64 p 24 .eight ∧ Ready dst .i64 q 0 .eight at safe
    simp only [Body.eval, Body.lower, Body.kind, Kind.observe, load_eq g h .i64 safe.1,
      store?, safe.2, true_and, memjrnlFileSize, readField, writeField, Tree.bind,
      Tree.runMem, Nat.add_zero]
    split
    · split <;> rfl
    · rfl
  | discard c =>
    funext w tr r w'
    cases r
    apply propext
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨tr, w', v, [], hv, ⟨rfl, rfl, rfl⟩, (List.append_nil tr).symm⟩
    · rintro ⟨t, mid, v, u, hv, ⟨rfl, _, rfl⟩, rfl⟩
      exact ⟨v, by rwa [List.append_nil]⟩

end Silmaril.Proofs.SSA.SQLite.LLVMLifting
