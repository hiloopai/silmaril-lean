module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Effects

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
open Vex AutoVP.PCode
variable (l : Codec.Layout) (ts ks : List Nat)

theorem widths {f n as vs} (h : All₂ (Rep n f) as vs) :
    as.map Node.bits = vs.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [a.bits,ih]

theorem helperCase (k : Code) (ih : Works l ts ks k) (n : String) (w : Nat) :
    Works l ts ks (.inl (.helper n w)::k) := by
  intro f t e x vs ht hv
  cases hv with
  | nil => simp only [AutoCalls.allocate,run,trap_walk]
  | cons h rest =>
    rename_i as vals _ _
    have len := congrArg List.length (widths h)
    simp only [List.length_map] at len
    simp only [AutoCalls.allocate,run,widths h,len]
    unfold evalCCall
    generalize he : vals.map Prod.fst = ws
    split
    · simp_all only [Bool.and_eq_true,beq_iff_eq]
      rename_i ok
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := ok
      obtain ⟨a,b,c,d,z,rfl⟩ : ∃ a b c d z, vals = [(64,a),(64,b),(64,c),(64,d),(64,z)] := by
        simp [List.map_eq_cons_iff] at he
        grind
      cases h with | cons ha h =>
        cases h with | cons hb h =>
          cases h with | cons hc h =>
            cases h with | cons hd h =>
              cases h with | cons _ h =>
                cases h
                rw [AutoCalls.walk]
                simp [AutoVP.PCode.step,emit,constant,ha.read,hb.read,hc.read,hd.read,
                  bind,Except.bind,pure,Except.pure]
                cases evalFlags b c d with
                | error => rfl
                | ok flags =>
                  simp only
                  cases evalCondCode a flags with
                  | error => rfl
                  | ok yes =>
                    let v := if yes then 1 else 0
                    exact pushResult l ts ks ih ht rest (set_keeps f k v)
                      (set_rep f k 64 v (by simp [BoolOK]))
    · rw [trap_walk]
      split <;> simp_all [bind,Except.bind,Except.mapError]

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
