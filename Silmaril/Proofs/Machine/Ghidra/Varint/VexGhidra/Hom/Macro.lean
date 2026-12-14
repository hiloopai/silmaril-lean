module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Relation
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Hom.Lift
public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Proofs
open Vex

private def resume (is : List Codec.Instr) (l : Codec.Layout) (n : Nat) :
    Except Codec.Fault Codec.Flow → Except Codec.Fault (Codec.Regs × Codec.State)
  | .error e => .error e
  | .ok (.done r s) => .ok (r,s)
  | .ok (.next p r s) => Codec.execute is l n p r s

private theorem cRun :
    Codec.execute is l (n+1) pc r s = resume is l n (cstep is l pc r s) := by
  rw [Codec.execute, cstep]
  cases is.find? (·.pc == pc) with
  | none => rfl
  | some i =>
    dsimp only
    cases i.step l r s with
    | error => rfl
    | ok x => cases x <;> rfl

private theorem pathRun (h : Path is l k pc r s out) (n : Nat) :
    Codec.execute is l (n+k) pc r s = resume is l n out := by
  induction h with
  | one => exact cRun
  | more he _ ih => rw [← Nat.add_assoc, cRun, he]; exact ih

private theorem vRun :
    execute .withMemory bs l (n+1) pc g s =
      (vstep bs l pc g s).bind (fun x => match x with
        | .done t u => .ok (t,u)
        | .next q t u => execute .withMemory bs l n q t u) := by
  rw [execute, vstep]
  cases bs.find? (·.address == pc) <;> rfl

theorem aligned (h : Macro B R limit bs is l) (hb : B pc) (hr : R g r) (s : Codec.State) (n : Nat) :
    ∃ m, n ≤ m ∧ m ≤ limit * n ∧
      Result R (execute .withMemory bs l n pc g s) (Codec.execute is l m pc r s) := by
  induction n generalizing pc g r s with
  | zero => exact ⟨0, by simp, by simp, rfl⟩
  | succ n ih =>
    obtain ⟨k,out,hk,hl,path,bound,rel⟩ := h pc g r s hb hr
    have hn : n ≤ limit * n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ limit by omega)
    rw [Nat.mul_succ, vRun]
    generalize vstep bs l pc g s = v at bound rel ⊢
    rcases v with e | (⟨p,t,u⟩ | ⟨t,u⟩) <;>
      rcases out with d | (⟨q,a,w⟩ | ⟨a,w⟩) <;> try exact False.elim rel
    · refine ⟨n+k, by omega, by omega, ?_⟩
      rw [pathRun path]; exact rel
    · obtain ⟨rfl,ha,rfl⟩ := rel
      obtain ⟨m,lo,hi,done⟩ := ih bound ha u
      refine ⟨m+k, by omega, by omega, ?_⟩
      rw [pathRun path]; exact done
    · refine ⟨n+k, by omega, by omega, ?_⟩
      rw [pathRun path]; exact rel

theorem single (h : Program f bs is) :
    Macro (fun _ => True) (fun g r => f g = r) 1 bs is l := by
  intro pc g r s _ hr
  subst r
  refine ⟨1, _, by decide, by decide, .one, ?_⟩
  have a := lookup h pc
  unfold vstep cstep
  cases hb : bs.find? (·.address == pc) <;> cases hi : is.find? (·.pc == pc) <;>
    simp only [hb, hi] at a
  all_goals first | contradiction | exact ⟨trivial,rfl⟩ | skip
  rename_i b i
  dsimp only
  rw [← a.2]
  cases execBlock .withMemory l b g s with
  | error => exact ⟨trivial,rfl⟩
  | ok x => cases x <;> simp [Boundary, Matches, flow]

private theorem stable (h : Codec.execute is l n pc r s = .ok y) (extra : Nat) :
    Codec.execute is l (extra+n) pc r s = .ok y := by
  induction n generalizing pc r s with
  | zero => contradiction
  | succ n ih =>
    rw [cRun] at h
    rw [← Nat.add_assoc, cRun]
    generalize cstep is l pc r s = c at h ⊢
    rcases c with d | (⟨q,a,w⟩ | ⟨a,w⟩)
    · contradiction
    · exact ih h
    · exact h

theorem reflects (h : Macro B R limit bs is l) (hb : B pc) (hr : R g r)
    (hc : Codec.execute is l n pc r s = .ok (t,u)) :
    ∃ a, execute .withMemory bs l n pc g s = .ok (a,u) ∧ R a t := by
  obtain ⟨m,lo,_,rel⟩ := aligned h hb hr s n
  have more := stable hc (m-n)
  rw [Nat.sub_add_cancel lo] at more
  rw [more] at rel
  cases he : execute .withMemory bs l n pc g s with
  | error => rw [he] at rel; contradiction
  | ok y =>
    obtain ⟨a,w⟩ := y
    rw [he] at rel
    exact ⟨a, by rw [rel.2], rel.1⟩

theorem transports (h : Macro B R limit bs is l) (hb : B pc) (hr : R g r)
    (hv : execute .withMemory bs l n pc g s = .ok (a,u)) :
    ∃ t, Codec.execute is l (limit*n) pc r s = .ok (t,u) ∧ R a t := by
  obtain ⟨m,_,hi,rel⟩ := aligned h hb hr s n
  rw [hv] at rel
  cases he : Codec.execute is l m pc r s with
  | error => rw [he] at rel; contradiction
  | ok y =>
    obtain ⟨t,w⟩ := y
    rw [he] at rel
    have more := stable he (limit*n-m)
    rw [Nat.sub_add_cancel hi, ← rel.2] at more
    exact ⟨t,more,rel.1⟩

theorem roundV (a : Macro B R k bs is l) (b : Macro C S j cs is l)
    (hp : B pc) (hq : C pc) (hr : R g r) (hs : S z r)
    (hv : execute .withMemory bs l n pc g s = .ok (v,u)) :
    ∃ w t, execute .withMemory cs l (k*n) pc z s = .ok (w,u) ∧ R v t ∧ S w t := by
  obtain ⟨t,ht,hv'⟩ := transports a hp hr hv
  obtain ⟨w,hw,hw'⟩ := reflects b hq hs ht
  exact ⟨w,t,hw,hv',hw'⟩

theorem roundC (a : Macro B R k bs is l) (b : Macro C S j bs js l)
    (hp : B pc) (hq : C pc) (hr : R g r) (hs : S g z)
    (hc : Codec.execute is l n pc r s = .ok (v,u)) :
    ∃ w t, Codec.execute js l (j*n) pc z s = .ok (w,u) ∧ R t v ∧ S t w := by
  obtain ⟨t,ht,hv'⟩ := reflects a hp hr hc
  obtain ⟨w,hw,hw'⟩ := transports b hq hs ht
  exact ⟨w,t,hw,hv',hw'⟩

set_option maxRecDepth 8192 in
theorem splitReturn (p : Nat) (R : Rel) :
    Macro (· = p) R 2 [(Node.mk p 1 .ret).vex]
      [⟨p,1,[]⟩,(Node.mk (p+1) 1 .ret).codec] l := by
  intro pc g r s hp hr
  subst pc
  refine ⟨2,.ok (.done r s), by decide, by decide, ?_, ?_⟩
  · apply Path.more (q := p+1) (t := r) (u := s)
    · simp [cstep, List.find?, Codec.Instr.step, Codec.executeOps]
    · have one := Path.one (is := [⟨p,1,[]⟩,(Node.mk (p+1) 1 .ret).codec])
        (l := l) (pc := p+1) (r := r) (s := s)
      simpa [show (p == p+1) = false by simp, cstep, List.find?, Node.codec, Codec.Instr.step] using one
  · simp only [vstep, Node.vex, List.find?, beq_self_eq_true]
    exact ⟨trivial,hr,rfl⟩
end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Proofs
