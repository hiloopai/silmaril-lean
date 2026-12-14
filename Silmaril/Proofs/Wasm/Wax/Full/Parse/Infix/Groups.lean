module

public import Silmaril.Wasm.Wax.Full.Parse.Infix.Groups.Defs
import all Silmaril.Proofs.Wasm.Wax.Full.Parse.Infix.Loop

namespace Silmaril.Proofs.Wasm.Wax.Full.Parse.Infix.Groups

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse Silmaril.Wasm.Wax.Full.Parse.Infix
open Silmaril.Wasm.Wax.Full.Parse.Infix.Groups

variable {ts : Array LToken} {i j k p q n s : Nat} {l m : Loc} {t : Token} {x : Instr Loc}

public theorem embed (g : Tree ts i j q l x) : Grouped ts i j q l x := by
  induction g with
  | int h => exact .int h
  | name h => exact .name h
  | bin _ ht ho _ ha hb hc left right => exact .bin left ht ho right ha hb hc

private theorem frun_startPos (ts : Array LToken) (i : Nat) : ∃ s, frun (startPos ts) i = .ok (s,i) := by
  simp only [startPos, peekAt, frun_bind, getPos, Nat.add_zero]
  cases ts[i]? <;> simp [frun_pure]

private theorem extent (g : Grouped ts i j q l x) : i < j ∧ j ≤ ts.size := by
  induction g with
  | int h | name h | par _ _ h _ => have := (Array.getElem?_eq_some_iff.mp h).1; omega
  | bin => omega

private theorem surfaceEnd (g : Grouped ts i j q l x) : frun (lastStop ts) j = .ok (l.stop,j) := by
  induction g with
  | int h | name h | par _ _ h _ => simp [lastStop, frun_bind, getPos, h, frun_pure]
  | bin => assumption

/-- Residual production loop after the left spine. A grouped operand can
consume arbitrarily many tokens without spending an outer loop iteration. -/
private def Residual (ts : Array LToken) (n p i j s : Nat) (x : Instr Loc) : Prop :=
  ∃ R : List Nat, ts.size+2 ≤ R.length+(j-i) ∧ frun (expr ts (n+2) p false) i =
    frun (forIn R (x,Kind.plain) (etBody ts n p s)) j

private theorem initial (ht : ts[i]? = some ⟨t,l⟩) (hj : i < j)
    (h : frun (operand ts (n+1)) i = .ok ((x,.plain),j)) : Residual ts n p i j l.start x := by
  refine ⟨List.range' 0 (ts.size+1), by simp; omega, ?_⟩
  simp only [expr, frun_bind, startPos, at0 ht, frun_pure, h, exprTail_eq]
  cases frun (forIn (List.range' 0 (ts.size+1)) (x,Kind.plain) (etBody ts n p l.start)) j <;> rfl

private theorem Residual.run (h : Residual ts n p i j s x) (bound : j ≤ ts.size) :
    ∃ a R, ts.size+1 ≤ R.length+(j-i) ∧ frun (expr ts (n+2) p false) i =
      frun (forIn (a :: R) (x,Kind.plain) (etBody ts n p s)) j := by
  obtain ⟨R,hlen,hr⟩ := h
  cases R with
  | nil => simp at hlen; omega
  | cons a R => exact ⟨a,R,by simp only [List.length_cons] at hlen; omega,hr⟩

private theorem Residual.finish (h : Residual ts n p i j s x) (bound : j ≤ ts.size)
    (boundary : Boundary ts j p) : frun (expr ts (n+2) p false) i = .ok ((x,.plain),j) := by
  obtain ⟨a,R,_,hr⟩ := h.run bound
  rw [hr, List.forIn_cons, frun_bind, stop boundary]; rfl

private theorem residual (g : Grouped ts i j q l x) (hp : p ≤ q)
    (after : Boundary ts j (limit q)) (size : 2*(j-i) ≤ n) : Residual ts n p i j l.start x := by
  induction g generalizing p n with
  | int ht =>
    apply initial ht (by omega)
    simp only [operand, startPos, advance, frun_bind, frun_pure, at0 ht, inc, mkI]
  | name ht => exact initial ht (by omega) (nameOperand ht after)
  | @par i j q a b l x ht inner close ih =>
    have hb := extent inner
    have inside := (ih (p := 0) (n := n-2) (by omega) (.end_ close .rparen) (by omega)).finish
      hb.2 (.end_ close .rparen)
    rw [show n-2+2 = n by omega] at inside
    apply initial ht (by omega)
    obtain ⟨_,h0⟩ := frun_startPos ts i
    obtain ⟨_,hs⟩ := frun_startPos ts (i+1)
    simp only [operand, frun_bind, h0, hs, peek, at0 ht, advance, inc, frun_pure, inside, at0 close]
  | @bin i k j a b q l r x y t o m left ht ho right ha hcmp hb ihl ihr =>
    have hl := extent left
    have hr := extent right
    have hq := lower ho
    have follow : Boundary ts k (limit a) := .op ht ho (by unfold limit; split <;> omega)
    obtain ⟨a,R,hlen,loop⟩ := (ihl (p := p) (n := n) (by omega) follow (by omega)).run hl.2
    have done : Boundary ts j (q+1) := after.weaken (by unfold limit; split <;> omega)
    have rhs := (ihr (p := q+1) (n := n-2) (by omega)
      (done.weaken (by unfold limit; split <;> omega)) (by omega)).finish hr.2 done
    rw [show n-2+2 = n by omega] at rhs
    have safe : q = 4 → Boundary ts j 4 := by intro eq; simpa [limit,eq] using after
    refine ⟨R,by omega,?_⟩
    rw [loop, List.forIn_cons, frun_bind, step ht ho hp rhs (surfaceEnd right) safe]

private theorem readAt (g : Grouped ts i j q l x) (ht : ts[j]? = some ⟨t,m⟩) (he : End t)
    (size : 2*(j-i)+2 ≤ n) : (expr ts n 0 false).run i = .ok ((x,.plain),j) := by
  obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2,by omega⟩
  exact (residual (p := 0) (n := d) g (by omega) (.end_ ht he) (by omega)).finish
    (extent g).2 (.end_ ht he)

public theorem complete (g : Grouped ts i j q l x) (ht : ts[j]? = some ⟨t,m⟩) (he : End t) :
    (expr ts (64*(ts.size+1)) 0 false).run i = .ok ((x,.plain),j) :=
  readAt g ht he (by have := extent g; omega)

/-- Error propagation spends two levels per nested operand or right subtree.
Bound it by the actual remaining suffix, including the offending token. -/
private theorem failAt {e : ParseError} (g : Fault ts i q e) (hp : p ≤ q)
    (size : 2*(ts.size-i) ≤ n) : frun (expr ts (n+2) p false) i = .error e := by
  induction g generalizing n p with
  | chain left ha ht ho right hb hu hv =>
    have hl := extent left
    have hr := extent right
    have lhs := residual (p := p) (n := n) left (by omega)
      (.op ht ho (by unfold limit; split <;> omega)) (by omega)
    obtain ⟨a,R,_,loop⟩ := lhs.run hl.2
    have rhs := (residual (p := 5) (n := n-2) right (by omega)
      (.op hu hv (by unfold limit; split <;> omega)) (by omega)).finish hr.2 (.op hu hv (by omega))
    rw [show n-2+2 = n by omega] at rhs
    rw [loop, List.forIn_cons, frun_bind]
    simp only [etBody, tailLoop, frun_bind, at0 ht, classify ho, show ¬ 4 < p by omega, ↓reduceIte,
      advance, inc, frun_pure, rhs, spanFrom, surfaceEnd right, beq_self_eq_true, peek, at0 hu,
      classify hv, failHere]
    rfl
  | @mismatch i j q a l x t e ht inner close he hpar hcomma =>
    have hb := extent inner
    have inside : frun (expr ts n 0 false) (i+1) = .ok ((x,.plain),j) :=
      readAt inner close he (by omega)
    obtain ⟨_,h0⟩ := frun_startPos ts i
    obtain ⟨_,hs⟩ := frun_startPos ts (i+1)
    simp only [expr, operand, frun_bind, h0, hs, peek, at0 ht, advance, inc, frun_pure,
      inside, at0 close]
    cases he <;> first | contradiction | (simp only [failHere, frun_bind, at0 close]; rfl)
  | @par i a q e ht _ ih =>
    have hb := (Array.getElem?_eq_some_iff.mp ht).1
    have inside := ih (n := n-2) (p := 0) (by omega) (by omega)
    rw [show n-2+2 = n by omega] at inside
    obtain ⟨_,h0⟩ := frun_startPos ts i
    obtain ⟨_,hs⟩ := frun_startPos ts (i+1)
    simp only [expr, operand, frun_bind, h0, hs, at0 ht, advance, inc, frun_pure, inside]
  | @bin i k a b q l x t o m e left ht ho _ ha hcmp hb ih =>
    have hl := extent left
    have hq := lower ho
    have lhs := residual (p := p) (n := n) left (by omega)
      (.op ht ho (by unfold limit; split <;> omega)) (by omega)
    obtain ⟨a,R,_,loop⟩ := lhs.run hl.2
    have rhs := ih (n := n-2) (p := q+1) (by omega) (by omega)
    rw [show n-2+2 = n by omega] at rhs
    rw [loop, List.forIn_cons, frun_bind]
    simp only [etBody, tailLoop, frun_bind, at0 ht, classify ho, show ¬ q < p by omega, ↓reduceIte,
      advance, inc, frun_pure, rhs]

public theorem reject {e : ParseError} (g : Fault ts i q e) :
    (expr ts (64*(ts.size+1)) 0 false).run i = .error e := by
  rw [show 64*(ts.size+1) = 64*ts.size+62+2 by omega]
  exact failAt g (by omega) (by omega)

end Silmaril.Proofs.Wasm.Wax.Full.Parse.Infix.Groups
