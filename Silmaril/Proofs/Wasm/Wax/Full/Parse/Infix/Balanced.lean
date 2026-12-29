module

public import Silmaril.Wasm.Wax.Full.Parse.Infix.Groups.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Parse.Infix.Groups

namespace Silmaril.Proofs.Wasm.Wax.Full.Parse.Infix.Groups

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse Silmaril.Wasm.Wax.Full.Parse.Infix
open Silmaril.Wasm.Wax.Full.Parse.Infix.Groups

variable {ts : Array LToken} {i j k a b q : Nat} {l m : Loc} {t : Token} {o : BinOp} {x : Instr Loc}

private def Choice (ts : Array LToken) (i j a : Nat) : Prop :=
  (∃ l x, Grouped ts i j a l x) ∨ ∃ e, Fault ts i a (chainError e)

private theorem atom (h : Atom ts i) : Choice ts i (i+1) 11 := by
  cases h with
  | int ht => exact .inl ⟨_,_,.int ht⟩
  | name ht => exact .inl ⟨_,_,.name ht⟩

private theorem par (ht : ts[i]? = some ⟨.lparen,l⟩) (h : ∃ q, Choice ts (i+1) j q)
    (hu : ts[j]? = some ⟨.rparen,m⟩) : Choice ts i (j+1) 11 := by
  obtain ⟨_,h⟩ := h
  rcases h with ⟨_,_,g⟩ | ⟨_,g⟩
  · exact .inl ⟨_,_,.par ht g hu⟩
  · exact .inr ⟨_,.par ht g⟩

private theorem join (left : Grouped ts i k a l x) (ht : ts[k]? = some ⟨t,m⟩) (ho : Op t q o)
    (right : Choice ts (k+1) j b) (ha : q ≤ a) (hc : q = 4 → q < a) (hb : q < b) :
    Choice ts i j q := by
  rcases right with ⟨_,_,g⟩ | ⟨_,g⟩
  · exact .inl ⟨_,_,.bin left ht ho g ha hc hb⟩
  · exact .inr ⟨_,.bin left ht ho g ha hc hb⟩

/-- Insert on the right spine, but never descend through a grouping boundary.
A second exposed comparison fails before inspecting the new right operand. -/
private theorem insert (g : Grouped ts i k a l x) (ht : ts[k]? = some ⟨t,m⟩)
    (ho : Op t q o) (next : Choice ts (k+1) j 11) : Choice ts i j (min a q) := by
  have range : 4 ≤ q ∧ q < 11 := by cases ho <;> decide
  induction g with
  | int h =>
    rw [Nat.min_eq_right (by omega)]
    exact join (.int h) ht ho next (by omega) (by omega) range.2
  | name h =>
    rw [Nat.min_eq_right (by omega)]
    exact join (.name h) ht ho next (by omega) (by omega) range.2
  | par h g h' _ =>
    rw [Nat.min_eq_right (by omega)]
    exact join (.par h g h') ht ho next (by omega) (by omega) range.2
  | @bin i u k b c a l r x y v z e left hv hz right hb hcmp hc _ ihr =>
    by_cases ha : q ≤ a
    · rw [Nat.min_eq_right ha]
      by_cases bad : q = 4 ∧ a = 4
      · obtain ⟨rfl,rfl⟩ := bad
        exact .inr ⟨_,.chain left (hcmp rfl) hv hz right hc ht ho⟩
      · exact join (.bin left hv hz right hb hcmp hc) ht ho next ha (by omega) range.2
    · rw [Nat.min_eq_left (by omega)]
      exact join left hv hz (ihr ht next) hb hcmp (by omega)

private theorem more (h : ∃ a, Choice ts i k a) (ht : ts[k]? = some ⟨t,m⟩)
    (ho : Op t q o) (next : Choice ts (k+1) j 11) : ∃ b, Choice ts i j b := by
  obtain ⟨a,h⟩ := h
  rcases h with ⟨_,_,g⟩ | err
  · exact ⟨_,insert g ht ho next⟩
  · exact ⟨a,.inr err⟩

private theorem alternatives (h : Balanced ts i j) : ∃ q, Choice ts i j q := by
  induction h with
  | atom h => exact ⟨_,atom h⟩
  | par ht _ hu ih => exact ⟨_,par ht ih hu⟩
  | more _ ht ho h ih => exact more ih ht ho (atom h)
  | morePar _ ht ho ha _ hb ih inner => exact more ih ht ho (par ha inner hb)

public theorem parse_iff (g : Balanced ts i j) (ht : ts[j]? = some ⟨t,m⟩) (he : End t)
    (result : (Instr Loc × Kind) × Nat) :
    (expr ts (64*(ts.size+1)) 0 false).run i = .ok result ↔
      ∃ q l x, Grouped ts i j q l x ∧ result = ((x,.plain),j) := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := alternatives g
    rcases hq with ⟨l,x,tree⟩ | ⟨_,err⟩
    · exact ⟨q,l,x,tree,Except.ok.inj (h.symm.trans (complete tree ht he))⟩
    · rw [reject err] at h; cases h
  · rintro ⟨_,_,_,tree,rfl⟩; exact complete tree ht he

public theorem error_iff (g : Balanced ts i j) (ht : ts[j]? = some ⟨t,m⟩) (he : End t)
    (err : ParseError) : (expr ts (64*(ts.size+1)) 0 false).run i = .error err ↔
      ∃ q e, Fault ts i q (chainError e) ∧ err = chainError e := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := alternatives g
    rcases hq with ⟨_,_,tree⟩ | ⟨e,fault⟩
    · rw [complete tree ht he] at h; cases h
    · have eq := Except.error.inj (h.symm.trans (reject fault))
      exact ⟨q,e,fault,eq⟩
  · rintro ⟨_,_,fault,rfl⟩; exact reject fault

end Silmaril.Proofs.Wasm.Wax.Full.Parse.Infix.Groups
