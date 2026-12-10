module

public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Patterns
public import Silmaril.Logic.Lem.Surface.Parser.Types.Thms
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Names
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Types

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private theorem bracket {a b l r} (hl : At ts i (.sym a) l) (hr : At ts j (.sym b) r)
    (h : i < j) : Covers ts i (j+1) ⟨l.start,r.stop⟩ :=
  covers_join (covers_one hl (by simp)) (covers_one hr (by simp)) h

private abbrev Sound {α} (ts : Array Token) (p : P α) (r : Nat → α → Nat → Prop) :=
  ∀ i x u, p.run ⟨ts,i⟩ = .ok (x,u) → u.tokens = ts ∧ r i x u.index

private theorem step {α β} {p : P α} {f : α → P β} {r x}
    (hp : Sound ts p r) (h : (p >>= f).run ⟨ts,i⟩ = .ok (x,u)) :
    ∃ y j, r i y j ∧ (f y).run ⟨ts,j⟩ = .ok (x,u) := by
  obtain ⟨y,⟨tt,j⟩,hy,h⟩ := bind_inv h
  obtain ⟨he,hg⟩ := hp _ _ _ hy
  change tt = ts at he
  subst tt
  exact ⟨y,j,hg,h⟩

private theorem expectedStep {α op} {f : Unit → P α} {x}
    (h : (expect op >>= f).run ⟨ts,i⟩ = .ok (x,u)) :
    SymbolAt ts i op ∧ (f ()).run ⟨ts,i+1⟩ = .ok (x,u) := by
  obtain ⟨_,_,he,h⟩ := bind_inv h
  obtain ⟨rfl,hs⟩ := expect_sound he
  exact ⟨hs,h⟩

private theorem closeStep {α op start} {val : α} {x}
    (h : (expect op >>= fun _ => finish start val).run ⟨ts,i⟩ = .ok (x,u)) :
    ∃ r, At ts i (.sym op) r ∧ x = ⟨⟨start,r.stop⟩,val⟩ ∧ u = ⟨ts,i+1⟩ := by
  obtain ⟨⟨r,g,hr⟩,h⟩ := expectedStep h
  rw [finish_run _ _ hr] at h
  cases h
  exact ⟨r,⟨g,hr⟩,rfl,rfl⟩

private theorem sepBy_sound {α} {item : P α} {r op} (hp : Sound ts item r) :
    Sound ts (sepBy1 op item) (fun i xs k => ∃ x ys j,
      xs = x::ys ∧ r i x j ∧ Series (Separator ts op) r j ys k) := by
  intro i xs u h
  obtain ⟨x,j,hx,h⟩ := step hp h
  obtain ⟨ys,v,hy,h⟩ := bind_inv h
  obtain ⟨he,hs,_⟩ := many_series (accept_separator op) hp hy
  cases h
  exact ⟨he,x,ys,j,rfl,hx,hs⟩

private theorem semiLoop_sound {α} {item : P α} {r stop xs} (hp : Sound ts item r)
    (n : Nat) (acc : List α)
    (h : (manyLoop (do return (← accept ";") && !(← atSym stop)) item acc n).run ⟨ts,i⟩
      = .ok (xs,u)) :
    ∃ ys, xs = acc.reverse ++ ys ∧ u.tokens = ts ∧
      ∀ j x, r j x i → Semis ts r j (x::ys) u.index := by
  induction n generalizing i acc with
  | zero => rw [manyLoop] at h; cases h
  | succ n ih =>
    rw [manyLoop] at h
    by_cases hs : SymbolAt ts i ";"
    · simp only [bind_assoc, run_bind_ok (accept_yes hs), run_bind_ok atSym_run,
        pure_bind, Bool.true_and] at h
      split at h
      · obtain ⟨x,j,hx,h⟩ := step hp h
        obtain ⟨ys,he,hu,ht⟩ := ih (x::acc) h
        exact ⟨x::ys,by simp [he],hu,fun _ _ ha => .more ha hs (ht _ _ hx)⟩
      · cases h
        exact ⟨[],by simp,rfl,fun _ _ ha => .more ha hs .nil⟩
    · simp only [bind_assoc, run_bind_ok (accept_no hs), run_bind_ok atSym_run, pure_bind] at h
      cases h
      exact ⟨[],by simp,rfl,fun _ _ ha => .last ha⟩

private theorem semiTail_sound {α} {item : P α} {r stop x} (hp : Sound ts item r)
    (hx : r i x j) {xs} (h : (semiTail stop item).run ⟨ts,j⟩ = .ok (xs,u)) :
    u.tokens = ts ∧ Semis ts r i (x::xs) u.index := by
  obtain ⟨_,rfl,he,hh⟩ := semiLoop_sound hp (ts.size-j) [] h
  exact ⟨he,hh _ _ hx⟩

private theorem semiList_sound {α} {item : P α} {r stop emptyOK} (hp : Sound ts item r) :
    Sound ts (semiList stop item emptyOK) (fun i xs j =>
      (emptyOK = false → xs ≠ []) ∧ Semis ts r i xs j) := by
  intro i xs u h
  rw [semiList, run_bind_ok atSym_run] at h
  split at h
  · cases h
    exact ⟨rfl,by simp_all,.nil⟩
  · obtain ⟨x,j,hx,h⟩ := step hp h
    obtain ⟨ys,v,hy,h⟩ := bind_inv h
    obtain ⟨he,hs⟩ := semiTail_sound hp hx hy
    cases h
    exact ⟨he, by simp,hs⟩

private theorem assignment_sound {α} {p : P α} {r} (hp : Sound ts p r) :
    Sound ts (assignment p) (Assignment ts r) := by
  intro i x u h
  obtain ⟨q,j,hq,h⟩ := step (fun _ _ _ => path_sound) h
  obtain ⟨he,h⟩ := expectedStep h
  obtain ⟨y,k,hy,h⟩ := step hp h
  cases h
  exact ⟨rfl,.field hq he hy⟩

private theorem tyStep : Sound ts ty (TypeSyntax ts .ty) :=
  fun _ _ _ h => ⟨(ty_sound h).1, (ty_sound h).2.1⟩

private theorem many_test {α} {test : P Bool} {p : P α} {r}
    (ht : ∀ i, ∃ b, Reads test ts i b i) (hp : Sound ts p r) :
    Sound ts (many test p) (fun i xs k => Series Eq r i xs k ∧
      (xs = [] → Reads test ts i false i)) := by
  intro i xs u h
  apply many_series _ hp h
  intro j b v hv
  obtain ⟨_,he⟩ := ht j
  rw [he] at hv
  cases hv
  simp

private theorem symbol_of_peek {op}
    (h : (ts[i]?.getD ⟨.eof,default,.adjacent⟩).kind = .sym op) : SymbolAt ts i op := by
  cases he : ts[i]? with
  | none => simp [he] at h
  | some v =>
    obtain ⟨k,s,g⟩ := v
    simp [he] at h
    exact ⟨s,g,h ▸ he⟩

end Silmaril.Proofs.Logic.Lem.Surface.Parser
