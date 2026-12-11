module

public import Silmaril.Logic.Lem.Surface.Parser.Types.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Thms
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Names
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor} {t : Ty}

theorem type_covers {level} (h : TypeSyntax ts level i t j) : Covers ts i j t.span := by
  induction h using TypeSyntax.rec (motive_2 := fun i _ j _ => i ≤ j)
    (motive_3 := fun i _ j _ => i ≤ j) with
  | wild h | var h | backend h => exact covers_one h (by simp)
  | named _ hc | applyName _ _ hc _ | applyBackend _ _ hc _ | tuple _ _ _ hc _ _ => exact hc
  | typeArg _ ih | simple _ ih | product _ ih | ty _ ih => exact ih
  | lengthArg h => exact ⟨h.progress,h.endpoints⟩
  | paren hl _ hr ih =>
    exact covers_join (covers_one hl (by simp)) (covers_one hr (by simp)) (Nat.le_of_lt ih.1)
  | arrow _ _ _ a b => exact covers_join a b (by omega)
  | _ =>
    first
    | exact Nat.le_refl _
    | rename_i hs _ _ hi hj
      have := hi.1
      first | omega | have := hs.2; omega

private theorem current_start {s} (h : Covers ts i j s) :
    (ts[i]?.getD ⟨.eof,default,.adjacent⟩).span.start = s.start := by
  obtain ⟨_,_,_,_,_,⟨_,ha⟩,_,_,_,rfl⟩ := h
  simp [ha]

private theorem typeAtom_sound {p : P Ty}
    (hp : ∀ i t u, p.run ⟨ts,i⟩ = .ok (t,u) → u.tokens = ts ∧ TypeSyntax ts .ty i t u.index)
    (h : (typeAtom p).run ⟨ts,i⟩ = .ok (t,u)) :
    u.tokens = ts ∧ TypeSyntax ts .atom i t u.index := by
  obtain ⟨b,hb,_⟩ := nameStart_run ts i
  simp only [typeAtom, located, bind_assoc, run_bind_ok current_run, run_bind_ok hb] at h
  cases b with
  | true =>
    simp only [↓reduceIte, bind_assoc, pure_bind] at h
    obtain ⟨q,⟨tt,j⟩,hq,h⟩ := bind_inv h
    obtain ⟨he,hg⟩ := path_sound hq
    change tt = ts at he
    subst tt
    obtain ⟨r,hc⟩ := path_covers hg
    rw [current_start hc, finish_cover hc] at h
    cases h
    exact ⟨rfl,.named hg hc⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, run_bind_ok peek_run] at h
    cases he : ts[i]? with
    | none => rw [he] at h; cases h
    | some v =>
      obtain ⟨k,s,g⟩ := v
      simp only [he, Option.getD_some] at h
      split at h
      · simp only [bind_assoc, pure_bind, run_bind_ok next_run, finish_run _ _ he] at h
        cases h
        exact ⟨rfl,.wild ⟨g,he⟩⟩
      · simp only [bind_assoc, pure_bind, run_bind_ok next_run, finish_run _ _ he] at h
        cases h
        exact ⟨rfl,.var ⟨g,he⟩⟩
      · simp only [bind_assoc, pure_bind, run_bind_ok next_run, finish_run _ _ he] at h
        cases h
        exact ⟨rfl,.backend ⟨g,he⟩⟩
      · simp only [bind_assoc, pure_bind, run_bind_ok next_run] at h
        obtain ⟨x,⟨tt,j⟩,hx,h⟩ := bind_inv h
        obtain ⟨hh,hg⟩ := hp _ _ _ hx
        change tt = ts at hh
        subst tt
        obtain ⟨_,_,hr,h⟩ := bind_inv h
        obtain ⟨rfl,r,b,hr⟩ := expect_sound hr
        rw [finish_run _ _ hr] at h
        cases h
        exact ⟨rfl,.paren ⟨g,he⟩ hg ⟨b,hr⟩⟩
      · cases h

private theorem typeArg_sound {p : P Ty}
    (hp : ∀ i t u, p.run ⟨ts,i⟩ = .ok (t,u) → u.tokens = ts ∧ TypeSyntax ts .ty i t u.index)
    (h : (typeArg p).run ⟨ts,i⟩ = .ok (t,u)) :
    u.tokens = ts ∧ TypeSyntax ts .arg i t u.index := by
  have hi : isLength.run ⟨ts,i⟩ = .ok (startsLength ts i (ts.size-i),⟨ts,i⟩) := rfl
  rw [typeArg, run_bind_ok hi] at h
  split at h
  · obtain ⟨x,w,hx,h⟩ := bind_inv h
    obtain ⟨he,hg⟩ := atom_sound (fun _ _ _ h => ⟨(length_sound h).1, (length_sound h).2.1⟩) hx
    cases h
    exact ⟨he,.lengthArg hg⟩
  · obtain ⟨he,hg⟩ := typeAtom_sound hp h
    exact ⟨he,.typeArg hg⟩

private theorem argStart_test (i b u) (h : typeArgStart.run ⟨ts,i⟩ = .ok (b,u)) :
    u.tokens = ts ∧ (if b then i = u.index else i = u.index) := by
  rw [typeArgStart, run_bind_ok peek_run] at h
  cases h
  simp

private theorem typeApp_sound {p : P Ty}
    (hp : ∀ i t u, p.run ⟨ts,i⟩ = .ok (t,u) → u.tokens = ts ∧ TypeSyntax ts .ty i t u.index)
    (h : (typeApp p).run ⟨ts,i⟩ = .ok (t,u)) :
    u.tokens = ts ∧ TypeSyntax ts .app i t u.index := by
  unfold typeApp at h
  obtain ⟨x,⟨tt,j⟩,hx,h⟩ := bind_inv h
  obtain ⟨he,hg⟩ := typeAtom_sound hp hx
  change tt = ts at he
  subst tt
  have hc := type_covers hg
  split at h
  case h_3 => cases h; exact ⟨rfl,.simple hg⟩
  all_goals
    rename_i id args e
    obtain ⟨ys,⟨tt,k⟩,hy,h⟩ := bind_inv h
    obtain ⟨he,hs,_⟩ := many_series (sep := Eq) argStart_test (fun _ _ _ => typeArg_sound hp) hy
    change tt = ts at he
    subst tt
    obtain ⟨r,hr⟩ := covers_extend hc hs (fun _ _ e => Nat.le_of_eq e) (fun _ _ _ => type_covers)
    rw [finish_cover hr] at h
    cases h
    cases hg <;> cases e
    first | exact ⟨rfl,.applyName ‹_› hs hr⟩ | exact ⟨rfl,.applyBackend ‹_› hs hr⟩

private theorem typeProduct_sound {p : P Ty}
    (hp : ∀ i t u, p.run ⟨ts,i⟩ = .ok (t,u) → u.tokens = ts ∧ TypeSyntax ts .ty i t u.index)
    (h : (typeProduct p).run ⟨ts,i⟩ = .ok (t,u)) :
    u.tokens = ts ∧ TypeSyntax ts .product i t u.index := by
  unfold typeProduct at h
  obtain ⟨x,⟨tt,j⟩,hx,h⟩ := bind_inv h
  obtain ⟨he,hg⟩ := typeApp_sound hp hx
  change tt = ts at he
  subst tt
  rw [run_bind_ok atSym_run] at h
  split at h
  · cases h; exact ⟨rfl,.product hg⟩
  · rename_i hj
    obtain ⟨ys,⟨tt,k⟩,hy,h⟩ := bind_inv h
    obtain ⟨he,hs,hn⟩ := many_series (accept_separator "*") (fun _ _ _ => typeApp_sound hp) hy
    change tt = ts at he
    subst tt
    have hne : ys ≠ [] := by
      intro e
      have hh := hn e
      simp only [Reads, accept, run_bind_ok atSym_run] at hh
      split at hh
      · cases hh
      · simp_all
    obtain ⟨r,hr⟩ := covers_extend (type_covers hg) hs
      (fun _ _ e => by rw [e.2]; omega) (fun _ _ _ => type_covers)
    rw [finish_cover hr] at h
    cases h
    exact ⟨rfl,.tuple hg hne hs hr⟩

private theorem arrow_syntax (h : RightChain ts (TypeSyntax ts .product) "->" TypeNode.arrow i t j) :
    TypeSyntax ts .ty i t j := by
  induction h with
  | one hx => exact .ty hx
  | more hx hop _ ih => exact .arrow hx hop ih

private theorem typeP_sound (n : Nat) (h : (typeP n).run ⟨ts,i⟩ = .ok (t,u)) :
    u.tokens = ts ∧ TypeSyntax ts .ty i t u.index ∧ ¬ SymbolAt ts u.index "->" := by
  induction n generalizing i t u with
  | zero => rw [typeP] at h; cases h
  | succ n ih =>
    rw [typeP] at h
    have prod : ∀ i t u, (typeProduct (typeP n)).run ⟨ts,i⟩ = .ok (t,u) →
        u.tokens = ts ∧ TypeSyntax ts .product i t u.index :=
      fun _ _ _ => typeProduct_sound fun _ _ _ hh => ⟨(ih hh).1,(ih hh).2.1⟩
    obtain ⟨ht,hc,hf⟩ := chainRight_sound prod h
    exact ⟨ht,arrow_syntax hc,hf⟩

theorem ty_sound (h : ty.run ⟨ts,i⟩ = .ok (t,u)) :
    u.tokens = ts ∧ TypeSyntax ts .ty i t u.index ∧ ¬ SymbolAt ts u.index "->" :=
  typeP_sound (ts.size-i) h

theorem covers_bounds {source : String} {s} (hs : Lexer.Stream 0 source.toList ts.toList)
    (h : Covers ts i j s) :
    j < ts.size ∧ s.start.offset < s.stop.offset ∧ s.stop.offset ≤ source.utf8ByteSize := by
  obtain ⟨hi,_,_,_,_,ha,hb,hk,hl,rfl⟩ := h
  have := terminal_before_eof hs hb hl
  have h := (ha.source hk hs).bounds (hb.source hl hs) (show i ≤ j-1 by omega) hs
  exact ⟨by omega, h⟩

end Silmaril.Proofs.Logic.Lem.Surface.Parser
