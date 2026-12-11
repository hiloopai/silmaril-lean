module

public import Silmaril.Logic.Lem.Surface.Lexer.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Grammar.Defs
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic

public section

namespace Silmaril.Proofs.Logic.Lem.Surface.Parser

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {x : Length} {u : Cursor}

private theorem current_run :
    (current 0).run ⟨ts,i⟩ = .ok (ts[i]?.getD ⟨.eof,default,.adjacent⟩, ⟨ts,i⟩) := rfl

private theorem peek_run :
    peek.run ⟨ts,i⟩ = .ok ((ts[i]?.getD ⟨.eof,default,.adjacent⟩).kind,⟨ts,i⟩) := rfl

private theorem next_run : next.run ⟨ts,i⟩ = .ok ((),⟨ts,i+1⟩) := rfl

private theorem finish_run {α} (a : α) (start : Position) {t} (h : ts[i]? = some t) :
    (finish start a).run ⟨ts,i+1⟩ = .ok (⟨⟨start,t.span.stop⟩,a⟩,⟨ts,i+1⟩) := by
  change Except.ok (ε := Diagnostic)
    ((⟨⟨start, (ts[i]?.map (·.span.stop)).getD start⟩, a⟩ : Located α), (⟨ts,i+1⟩ : Cursor)) = _
  rw [h]
  rfl

private theorem atom_sound {p : P Length}
    (hp : ∀ i x u, p.run ⟨ts,i⟩ = .ok (x,u) → u.tokens = ts ∧ LengthSyntax (At ts) .sum i x u.index)
    (h : (lengthAtom p).run ⟨ts,i⟩ = .ok (x,u)) :
    u.tokens = ts ∧ LengthSyntax (At ts) .atom i x u.index := by
  simp only [lengthAtom, located, bind_assoc, run_bind_ok current_run, run_bind_ok peek_run] at h
  cases he : ts[i]? with
  | none => rw [he] at h; cases h
  | some t =>
    obtain ⟨k,s,g⟩ := t
    simp only [he, Option.getD_some] at h
    split at h
    · simp only [bind_assoc, pure_bind, run_bind_ok next_run, finish_run _ _ he] at h
      cases h
      exact ⟨rfl, .var ⟨g,he⟩⟩
    · simp only [decimal, bind_assoc, pure_bind, run_bind_ok peek_run, he, Option.getD_some] at h
      split at h
      · rename_i hd
        simp only [bind_assoc, pure_bind, run_bind_ok next_run, finish_run _ _ he] at h
        cases h
        exact ⟨rfl, .const ⟨g,he⟩ hd⟩
      · cases h
    · simp only [bind_assoc, pure_bind, run_bind_ok next_run] at h
      cases hh : p.run ⟨ts,i+1⟩ with
      | error => rw [StateT.run_bind, hh] at h; cases h
      | ok v =>
        obtain ⟨y,tt,j⟩ := v
        obtain ⟨ht,hg⟩ := hp _ _ _ hh
        change tt = ts at ht
        subst tt
        rw [run_bind_ok hh] at h
        by_cases hj : SymbolAt ts j ")"
        · obtain ⟨r,b,hr⟩ := hj
          simp only [expect, bind_assoc, run_bind_ok (accept_yes ⟨r,b,hr⟩)] at h
          simp only [↓reduceIte, pure_bind, finish_run _ _ hr] at h
          cases h
          exact ⟨rfl, .paren ⟨g,he⟩ hg ⟨b,hr⟩⟩
        · simp only [expect, bind_assoc, run_bind_ok (accept_no hj)] at h
          cases h
    · cases h

private theorem product_syntax
    (h : RightChain ts (LengthSyntax (At ts) .atom) "*" LengthNode.times i x j) :
    LengthSyntax (At ts) .product i x j := by
  induction h with
  | one hx => exact .product hx
  | more hx hop _ ih => exact .times hx hop.choose_spec ih

private theorem sum_syntax
    (h : RightChain ts (fun i x j => LengthSyntax (At ts) .product i x j ∧ ¬ SymbolAt ts j "*")
      "+" LengthNode.plus i x j) :
    LengthSyntax (At ts) .sum i x j ∧ ¬ SymbolAt ts j "*" := by
  induction h with
  | one hx => exact ⟨.sum hx.1, hx.2⟩
  | more hx hop _ ih => exact ⟨.plus hx.1 hop.choose_spec ih.1, ih.2⟩

private theorem lengthP_sound (n : Nat) (h : (lengthP n).run ⟨ts,i⟩ = .ok (x,u)) :
    u.tokens = ts ∧ LengthSyntax (At ts) .sum i x u.index ∧
      ¬ SymbolAt ts u.index "*" ∧ ¬ SymbolAt ts u.index "+" := by
  induction n generalizing i x u with
  | zero => rw [lengthP] at h; cases h
  | succ n ih =>
    have atom : ∀ i x u, (lengthAtom (lengthP n)).run ⟨ts,i⟩ = .ok (x,u) →
        u.tokens = ts ∧ LengthSyntax (At ts) .atom i x u.index :=
      fun _ _ _ => atom_sound fun _ _ _ hh => ⟨(ih hh).1, (ih hh).2.1⟩
    let prod := chainRight (lengthAtom (lengthP n)) "*" LengthNode.times
    have product : ∀ i x u, prod.run ⟨ts,i⟩ = .ok (x,u) →
        u.tokens = ts ∧ LengthSyntax (At ts) .product i x u.index ∧ ¬ SymbolAt ts u.index "*" := by
      intro _ _ _ hp
      obtain ⟨ht,hc,hm⟩ := chainRight_sound atom hp
      exact ⟨ht,product_syntax hc,hm⟩
    rw [lengthP] at h
    obtain ⟨ht,hc,hp⟩ := chainRight_sound
      (item := fun i x j => LengthSyntax (At ts) .product i x j ∧ ¬ SymbolAt ts j "*") product h
    obtain ⟨hg,hm⟩ := sum_syntax hc
    exact ⟨ht,hg,hm,hp⟩

theorem length_sound (h : length.run ⟨ts,i⟩ = .ok (x,u)) :
    u.tokens = ts ∧ LengthSyntax (At ts) .sum i x u.index ∧
      ¬ SymbolAt ts u.index "*" ∧ ¬ SymbolAt ts u.index "+" :=
  lengthP_sound (ts.size-i) h

theorem progress {terminal level} (h : LengthSyntax terminal level i x j) : i < j := by
  induction h <;> omega

private theorem excludes {s k op} (h : At ts i k s) (hne : k ≠ .sym op) : ¬ SymbolAt ts i op := by
  rintro ⟨_,_,hk⟩
  obtain ⟨_,he⟩ := h
  exact hne (congrArg Token.kind (Option.some.inj (he.symm.trans hk)))

private theorem in_bounds {s k} (h : At ts i k s) : i < ts.size :=
  (Array.getElem?_eq_some_iff.mp h.choose_spec).1

/-- The accumulator loops on each tier need space for a final test. Inner
tiers may end at an operator of the next tier, or a closing parenthesis. -/
private def Produces (ts : Array Token) (level : LengthLevel) (i : Nat) (x : Length) (j : Nat) :
    Prop := ∀ n, j - i ≤ n+1 →
  let a := lengthAtom (lengthP n)
  match level with
  | .atom => Reads a ts i x j
  | .product => RightChain ts (fun i x j => i < j ∧ Reads a ts i x j) "*" LengthNode.times i x j
  | .sum => j < ts.size → ¬ SymbolAt ts j "*" →
      RightChain ts (fun i x j => i < j ∧ Reads (chainRight a "*" LengthNode.times) ts i x j)
        "+" LengthNode.plus i x j

private theorem produces_sum {n} (h : Produces ts .sum i x j) (hi : i < j) (hn : j - i ≤ n)
    (hj : j < ts.size) (hm : ¬ SymbolAt ts j "*") (hp : ¬ SymbolAt ts j "+") :
    Reads (lengthP n) ts i x j := by
  cases n with
  | zero => omega
  | succ n =>
    rw [lengthP]
    exact chainRight_complete (fun _ _ _ h => h) (h n hn hj hm) hj hp

private theorem produces {level} (h : LengthSyntax (At ts) level i x j) : Produces ts level i x j := by
  induction h with
  | var he =>
    obtain ⟨g,he⟩ := he
    intro n hn
    simp only [Reads, lengthAtom, located, bind_assoc, run_bind_ok current_run, run_bind_ok peek_run,
      he, Option.getD_some, pure_bind, run_bind_ok next_run, finish_run _ _ he]
  | const he hd =>
    obtain ⟨g,he⟩ := he
    intro n hn
    simp only [Reads, lengthAtom, located, bind_assoc, run_bind_ok current_run, run_bind_ok peek_run,
      he, Option.getD_some, decimal, hd, ↓reduceIte, pure_bind, run_bind_ok next_run, finish_run _ _ he]
  | paren hl h hr ih =>
    intro n hn
    have hi := progress h
    have hv := produces_sum (n := n) ih hi (by omega) (in_bounds hr)
      (excludes hr (by simp)) (excludes hr (by simp))
    obtain ⟨a,hl⟩ := hl
    obtain ⟨b,hr⟩ := hr
    simp only [Reads, lengthAtom, located, bind_assoc, run_bind_ok current_run, run_bind_ok peek_run,
      hl, Option.getD_some, pure_bind, run_bind_ok next_run, run_bind_ok hv,
      expect, run_bind_ok (accept_yes ⟨_,b,hr⟩), ↓reduceIte, finish_run _ _ hr]
  | product h ih =>
    intro n hn
    exact .one ⟨progress h, ih n hn⟩
  | times hl op hr a b =>
    intro n hn
    have hi := progress hl
    have hj := progress hr
    exact .more ⟨hi,a n (by omega)⟩ ⟨_,op⟩ (b n (by omega))
  | sum h ih =>
    intro n hn _ hj hm
    exact .one ⟨progress h, chainRight_complete (fun _ _ _ h => h) (ih n hn) hj hm⟩
  | plus hl op hr a b =>
    intro n hn _ hk hm
    have hi := progress hl
    have hj := progress hr
    have hh := chainRight_complete (fun _ _ _ h => h) (a n (by omega)) (in_bounds op)
      (excludes op (by simp))
    exact .more ⟨hi,hh⟩ ⟨_,op⟩ (b n (by omega) hk hm)

theorem length_complete (h : LengthSyntax (At ts) .sum i x j)
    (hj : j < ts.size) (hm : ¬ SymbolAt ts j "*") (hp : ¬ SymbolAt ts j "+") :
    Reads length ts i x j :=
  produces_sum (n := ts.size-i) (produces h) (progress h) (by omega) hj hm hp

theorem map_terminal {A B level} (h : LengthSyntax A level i x j)
    (f : ∀ i k s, k ≠ .eof → A i k s → B i k s) : LengthSyntax B level i x j := by
  induction h with
  | var ht => exact .var (f _ _ _ (by simp) ht)
  | const ht hd => exact .const (f _ _ _ (by simp) ht) hd
  | paren hl _ hr ih => exact .paren (f _ _ _ (by simp) hl) ih (f _ _ _ (by simp) hr)
  | product _ ih => exact .product ih
  | times _ ht _ a b => exact .times a (f _ _ _ (by simp) ht) b
  | sum _ ih => exact .sum ih
  | plus _ ht _ a b => exact .plus a (f _ _ _ (by simp) ht) b

theorem endpoints {A level} (h : LengthSyntax A level i x j) :
    ∃ k l a b, A i k a ∧ A (j-1) l b ∧ k ≠ .eof ∧ l ≠ .eof ∧
      x.span = ⟨a.start,b.stop⟩ := by
  induction h with
  | var ht | const ht _ => exact ⟨_,_,_,_,ht,ht,by simp,by simp,rfl⟩
  | paren hl _ hr _ => exact ⟨_,_,_,_,hl,hr,by simp,by simp,rfl⟩
  | sum _ ih | product _ ih => exact ih
  | times _ _ _ a b | plus _ _ _ a b =>
    obtain ⟨_,_,_,_,hl,_,ha,_,he⟩ := a
    obtain ⟨_,_,_,_,_,hr,_,hb,hf⟩ := b
    exact ⟨_,_,_,_,hl,hr,ha,hb,by simp [join,he,hf]⟩

theorem source_at {source k s} (h : Lexer.Stream 0 source.toList ts.toList)
    (hk : k ≠ .eof) (ht : At ts i k s) : SourceAt source ts i k s := by
  obtain ⟨g,hg⟩ := ht
  exact ⟨⟨g,hg⟩, h.slice (t := ⟨k,s,g⟩) (by simpa using Array.mem_of_getElem? hg) hk⟩

theorem last_eof {source : String} (h : Lexer.Stream 0 source.toList ts.toList) :
    ∃ p, At ts (ts.size-1) .eof ⟨p,p⟩ ∧ p.offset = source.utf8ByteSize := by
  obtain ⟨pre,p,g,he,ho,_⟩ := h.ends
  have hs : ts.size - 1 = pre.length := by
    simpa using congrArg (fun xs : List Token => xs.length - 1) he
  refine ⟨p, ⟨g, ?_⟩, by simpa [byteSize] using ho⟩
  rw [hs, ← Array.getElem?_toList, he]
  simp

theorem terminal_before_eof {source : String} {k s} (hs : Lexer.Stream 0 source.toList ts.toList)
    (h : At ts i k s) (hne : k ≠ .eof) : i + 1 < ts.size := by
  obtain ⟨p,ht,_⟩ := last_eof hs
  have := in_bounds h
  have hn : i ≠ ts.size - 1 := by
    intro e
    subst i
    exact hne (congrArg Token.kind (Option.some.inj (h.choose_spec.symm.trans ht.choose_spec)))
  omega

private theorem before_eof {level} {source : String} (hs : Lexer.Stream 0 source.toList ts.toList)
    (h : LengthSyntax (At ts) level i x j) : j < ts.size := by
  obtain ⟨_,_,_,_,_,hj,_,hn,_⟩ := endpoints h
  have := terminal_before_eof hs hj hn
  omega

theorem length_source_iff {filename source} (h : tokenize filename source = .ok ts) :
    length.run ⟨ts,i⟩ = .ok (x,u) ↔
      u.tokens = ts ∧ LengthSyntax (SourceAt source ts) .sum i x u.index ∧
        ¬ SymbolAt ts u.index "*" ∧ ¬ SymbolAt ts u.index "+" := by
  have hs := tokenize_stream h
  constructor
  · intro hr
    obtain ⟨ht,hg,hm,hp⟩ := length_sound hr
    exact ⟨ht, map_terminal hg (fun _ _ _ => source_at hs), hm, hp⟩
  · rintro ⟨ht,hg,hm,hp⟩
    have ha : LengthSyntax (At ts) .sum i x u.index := map_terminal hg fun _ _ _ _ h => h.1
    subst ts
    exact length_complete ha (before_eof hs ha) hm hp

theorem length_whole_iff {filename source} (h : tokenize filename source = .ok ts) :
    Reads length ts 0 x (ts.size-1) ↔ LengthSyntax (SourceAt source ts) .sum 0 x (ts.size-1) := by
  obtain ⟨_,he,_⟩ := last_eof (tokenize_stream h)
  rw [Reads, length_source_iff h]
  exact ⟨fun a => a.2.1, fun hg => ⟨rfl,hg,excludes he (by simp),excludes he (by simp)⟩⟩

theorem span_bounds {source : String} {k l a b} (hs : Lexer.Stream 0 source.toList ts.toList)
    (ha : SourceAt source ts i k a) (hb : SourceAt source ts j l b) (hij : i ≤ j) :
    a.start.offset < b.stop.offset ∧ b.stop.offset ≤ source.utf8ByteSize := by
  obtain ⟨⟨g,hg⟩, _, hra, hna, _⟩ := ha
  obtain ⟨⟨f,hf⟩, _, hrb, hnb, _⟩ := hb
  have ba := hra.bounds hna
  have bb := hrb.bounds hnb
  by_cases eq : i = j
  · subst i
    have h := congrArg Token.span (Option.some.inj (hg.symm.trans hf))
    change a = b at h
    simpa [h] using bb
  · rw [← Array.getElem?_toList] at hg hf
    obtain ⟨hi, hg⟩ := List.getElem?_eq_some_iff.mp hg
    obtain ⟨hj, hf⟩ := List.getElem?_eq_some_iff.mp hf
    have ho := List.pairwise_iff_getElem.mp hs.ordered i j hi hj (by omega)
    simp only [hg,hf] at ho
    omega

theorem length_bounds {filename source level} (hs : tokenize filename source = .ok ts)
    (h : LengthSyntax (SourceAt source ts) level i x j) :
    i < j ∧ j < ts.size ∧ x.span.start.offset < x.span.stop.offset ∧
      x.span.stop.offset ≤ source.utf8ByteSize := by
  have hi := progress h
  have ht := tokenize_stream hs
  refine ⟨hi, before_eof ht (map_terminal h fun _ _ _ _ h => h.1), ?_⟩
  obtain ⟨_,_,_,_,ha,hb,_,_,he⟩ := endpoints h
  rw [he]
  have hx := span_bounds ht ha hb (show i ≤ j-1 by omega)
  exact hx

end Silmaril.Proofs.Logic.Lem.Surface.Parser
