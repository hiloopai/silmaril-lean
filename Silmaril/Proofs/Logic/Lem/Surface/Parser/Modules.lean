module

public import Silmaril.Logic.Lem.Surface.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Declarations
public import Silmaril.Logic.Lem.Surface.Parser.Modules.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Types.Thms
import all Silmaril.Logic.Lem.Surface.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Names
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Types

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private theorem allowed {op} (hf : moduleFragment ts = true) (h : SymbolAt ts i op) :
    (!moduleExclusions.contains op) = true := by
  obtain ⟨s,g,ht⟩ := h
  exact List.all_eq_true.mp hf _ (by simpa using Array.mem_of_getElem? ht)

private theorem series_covers {α} {item : Nat → α → Nat → Prop}
    (hc : ∀ i x j, item i x j → ∃ s, Covers ts i j s)
    {xs} (h : Series Eq item i xs j) (hne : xs ≠ []) : ∃ s, Covers ts i j s := by
  induction h with
  | nil => contradiction
  | @cons _ _ _ _ _ ys he hx h ih =>
    subst_vars
    obtain ⟨s,hs⟩ := hc _ _ _ hx
    by_cases hn : ys = []
    · subst ys
      cases h
      exact ⟨s,hs⟩
    · obtain ⟨r,hr⟩ := ih hn
      exact ⟨_,covers_join hs hr (Nat.le_refl _)⟩

private theorem backend_sound {x} (h : backend.run ⟨ts,i⟩ = .ok (x,u)) :
    u.tokens = ts ∧ BackendSyntax ts i x u.index := by
  rw [backend, run_bind_ok peek_run] at h
  cases he : ts[i]? with
  | none => rw [he] at h; cases h
  | some t =>
    obtain ⟨k,s,g⟩ := t
    simp only [he,Option.getD_some] at h
    split at h <;> cases h
    exact ⟨rfl,⟨s,g,he⟩,rfl⟩

private theorem backend_read {x} (h : BackendSyntax ts i x j) : Reads backend ts i x j := by
  obtain ⟨⟨_,_,ht⟩,rfl⟩ := h
  simp only [Reads,backend,run_bind_ok peek_run,ht,Option.getD_some,run_bind_ok next_run]; rfl

private theorem specName_sound {x a} (h : specName.run ⟨ts,i⟩ = .ok ((x,a),u)) :
    u.tokens = ts ∧ ∃ j k, NameSyntax ts i x j ∧ AsciiSyntax ts j a k ∧
      SymbolAt ts k ":" ∧ u.index = k+1 := by
  unfold specName at h
  obtain ⟨y,⟨tt,j⟩,hy,h⟩ := bind_inv h
  obtain ⟨he,hy⟩ := name_sound hy
  change tt = ts at he
  subst tt
  by_cases hj : SymbolAt ts j "["
  · simp only [run_bind_ok (accept_yes hj), ↓reduceIte, pure_bind] at h
    obtain ⟨z,⟨tt,k⟩,hz,h⟩ := bind_inv h
    obtain ⟨he,⟨s,hk⟩,hm⟩ := backend_sound hz
    change tt = ts at he
    change k = j + 2 at hm
    subst tt k
    obtain ⟨_,_,hb,h⟩ := bind_inv h
    obtain ⟨rfl,bracket⟩ := expect_sound hb
    obtain ⟨_,_,hc,h⟩ := bind_inv h
    obtain ⟨rfl,colon⟩ := expect_sound hc
    cases h
    exact ⟨rfl,j,j+3,hy,.some hj hk bracket,colon,rfl⟩
  · simp only [run_bind_ok (accept_no hj), Bool.false_eq_true, ↓reduceIte, pure_bind] at h
    obtain ⟨_,_,hc,h⟩ := bind_inv h
    obtain ⟨rfl,colon⟩ := expect_sound hc
    cases h
    exact ⟨rfl,j,j,hy,.none,colon,rfl⟩

private theorem action_covers {act} (h : ActionSyntax ts i act j) : ∃ s, Covers ts i j s := by
  cases h with
  | openOnly h | importOnly h | includeOnly h => exact ⟨_,covers_one h.choose_spec (by simp)⟩
  | openImport a b | includeImport a b =>
    exact ⟨_,covers_join (covers_one a.choose_spec (by simp))
      (covers_one b.choose_spec (by simp)) (Nat.le_refl _)⟩

private theorem targets_all (h : moduleFragment ts = true) : Reads targets ts i .all i := by
  have a : ¬ SymbolAt ts i "non_exec" := by intro e; have := allowed h e; contradiction
  have b : ¬ SymbolAt ts i "{" := by intro e; have := allowed h e; contradiction
  have c : ¬ SymbolAt ts i "~{" := by intro e; have := allowed h e; contradiction
  simp only [Reads, targets, run_bind_ok (accept_no a), run_bind_ok (accept_no b),
    run_bind_ok (accept_no c), Bool.false_eq_true, ↓reduceIte]
  rfl

private def Production (ts : Array Token) (i : Nat) (d : DeclNode) (j : Nat) : Prop :=
  (∃ s, Covers ts i j s) ∧ ∀ s k, DeclRange ts i j k s → ModuleItem ts i ⟨s,d⟩ k

private theorem modules_sound {act d} (hf : moduleFragment ts = true)
    (ha : ActionSyntax ts i act j) (h : (modules act).run ⟨ts,j⟩ = .ok (d,u)) :
    u.tokens = ts ∧ Production ts i d u.index := by
  obtain ⟨s,hc⟩ := action_covers ha
  obtain ⟨b,hb,_⟩ := nameStart_run ts j
  rw [modules, run_bind_ok hb] at h
  split at h
  · obtain ⟨ps,w,hp,h⟩ := bind_inv h
    obtain ⟨ht,hn,hg⟩ := some_series (test := nameStart)
      (fun i => let ⟨b,hb,_⟩ := nameStart_run ts i; ⟨b,hb⟩) (fun _ _ _ => path_sound) hp
    obtain ⟨r,hr⟩ := series_covers (fun _ _ _ h => let ⟨_,hr⟩ := path_covers h; ⟨_,hr⟩) hg hn
    cases h
    exact ⟨ht, ⟨_,covers_join hc hr (Nat.le_refl _)⟩, fun _ _ => .paths ha hn hg⟩
  · rw [run_bind_ok (targets_all hf)] at h
    obtain ⟨xs,w,hx,h⟩ := bind_inv h
    obtain ⟨ht,hn,hg⟩ := some_series (fun _ => ⟨_,rfl⟩) (fun _ _ _ => backend_sound) hx
    have hc' i x j (h : BackendSyntax ts i x j) : ∃ s, Covers ts i j s := by
      obtain ⟨⟨s,hs⟩,rfl⟩ := h
      exact ⟨s,covers_one hs (by simp)⟩
    obtain ⟨r,hr⟩ := series_covers hc' hg hn
    cases h
    exact ⟨ht, ⟨_,covers_join hc hr (Nat.le_refl _)⟩, fun _ _ => .backends ha hn hg⟩

theorem item_range {d} (h : ModuleItem ts i d j) : ∃ k, DeclRange ts i k j d.span := by
  cases h <;> exact ⟨_,‹DeclRange ..›⟩

private theorem decl_covers {t} (h : ∃ k, DeclRange ts i k j t) : ∃ s, Covers ts i j s := by
  obtain ⟨k,hr,rfl | ⟨hs,rfl⟩⟩ := h
  · exact ⟨_,hr⟩
  · exact ⟨_,covers_join hr (covers_one hs.choose_spec (by simp)) (Nat.le_refl _)⟩

private theorem item_covers {d} (h : ModuleItem ts i d j) : ∃ s, Covers ts i j s :=
  decl_covers (item_range h)

private theorem ascii_le {x} (h : AsciiSyntax ts i x j) : i ≤ j := by
  cases h <;> omega

private theorem decl_sound {p : P (List Decl)} {d} (hf : moduleFragment ts = true)
    (hp : ∀ i ds u, p.run ⟨ts,i⟩ = .ok (ds,u) →
      u.tokens = ts ∧ ds ≠ [] ∧ Series Eq (ModuleItem ts) i ds u.index)
    (h : (declaration p).run ⟨ts,i⟩ = .ok (d,u)) :
    u.tokens = ts ∧ ∀ k, (k = u.index ∨ Separator ts ";;" u.index k) → ModuleItem ts i d k := by
  simp only [declaration, located, run_bind_ok current_run] at h
  obtain ⟨y,⟨tt,j⟩,hy,h⟩ := bind_inv h
  have hprod : tt = ts ∧ Production ts i y j := by
    rw [run_bind_ok peek_run] at hy
    cases he : ts[i]? with
    | none => rw [he] at hy; cases hy
    | some v =>
      obtain ⟨kind,s,g⟩ := v
      simp only [he, Option.getD_some] at hy
      split at hy <;> first
        | have hb := allowed hf ⟨s,g,he⟩; contradiction
        | cases hy
        | skip
      all_goals rw [run_bind_ok next_run] at hy
      · obtain ⟨⟨x,a⟩,⟨tt',k⟩,hx,hy⟩ := bind_inv hy
        obtain ⟨ht,m,l,hn,ha,hc,hk⟩ := specName_sound hx
        change tt' = ts at ht
        change k = l+1 at hk
        subst tt' k
        have hq : ¬ SymbolAt ts (l+1) "forall" := by intro h; have := allowed hf h; contradiction
        have eq : Reads (quantification false) ts (l+1) none (l+1) := by
          rw [Reads, quantification, run_bind_ok (accept_no hq)]
          rfl
        simp only [scheme,bind_assoc,run_bind_ok eq,pure_bind] at hy
        obtain ⟨t,w,ht,hy⟩ := bind_inv hy
        obtain ⟨hu,hg,_⟩ := ty_sound ht
        cases hy
        have hle := hn.covers.1
        have hle' := ascii_le ha
        have cr := covers_join (covers_one ⟨g,he⟩ (by simp)) hg.covers (by omega)
        exact ⟨hu,⟨_,cr⟩,fun _ _ => .spec ⟨s,g,he⟩ hn ha hc hg⟩
      · obtain ⟨x,⟨tt',k⟩,hx,hy⟩ := bind_inv hy
        obtain ⟨ht,hn⟩ := name_sound hx
        change tt' = ts at ht
        subst tt'
        split at hy <;> try cases hy
        rename_i hu
        obtain ⟨_,_,heq,hy⟩ := bind_inv hy
        obtain ⟨rfl,eq⟩ := expect_sound heq
        have hle : i+1 < k := hn.covers.1
        by_cases hb : SymbolAt ts (k+1) "struct"
        · rw [run_bind_ok (accept_yes hb)] at hy
          simp only [↓reduceIte] at hy
          obtain ⟨ds,⟨tt',r⟩,hd,hy⟩ := bind_inv hy
          obtain ⟨ht,hne,hds⟩ := hp _ _ _ hd
          change tt' = ts at ht
          subst tt'
          obtain ⟨_,_,hend,hy⟩ := bind_inv hy
          obtain ⟨rfl,stop⟩ := expect_sound hend
          cases hy
          obtain ⟨_,hh⟩ := series_covers (fun _ _ _ => item_covers) hds hne
          have hj : k+2 < r := hh.1
          have cr := covers_join (covers_one ⟨g,he⟩ (by simp))
            (covers_one stop.choose_spec (by simp)) (show i+1 ≤ r by omega)
          exact ⟨rfl,⟨_,cr⟩,fun _ _ => .body ⟨s,g,he⟩ hn hu eq hb hne hds stop⟩
        · rw [run_bind_ok (accept_no hb)] at hy
          simp only [Bool.false_eq_true, ↓reduceIte] at hy
          obtain ⟨q,w,hq,hy⟩ := bind_inv hy
          obtain ⟨ht,hg⟩ := path_sound hq
          cases hy
          obtain ⟨_,hc⟩ := path_covers hg
          have cr := covers_join (covers_one ⟨g,he⟩ (by simp)) hc (show i+1 ≤ k+1 by omega)
          exact ⟨ht,⟨_,cr⟩,fun _ _ => .alias ⟨s,g,he⟩ hn hu eq hg⟩
      · by_cases hi : SymbolAt ts (i+1) "import"
        · rw [run_bind_ok (accept_yes hi)] at hy
          exact modules_sound hf (.openImport ⟨s,g,he⟩ hi) hy
        · rw [run_bind_ok (accept_no hi)] at hy
          exact modules_sound hf (.openOnly ⟨s,g,he⟩) hy
      · by_cases hi : SymbolAt ts (i+1) "import"
        · rw [run_bind_ok (accept_yes hi)] at hy
          exact modules_sound hf (.includeImport ⟨s,g,he⟩ hi) hy
        · rw [run_bind_ok (accept_no hi)] at hy
          exact modules_sound hf (.includeOnly ⟨s,g,he⟩) hy
      · exact modules_sound hf (.importOnly ⟨s,g,he⟩) hy
  obtain ⟨rfl,⟨s,hc⟩,hh⟩ := hprod
  rw [current_start hc, finish_cover hc] at h
  cases h
  exact ⟨rfl,fun _ hk => hh _ _ ⟨hc,hk⟩⟩

private theorem declarations_sound {ds} (hf : moduleFragment ts = true)
    (n : Nat) (h : (declarations n).run ⟨ts,i⟩ = .ok (ds,u)) :
    u.tokens = ts ∧ ds ≠ [] ∧ Series Eq (ModuleItem ts) i ds u.index := by
  induction n generalizing ds i u with
  | zero => rw [declarations] at h; cases h
  | succ n ih =>
    rw [declarations] at h
    refine some_series (fun _ => ⟨_,rfl⟩) ?_ h
    intro i d u h
    obtain ⟨v,⟨tt,j⟩,hv,h⟩ := bind_inv h
    obtain ⟨he,hd⟩ := decl_sound hf (fun _ _ _ => ih) hv
    change tt = ts at he
    subst tt
    by_cases hs : SymbolAt ts j ";;"
    · rw [run_bind_ok (accept_yes hs)] at h
      cases h
      exact ⟨rfl,hd _ (.inr ⟨hs,rfl⟩)⟩
    · rw [run_bind_ok (accept_no hs)] at h
      cases h
      exact ⟨rfl,hd _ (.inl rfl)⟩

theorem eof_index {source : String} {s} (hs : Lexer.Stream 0 source.toList ts.toList)
    (h : At ts i .eof s) : i = ts.size-1 := by
  obtain ⟨pre,_,_,he,_,hn⟩ := hs.ends
  have hsize : ts.size = pre.length+1 := by simpa using congrArg List.length he
  have := in_bounds h
  by_cases hne : i = ts.size - 1
  · exact hne
  obtain ⟨g,hg⟩ := h
  rw [← Array.getElem?_toList, he, List.getElem?_append_left (show i < pre.length by omega)] at hg
  exact (hn _ (List.mem_of_getElem? hg) rfl).elim

private theorem eof_test (k : Kind) (h : (k == .eof) = true) : k = .eof := by
  cases k <;> first | rfl | contradiction

private theorem file_interval {item : Nat → Decl → Nat → Prop} {source : String} {ds} (hs : Lexer.Stream 0 source.toList ts.toList)
    (hc : ∀ i d j, item i d j → ∃ s, Covers ts i j s)
    (hd : ∀ n i ds u, (declarations n).run ⟨ts,i⟩ = .ok (ds,u) →
      u.tokens = ts ∧ ds ≠ [] ∧ Series Eq item i ds u.index)
    (h : file.run ⟨ts,i⟩ = .ok (ds,u)) :
    u = ⟨ts,ts.size-1⟩ ∧ ds ≠ [] ∧ Series Eq item i ds (ts.size-1) := by
  unfold file at h
  rw [run_bind_ok (show Reads remaining ts i (ts.size-i) i from rfl)] at h
  obtain ⟨xs,⟨tt,j⟩,hx,h⟩ := bind_inv h
  obtain ⟨he,hne,hg⟩ := hd _ _ _ _ hx
  change tt = ts at he
  subst tt
  obtain ⟨s,hc⟩ := series_covers hc hg hne
  have hj : j < ts.size := (hc.bounds hs).1
  simp only [run_bind_ok peek_run, Array.getElem?_eq_getElem hj, Option.getD_some] at h
  split at h <;> cases h
  rename_i hk
  have ht : At ts j .eof ts[j].span := by
    refine ⟨ts[j].gap,?_⟩
    rw [Array.getElem?_eq_getElem hj, ← eof_test _ hk]
  have eq := eof_index hs ht
  subst j
  exact ⟨rfl,hne,hg⟩

theorem file_sound {source : String} {ds} (hs : Lexer.Stream 0 source.toList ts.toList)
    (hf : moduleFragment ts = true) (h : file.run ⟨ts,i⟩ = .ok (ds,u)) :
    u = ⟨ts,ts.size-1⟩ ∧ ds ≠ [] ∧ Series Eq (ModuleItem ts) i ds (ts.size-1) :=
  file_interval hs (fun _ _ _ => item_covers)
    (fun n _ _ _ => declarations_sound hf n) h

private theorem file_nonempty {ds} (h : file.run ⟨ts,i⟩ = .ok (ds,u)) : ds ≠ [] := by
  unfold file at h
  rw [run_bind_ok (show Reads remaining ts i (ts.size-i) i from rfl)] at h
  obtain ⟨xs,w,hx,h⟩ := bind_inv h
  obtain ⟨_,_,_,h⟩ := bind_inv h
  split at h <;> cases h
  cases e : ts.size-i with
  | zero => rw [e,declarations] at hx; cases hx
  | succ n =>
    rw [e,declarations] at hx
    unfold someItems at hx
    obtain ⟨_,_,_,hx⟩ := bind_inv hx
    obtain ⟨_,_,_,hx⟩ := bind_inv hx
    cases hx
    simp

theorem parseFileNamed_output {filename source f} (h : parseFileNamed filename source = .ok f) :
    f.filename = filename ∧ f.source = source ∧ f.decls ≠ [] ∧
      ∃ ts u, tokenize filename source = .ok ts ∧ file.run ⟨ts,0⟩ = .ok (f.decls,u) := by
  unfold parseFileNamed at h
  cases hl : tokenize filename source with
  | error => rw [hl] at h; cases h
  | ok ts =>
    simp only [hl, bind, Except.bind] at h
    cases he : file.run ⟨ts,0⟩ with
    | error => rw [he] at h; cases h
    | ok pair =>
      obtain ⟨ds,u⟩ := pair
      rw [he] at h
      cases h
      exact ⟨rfl,rfl,file_nonempty he,ts,u,rfl,he⟩

theorem parseFileNamed_modules {filename source ts f} (hl : tokenize filename source = .ok ts)
    (hf : moduleFragment ts = true) (h : parseFileNamed filename source = .ok f) :
    f.filename = filename ∧ f.source = source ∧ f.decls ≠ [] ∧
      Series Eq (ModuleItem ts) 0 f.decls (ts.size-1) := by
  obtain ⟨hn,hs,hne,ts',u,he,hr⟩ := parseFileNamed_output h
  cases he.symm.trans hl
  exact ⟨hn,hs,hne,(file_sound (tokenize_stream hl) hf hr).2.2⟩

theorem covers_before {source : String} {s t k l} (hs : Lexer.Stream 0 source.toList ts.toList)
    (ha : Covers ts i j s) (hb : Covers ts k l t) (hle : j ≤ k) :
    s.stop.offset ≤ t.start.offset := by
  obtain ⟨hi,_,_,_,_,_,⟨_,hx⟩,_,_,rfl⟩ := ha
  obtain ⟨_,_,_,_,_,⟨_,hy⟩,_,_,_,rfl⟩ := hb
  rw [← Array.getElem?_toList] at hx hy
  obtain ⟨hx,hx'⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hy,hy'⟩ := List.getElem?_eq_some_iff.mp hy
  have hh := List.pairwise_iff_getElem.mp hs.ordered (j-1) k hx hy (by omega)
  simpa only [hx',hy'] using hh

private theorem range_le {k s} (h : DeclRange ts i j k s) : j ≤ k := by
  rcases h.2 with rfl | ⟨_,rfl⟩ <;> omega

section SourceOrder
variable {item : Nat → Decl → Nat → Prop}
variable (range : ∀ i d j, item i d j → ∃ k, DeclRange ts i k j d.span)
include range

private theorem range_block_le {ds} (h : Series Eq item i ds j) : i ≤ j := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons he hd _ ih => have := (decl_covers (range _ _ _ hd)).choose_spec.1; omega

private theorem range_member {ds d} (h : Series Eq item i ds j) (hm : d ∈ ds) :
    ∃ a b, i ≤ a ∧ b ≤ j ∧ item a d b := by
  induction h with
  | nil => simp at hm
  | cons he hd h ih =>
    cases he
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_,_,Nat.le_refl _,range_block_le range h,hd⟩
    · obtain ⟨a,b,ha,hb,hg⟩ := ih hm
      have hi := (decl_covers (range _ _ _ hd)).choose_spec.1
      exact ⟨a,b,by omega,hb,hg⟩

private theorem range_ordered {source : String} {ds} (hs : Lexer.Stream 0 source.toList ts.toList)
    (h : Series Eq item i ds j) :
    ds.Pairwise (fun d e => d.span.stop.offset ≤ e.span.start.offset) := by
  induction h with
  | nil => simp
  | cons _ hd h ih =>
    refine .cons ?_ ih
    intro e he
    obtain ⟨a,b,ha,_,he'⟩ := range_member range h he
    obtain ⟨_,hd⟩ := range _ _ _ hd
    obtain ⟨_,he'⟩ := range _ _ _ he'
    exact covers_before hs hd.1 he'.1 (Nat.le_trans (range_le hd) ha)

end SourceOrder

theorem block_member {ds d} (h : Series Eq (ModuleItem ts) i ds j) (hm : d ∈ ds) :
    ∃ a b, i ≤ a ∧ b ≤ j ∧ ModuleItem ts a d b :=
  range_member (fun _ _ _ => item_range) h hm

theorem block_ordered {source : String} {ds} (hs : Lexer.Stream 0 source.toList ts.toList)
    (h : Series Eq (ModuleItem ts) i ds j) :
    ds.Pairwise (fun d e => d.span.stop.offset ≤ e.span.start.offset) :=
  range_ordered (fun _ _ _ => item_range) hs h

end Silmaril.Proofs.Logic.Lem.Surface.Parser
