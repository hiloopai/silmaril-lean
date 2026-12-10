module

public import Silmaril.Logic.Lem.Surface.Parser.Program.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Modules.Thms
public import Silmaril.Logic.Lem.Surface.Parser.TypeGroups.Thms
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Sequences
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Modules
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Targets
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Values

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

theorem program_range {d} (h : ProgramItem ts i d j) : ∃ k, DeclRange ts i k j d.span := by
  cases h with
  | moduleItem hx => exact hx.range
  | _ => exact ⟨_,‹DeclRange ..›⟩

private theorem program_covers {d} (h : ProgramItem ts i d j) : ∃ s, Covers ts i j s :=
  decl_covers (program_range h)

theorem program_member {ds d} (h : Series Eq (ProgramItem ts) i ds j) (hm : d ∈ ds) :
    ∃ a b, i ≤ a ∧ b ≤ j ∧ ProgramItem ts a d b :=
  range_member (fun _ _ _ => program_range) h hm

theorem program_ordered {source : String} {ds} (hs : Lexer.Stream 0 source.toList ts.toList)
    (h : Series Eq (ProgramItem ts) i ds j) :
    ds.Pairwise (fun d e => d.span.stop.offset ≤ e.span.start.offset) :=
  range_ordered (fun _ _ _ => program_range) hs h

private abbrev ProducesDecl (ts : Array Token) (i : Nat) (v : DeclNode) (j : Nat) :=
  (∃ s, Covers ts i j s) ∧ ∀ s k, DeclRange ts i j k s → ProgramItem ts i ⟨s,v⟩ k

private theorem claim_sound {c v} (hc : SymbolAt ts i (claimWord c))
    (h : (claim c).run ⟨ts,i+1⟩ = .ok (v,u)) :
    u.tokens = ts ∧ ProducesDecl ts i v u.index := by
  unfold claim at h
  obtain ⟨_,_,hf,h⟩ := step (fun _ _ _ => targets_sound) h
  obtain ⟨_,_,hn,h⟩ := step (fun _ _ _ => name_sound) h
  obtain ⟨ha,h⟩ := expectedStep h
  obtain ⟨_,_,he,h⟩ := step (r := Full ts) (fun _ _ _ h => ⟨(expr_sound h).1,(expr_sound h).2.1⟩) h
  cases h
  have hs := covers_join (covers_one hc.choose_spec (by simp)) (expr_covers he)
    (by have := targets_le hf; have := hn.covers.1; omega)
  exact ⟨rfl,⟨_,hs⟩,fun _ _ => .claim hc hf hn ha he⟩

private theorem actions_sound {act v} (ha : ActionSyntax ts i act j)
    (h : (modules act).run ⟨ts,j⟩ = .ok (v,u)) :
    u.tokens = ts ∧ ProducesDecl ts i v u.index := by
  obtain ⟨_,hc⟩ := action_covers ha
  obtain ⟨_,hb,_⟩ := nameStart_run ts j
  rw [modules,run_bind_ok hb] at h
  split at h
  · obtain ⟨ps,w,hp,h⟩ := bind_inv h
    obtain ⟨ht,hn,hg⟩ := some_series (test := nameStart)
      (fun i => let ⟨b,hb,_⟩ := nameStart_run ts i; ⟨b,hb⟩) (fun _ _ _ => path_sound) hp
    obtain ⟨_,hr⟩ := series_covers (fun _ _ _ h => let ⟨_,hr⟩ := path_covers h; ⟨_,hr⟩) hg hn
    cases h
    exact ⟨ht,⟨_,covers_join hc hr (Nat.le_refl _)⟩,fun _ _ hr => .moduleItem (.paths ha hn hg hr)⟩
  · obtain ⟨_,_,hf,h⟩ := step (fun _ _ _ => targets_sound) h
    obtain ⟨xs,w,hx,h⟩ := bind_inv h
    obtain ⟨ht,hn,hg⟩ := some_series (fun _ => ⟨_,rfl⟩) (fun _ _ _ => backend_sound) hx
    obtain ⟨_,hr⟩ := series_covers (by
      rintro _ _ _ ⟨⟨_,hs⟩,rfl⟩; exact ⟨_,covers_one hs (by simp)⟩) hg hn
    cases h
    exact ⟨ht,⟨_,covers_join hc hr (targets_le hf)⟩,fun _ _ => .backends ha hf hn hg⟩

private theorem no_quant (h : (quantification false).run ⟨ts,i⟩ = .ok (none,u)) : u = ⟨ts,i⟩ := by
  unfold quantification at h
  by_cases he : SymbolAt ts i "forall"
  · simp only [run_bind_ok (accept_yes he),↓reduceIte] at h
    repeat' first | obtain ⟨_,_,_,h⟩ := bind_inv h | split at h | cases h
  · rw [run_bind_ok (accept_no he)] at h; cases h; rfl

private theorem spec_sound {x a t}
    (h : scheme.run ⟨ts,i⟩ = .ok (t,u)) (hf : ProgramDecl (.spec x a t)) :
    u.tokens = ts ∧ t.quant = none ∧ TypeSyntax ts .ty i t.body u.index := by
  cases hf
  unfold scheme at h
  obtain ⟨q,w,hq,h⟩ := bind_inv h
  obtain ⟨_,_,ht,h⟩ := bind_inv h
  cases h
  cases no_quant hq
  exact ⟨(ty_sound ht).1,rfl,(ty_sound ht).2.1⟩

private abbrev Program (ds : List Decl) := ∀ d ∈ ds, ProgramDecl d.val

private theorem program_decl {p : P (List Decl)} {d}
    (hp : ∀ i ds u, p.run ⟨ts,i⟩ = .ok (ds,u) → Program ds →
      u.tokens = ts ∧ ds ≠ [] ∧ Series Eq (ProgramItem ts) i ds u.index)
    (h : (declaration p).run ⟨ts,i⟩ = .ok (d,u)) (hf : ProgramDecl d.val) :
    u.tokens = ts ∧ ∀ k, (k = u.index ∨ Separator ts ";;" u.index k) → ProgramItem ts i d k := by
  simp only [declaration,located,run_bind_ok current_run] at h
  obtain ⟨y,⟨tt,j⟩,hy,h⟩ := bind_inv h
  have hf : ProgramDecl y := by cases h; exact hf
  have hprod : tt = ts ∧ ProducesDecl ts i y j := by
    rw [run_bind_ok peek_run] at hy
    cases he : ts[i]? with
    | none => rw [he] at hy; cases hy
    | some v =>
      obtain ⟨kind,s,g⟩ := v
      simp only [he,Option.getD_some] at hy
      split at hy <;> try rw [run_bind_ok next_run] at hy
      · obtain ⟨_,_,hv,hy⟩ := step value_sound hy
        cases hy
        exact ⟨rfl,value_covers hv,fun _ _ => .value hv⟩
      · obtain ⟨⟨x,a⟩,⟨tt',k⟩,hx,hy⟩ := bind_inv hy
        obtain ⟨ht,m,l,hn,ha,hc,hk⟩ := specName_sound hx
        change tt' = ts at ht
        change k = l+1 at hk
        subst tt' k
        obtain ⟨⟨q,t⟩,w,ht,hy⟩ := bind_inv hy
        cases hy
        obtain ⟨hu,rfl,hg⟩ := spec_sound ht hf
        have cr := covers_join (covers_one ⟨g,he⟩ (by simp)) hg.covers
          (by have := hn.covers.1; have := ascii_le ha; omega)
        exact ⟨hu,⟨_,cr⟩,fun _ _ hr => .moduleItem (.spec ⟨s,g,he⟩ hn ha hc hg hr)⟩
      · obtain ⟨_,_,hs,hy⟩ := step (sepBy_sound (fun _ _ _ => typeDef_sound)) hy
        obtain ⟨_,hc⟩ := separated_covers hs (fun _ _ _ hd => hd.covers)
        cases hy
        have cr := covers_join (covers_one ⟨g,he⟩ (by simp)) hc (Nat.le_refl _)
        exact ⟨rfl,⟨_,cr⟩,fun _ _ => .types ⟨s,g,he⟩ hs⟩
      · obtain ⟨x,k,hn,hy⟩ := step (fun _ _ _ => name_sound) hy
        split at hy <;> try cases hy
        rename_i hu
        obtain ⟨eq,hy⟩ := expectedStep hy
        have hl := hn.covers.1
        by_cases hb : SymbolAt ts (k+1) "struct"
        · simp only [run_bind_ok (accept_yes hb),↓reduceIte] at hy
          obtain ⟨ds,⟨tt',r⟩,hd,hy⟩ := bind_inv hy
          obtain ⟨hend,hy⟩ := expectedStep hy
          cases hy
          cases hf
          obtain ⟨ht,hne,hds⟩ := hp _ _ _ hd ‹_›
          change tt = ts at ht
          subst tt
          have hj : k+2 < r := (series_covers (fun _ _ _ => program_covers) hds hne).choose_spec.1
          have cr := covers_join (covers_one ⟨g,he⟩ (by simp)) (covers_one hend.choose_spec (by simp)) (by omega)
          exact ⟨rfl,⟨_,cr⟩,fun _ _ => .body ⟨s,g,he⟩ hn hu eq hb hne hds hend⟩
        · simp only [run_bind_ok (accept_no hb),Bool.false_eq_true,↓reduceIte] at hy
          obtain ⟨_,_,hg,hy⟩ := step (fun _ _ _ => path_sound) hy
          cases hy
          have cr := covers_join (covers_one ⟨g,he⟩ (by simp)) hg.covers.choose_spec (by omega)
          exact ⟨rfl,⟨_,cr⟩,fun _ _ hr => .moduleItem (.alias ⟨s,g,he⟩ hn hu eq hg hr)⟩
      · by_cases hi : SymbolAt ts (i+1) "import"
        · rw [run_bind_ok (accept_yes hi)] at hy
          exact actions_sound (.openImport ⟨s,g,he⟩ hi) hy
        · rw [run_bind_ok (accept_no hi)] at hy
          exact actions_sound (.openOnly ⟨s,g,he⟩) hy
      · by_cases hi : SymbolAt ts (i+1) "import"
        · rw [run_bind_ok (accept_yes hi)] at hy
          exact actions_sound (.includeImport ⟨s,g,he⟩ hi) hy
        · rw [run_bind_ok (accept_no hi)] at hy
          exact actions_sound (.includeOnly ⟨s,g,he⟩) hy
      · exact actions_sound (.importOnly ⟨s,g,he⟩) hy
      · unfold classDef at hy
        repeat' obtain ⟨_,_,_,hy⟩ := bind_inv hy
        cases hy; cases hf
      · unfold instanceDef at hy
        repeat' obtain ⟨_,_,_,hy⟩ := bind_inv hy
        cases hy; cases hf
      · unfold instanceDef at hy
        repeat' obtain ⟨_,_,_,hy⟩ := bind_inv hy
        cases hy; cases hf
      · repeat' obtain ⟨_,_,_,hy⟩ := bind_inv hy
        cases hy; cases hf
      · repeat' obtain ⟨_,_,_,hy⟩ := bind_inv hy
        cases hy; cases hf
      · exact claim_sound (c := .assertion) ⟨s,g,he⟩ hy
      · exact claim_sound (c := .lemma) ⟨s,g,he⟩ hy
      · exact claim_sound (c := .theorem) ⟨s,g,he⟩ hy
      · cases hy
  obtain ⟨rfl,⟨s,hc⟩,hh⟩ := hprod
  rw [current_start hc,finish_cover hc] at h
  cases h
  exact ⟨rfl,fun _ hk => hh _ _ ⟨hc,hk⟩⟩

private theorem many_members {α} {test : P Bool} {p : P α} {s xs}
    (n : Nat) (acc : List α) (h : (manyLoop test p acc n).run s = .ok (xs,u)) :
    ∀ x ∈ acc, x ∈ xs := by
  induction n generalizing s acc with
  | zero => rw [manyLoop] at h; cases h
  | succ n ih =>
    rw [manyLoop] at h
    obtain ⟨b,_,_,h⟩ := bind_inv h
    cases b
    · cases h; simp
    · obtain ⟨_,_,_,h⟩ := bind_inv h
      exact fun x hx => ih _ h x (List.mem_cons_of_mem _ hx)

-- The restriction concerns only the returned AST. Each item of the loop
-- survives in its result, so the restriction also holds of nested items.
private theorem some_program {test : P Bool} {p : P Decl} {xs}
    (ht : ∀ i, ∃ b, Reads test ts i b i)
    (hp : ∀ i x u, p.run ⟨ts,i⟩ = .ok (x,u) → ProgramDecl x.val → u.tokens = ts ∧ ProgramItem ts i x u.index)
    (h : (someItems test p).run ⟨ts,i⟩ = .ok (xs,u)) (hf : Program xs) :
    u.tokens = ts ∧ xs ≠ [] ∧ Series Eq (ProgramItem ts) i xs u.index := by
  have loop {xs u} (hf : Program xs) (n : Nat) (i : Nat) (acc : List Decl)
      (h : (manyLoop test p acc n).run ⟨ts,i⟩ = .ok (xs,u)) :
      ∃ ys, xs = acc.reverse ++ ys ∧ u.tokens = ts ∧ Series Eq (ProgramItem ts) i ys u.index := by
    induction n generalizing i acc with
    | zero => rw [manyLoop] at h; cases h
    | succ n ih =>
      obtain ⟨b,hb⟩ := ht i
      rw [manyLoop,run_bind_ok hb] at h
      cases b
      · cases h; exact ⟨[],by simp,rfl,.nil⟩
      · obtain ⟨x,⟨tt,j⟩,hx,h⟩ := bind_inv h
        have hm := many_members n (x::acc) h x (by simp)
        obtain ⟨he,hg⟩ := hp _ _ _ hx (hf x hm)
        change tt = ts at he
        subst tt
        obtain ⟨ys,hys,he,hs⟩ := ih _ _ h
        exact ⟨x::ys,by simp [hys],he,.cons rfl hg hs⟩
  obtain ⟨x,⟨tt,j⟩,hx,h⟩ := bind_inv h
  obtain ⟨ys,_,hy,h⟩ := bind_inv h
  cases h
  obtain ⟨he,hx⟩ := hp _ _ _ hx (hf x (by simp))
  change tt = ts at he
  subst tt
  obtain ⟨_,rfl,he,hs⟩ := loop (fun d hd => hf d (List.mem_cons_of_mem _ hd)) (ts.size-j) j [] hy
  exact ⟨he,by simp,.cons rfl hx hs⟩

private theorem program_block {ds}
    (n : Nat) (h : (declarations n).run ⟨ts,i⟩ = .ok (ds,u)) (hf : Program ds) :
    u.tokens = ts ∧ ds ≠ [] ∧ Series Eq (ProgramItem ts) i ds u.index := by
  induction n generalizing ds i u with
  | zero => rw [declarations] at h; cases h
  | succ n ih =>
    rw [declarations] at h
    refine some_program ?_ ?_ h hf
    · intro i; exact ⟨_,rfl⟩
    intro i d u h hd
    obtain ⟨v,⟨tt,j⟩,hv,h⟩ := bind_inv h
    have hv' : ProgramDecl v.val := by obtain ⟨_,_,_,h⟩ := bind_inv h; cases h; exact hd
    obtain ⟨he,hd⟩ := program_decl (fun _ _ _ => ih) hv hv'
    change tt = ts at he
    subst tt
    by_cases hs : SymbolAt ts j ";;"
    · rw [run_bind_ok (accept_yes hs)] at h
      cases h
      exact ⟨rfl,hd _ (.inr ⟨hs,rfl⟩)⟩
    · rw [run_bind_ok (accept_no hs)] at h
      cases h
      exact ⟨rfl,hd _ (.inl rfl)⟩

theorem program_sound {source : String} {ds} (hs : Lexer.Stream 0 source.toList ts.toList)
    (hf : ∀ d ∈ ds, ProgramDecl d.val) (h : file.run ⟨ts,i⟩ = .ok (ds,u)) :
    u = ⟨ts,ts.size-1⟩ ∧ ds ≠ [] ∧ Series Eq (ProgramItem ts) i ds (ts.size-1) :=
  file_interval (shape := Program) hs (fun _ _ _ => program_covers) (fun n _ _ _ => program_block n) hf h

end Silmaril.Proofs.Logic.Lem.Surface.Parser
