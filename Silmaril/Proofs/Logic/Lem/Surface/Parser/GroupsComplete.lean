module

public import Silmaril.Logic.Lem.Surface.Parser.TypeGroups.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Boundary.Thms
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Sequences
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.DelimitedLists
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.TypeComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.TypeGroups

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private abbrev NotVariant (ts : Array Token) (i : Nat) :=
  here ts i ≠ .sym "of" ∧ here ts i ≠ .sym "|"

private theorem not_variant {op} (h : SymbolAt ts i op) (ho : op ≠ "of") (hb : op ≠ "|") :
    NotVariant ts i := by simp [NotVariant,here_at h.choose_spec,ho,hb]

private abbrev LooksType (ts : Array Token) (i : Nat) :=
  Reads nameStart ts i false i ∨ ∃ x j, NameSyntax ts i x j ∧ NotVariant ts j

private theorem path_looks_type {p} (hp : PathSyntax ts i p j) (hf : NotVariant ts j) : LooksType ts i := by
  cases p
  obtain ⟨_,hn,hs⟩ := hp
  refine .inr ⟨_,_,hn,?_⟩
  cases hs with
  | nil => exact hf
  | cons hh _ _ => exact not_variant hh.1 (by simp) (by simp)

private theorem arg_excludes {l x op} (h : TypeSyntax ts l i x j) (hn : ArgFirst (.sym op) = false) :
    here ts i ≠ .sym op := by
  intro e
  have := (type_first h).1
  rw [e,hn] at this
  cases this

-- A grammatical abbreviation cannot have a variant marker after its
-- first name. Dots, type arguments, product and arrow each give a
-- different continuation. Parentheses around a type cannot name an infix.
private theorem type_looks_type {l x} (h : TypeSyntax ts l i x j) :
    l ≠ .arg → NotVariant ts j → LooksType ts i := by
  induction h using TypeSyntax.rec (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ => True) with
  | wild ht | var ht | backend ht | applyBackend ht _ _ _ =>
    exact fun _ _ => .inl (nameStart_no ht (by simp) (by simp))
  | paren ht hx _ _ => exact fun _ _ => .inl (nameStart_paren ht (arg_nonop (type_first hx).1))
  | named hp _ => exact fun _ hf => path_looks_type hp hf
  | applyName hp hs _ _ =>
    intro _ hf
    apply path_looks_type hp
    cases hs with
    | nil => exact hf
    | cons he hx _ => cases he; exact ⟨arg_excludes hx rfl,arg_excludes hx rfl⟩
  | simple _ ih | product _ ih | ty _ ih => exact fun _ hf => ih (by simp) hf
  | arrow _ ha _ ih _ => exact fun _ _ => ih (by simp) (not_variant ha (by simp) (by simp))
  | tuple _ hn hs _ ih _ =>
    intro _ _
    apply ih (by simp)
    cases hs with
    | nil => contradiction
    | cons hh _ _ => exact not_variant hh.1 (by simp) (by simp)
  | _ => intros; trivial

private theorem synonym_read {t} (he : SymbolAt ts i "=") (ht : TypeSyntax ts .ty (i+1) t j)
    (hf : TypeEnd ts j) (hg : NotVariant ts j) : Reads typeBody ts i (.abbrev t) j := by
  have hr := at_exclude (op := "<|") (arg_excludes ht rfl)
  have hb := at_exclude (op := "|") (arg_excludes ht rfl)
  have hv := ty_complete ht hf
  simp only [Reads,typeBody,run_bind_ok (accept_yes he),↓reduceIte,run_bind_ok (accept_no hr),
    run_bind_ok (accept_no hb),Bool.false_eq_true]
  rcases type_looks_type ht (by simp) hg with h | ⟨_,_,hx,ho,hb⟩
  · simp only [run_bind_ok h,Bool.false_eq_true,↓reduceIte,run_bind_ok hv]; rfl
  · simp only [run_bind_ok (nameStart_yes hx),↓reduceIte,run_bind_ok get_run,run_bind_ok (name_complete hx),
      run_bind_ok peek_run,run_bind_ok (set_run _),Bool.false_eq_true,run_bind_ok hv]
    rfl

private theorem ctor_read {v} (h : ConstructorSyntax ts i v j) (hf : TypeEnd ts j) (ho : ¬ SymbolAt ts j "of") :
    Reads ctor ts i v j := by
  cases h with
  | nullary hx =>
    rw [Reads,ctor,run_bind_ok (name_complete hx),run_bind_ok (accept_no ho)]
    rfl
  | args hx ha hs =>
    have hv := separated_read (p := typeApp ty) hs (delimited_bound hf) (delimited_exclude hf (by simp))
      (fun _ _ _ h => h.covers.1) (by
        intro a x b h he
        have nested : Nested ts ty (b-a) := fun _ _ _ h _ he => ty_complete h he
        apply type_app nested h (by omega)
        rcases he with he | rfl
        · exact ⟨⟨in_bounds he.choose_spec,excludes he.choose_spec (by simp)⟩,by rw [here_at he.choose_spec]; rfl⟩
        · exact (type_end hf).1.1)
    simp only [Reads,ctor,run_bind_ok (name_complete hx),run_bind_ok (accept_yes ha),↓reduceIte,run_bind_ok hv]
    rfl

private theorem variants_read {cs} (hs : Separated ts "|" (ConstructorSyntax ts) i cs j)
    (hf : TypeDefEnd ts j) : Reads (sepBy1 "|" ctor) ts i cs j :=
  separated_read hs (delimited_bound hf.1) hf.2.2.1 (fun _ _ _ h => (ctor_covers h).choose_spec.1)
    (by rintro _ _ _ h (he | rfl)
        · exact ctor_read h (.inr ⟨_,he,by simp⟩) (excludes he.choose_spec (by simp))
        · exact ctor_read h hf.1 hf.2.1)

private theorem first_marker {cs} (h : Separated ts "|" (ConstructorSyntax ts) i cs j)
    (hne : ∀ x, cs ≠ [(x,[])]) :
    ∃ x k, NameSyntax ts i x k ∧ (SymbolAt ts k "of" ∨ SymbolAt ts k "|") := by
  obtain ⟨_,_,_,rfl,hx,hs⟩ := h
  cases hx with
  | args hn ho _ => exact ⟨_,_,hn,.inl ho⟩
  | nullary hn =>
    cases hs with
    | nil => exact (hne _ rfl).elim
    | cons ht => exact ⟨_,_,hn,.inr ht.1⟩

private theorem typed_read {x} (h : TypedField ts i x j) (hf : TypeEnd ts j) : Reads namedType ts i x j := by
  cases h with
  | field hn ha ht =>
    rw [Reads,namedType,run_bind_ok (name_complete hn),run_bind_ok (expect_yes ha),run_bind_ok (ty_complete ht hf)]
    rfl

private theorem fields_complete {xs} (h : Semis ts (TypedField ts) i xs j)
    (hne : xs ≠ []) (he : SymbolAt ts j "|>") : Reads (semiList "|>" namedType false) ts i xs j := by
  apply semis_read h (fun _ => hne) he (by simp) (fun _ _ _ => typed_field_lt)
  intro a x b h _ _ he
  cases h with
  | field hn ha ht =>
    have hf : TypeEnd ts b := by rcases he with h | h <;> exact .inr ⟨_,h,by simp⟩
    refine ⟨at_exclude ?_,?_⟩
    · rcases name_first hn with ⟨_,he⟩ | he <;> simp [he]
    · exact typed_read (.field hn ha ht) hf

private theorem body_read {t} (h : TypeBodySyntax ts i t j) (hf : TypeDefEnd ts j) :
    Reads typeBody ts i t j := by
  cases h with
  | «opaque» => rw [Reads,typeBody,run_bind_ok (accept_no hf.2.2.2.1)]; rfl
  | synonym he ht =>
    exact synonym_read he ht hf.1 ⟨fun h => hf.2.1 (symbol_of_peek h),fun h => hf.2.2.1 (symbol_of_peek h)⟩
  | record he hl hne hs hr =>
    simp only [Reads,typeBody,run_bind_ok (accept_yes he),↓reduceIte,run_bind_ok (accept_yes hl),
      run_bind_ok (fields_complete hs hne hr),run_bind_ok (expect_yes hr)]
    rfl
  | marked he hb hs =>
    have hl := excludes (op := "<|") hb.choose_spec (by simp)
    simp only [Reads,typeBody,run_bind_ok (accept_yes he),↓reduceIte,run_bind_ok (accept_no hl),
      Bool.false_eq_true,run_bind_ok (accept_yes hb),run_bind_ok (variants_read hs hf)]
    rfl
  | variant he hs hne =>
    obtain ⟨_,_,hn,hm⟩ := first_marker hs hne
    have hh := name_first hn
    have hl : ¬ SymbolAt ts (i+1) "<|" := at_exclude (by rcases hh with ⟨_,e⟩ | e <;> simp [e])
    have hb : ¬ SymbolAt ts (i+1) "|" := at_exclude (by rcases hh with ⟨_,e⟩ | e <;> simp [e])
    rcases hm with ⟨_,_,hm⟩ | ⟨_,_,hm⟩ <;>
      simp only [Reads,typeBody,run_bind_ok (accept_yes he),↓reduceIte,run_bind_ok (accept_no hl),
        Bool.false_eq_true,run_bind_ok (accept_no hb),run_bind_ok (nameStart_yes hn),run_bind_ok get_run,
        run_bind_ok (name_complete hn),run_bind_ok peek_run,hm,Option.getD_some,
        run_bind_ok (set_run _),run_bind_ok (variants_read hs hf)] <;> rfl

private theorem param_read {x} (h : ParamSyntax ts i x j) : Reads param ts i x j := by
  cases h with
  | ty h | length h =>
    obtain ⟨_,ht⟩ := h
    simp only [Reads,param,run_bind_ok current_run,ht,Option.getD_some,run_bind_ok next_run]; rfl

private theorem params_until {xs ops} (h : Series Eq (ParamSyntax ts) i xs j) (hf : Delimited ts j ops) :
    Reads params ts i xs j := by
  have he : Reads paramTest ts j false j := by
    rcases hf with ⟨_,_,ht⟩ | ⟨_,⟨_,_,ht⟩,_⟩ <;>
      simp only [Reads,paramTest,run_bind_ok peek_run,ht,Option.getD_some] <;> rfl
  refine many_complete (test := paramTest) (p := param) ?_ h (delimited_bound hf) he
  rintro _ _ _ _ rfl hx
  have hr := param_read hx
  cases hx with
  | ty ht | length ht =>
    obtain ⟨_,ht⟩ := ht
    exact ⟨by omega,by simp only [Reads,paramTest,run_bind_ok peek_run,ht,Option.getD_some]; rfl,hr⟩

private theorem params_read {xs} (h : Series Eq (ParamSyntax ts) i xs j) (hf : TypeEnd ts j) :
    Reads params ts i xs j := params_until h hf

private theorem before_body {t} (h : TypeBodySyntax ts i t j) (hf : TypeDefEnd ts j) :
    TypeEnd ts i ∧ ¬ SymbolAt ts i "[" := by
  cases h with
  | «opaque» => exact ⟨hf.1,hf.2.2.2.2⟩
  | synonym he | record he | marked he | variant he =>
    exact ⟨.inr ⟨_,he,by simp⟩,excludes he.choose_spec (by simp)⟩

theorem typeDef_complete {d} (h : TypeDefSyntax ts i d j) (hf : TypeDefEnd ts j) :
    Reads typeDef ts i d j := by
  cases h with
  | decl hn hp ha hb =>
    have ht := body_read hb hf
    cases ha with
    | none =>
      obtain ⟨he,hh⟩ := before_body hb hf
      simp only [Reads,typeDef,run_bind_ok (name_complete hn),run_bind_ok (params_read hp he),
        run_bind_ok (accept_no hh),Bool.false_eq_true,↓reduceIte,run_bind_ok ht]
      rfl
    | some hl hx he hs hr =>
      have hv := params_read hp (.inr ⟨_,hl,by simp⟩)
      obtain ⟨_,hs⟩ := hs
      simp only [Reads,typeDef,run_bind_ok (name_complete hn),run_bind_ok hv,run_bind_ok (accept_yes hl),
        ↓reduceIte,run_bind_ok (name_complete hx),run_bind_ok (expect_yes he),stringVal,bind_assoc,
        run_bind_ok peek_run,hs,Option.getD_some,run_bind_ok next_run,pure_bind,run_bind_ok (expect_yes hr),
        run_bind_ok ht]
      rfl

end Silmaril.Proofs.Logic.Lem.Surface.Parser
