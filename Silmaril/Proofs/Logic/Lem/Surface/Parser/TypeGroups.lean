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

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private theorem param_sound : Sound ts param (ParamSyntax ts) := by
  intro i t u h
  rw [param,run_bind_ok current_run] at h
  cases he : ts[i]? with
  | none => rw [he] at h; cases h
  | some v =>
    obtain ⟨k,s,g⟩ := v
    simp only [he,Option.getD_some] at h
    split at h <;> cases h
    · exact ⟨rfl,.ty ⟨g,he⟩⟩
    · exact ⟨rfl,.length ⟨g,he⟩⟩

private abbrev paramTest : P Bool := do return (← peek) matches .tyvar _ | .nvar _

private theorem params_sound : Sound ts params (Series Eq (ParamSyntax ts)) := by
  intro i t u h
  obtain ⟨he,hg,_⟩ := many_test (test := paramTest) (ts := ts) (fun _ => ⟨_,rfl⟩) param_sound _ _ _ h
  exact ⟨he,hg⟩

private theorem typed_field : Sound ts namedType (TypedField ts) := by
  intro i t u h
  obtain ⟨_,_,hn,h⟩ := step (fun _ _ _ => name_sound) h
  obtain ⟨ha,h⟩ := expectedStep h
  obtain ⟨_,_,hx,h⟩ := step tyStep h
  cases h
  exact ⟨rfl,.field hn ha hx⟩

private theorem ctor_sound : Sound ts ctor (ConstructorSyntax ts) := by
  intro i t u h
  obtain ⟨_,k,hn,h⟩ := step (fun _ _ _ => name_sound) h
  by_cases hf : SymbolAt ts k "of"
  · simp only [run_bind_ok (accept_yes hf),↓reduceIte] at h
    obtain ⟨_,_,hs,h⟩ := step (sepBy_sound (fun _ _ _ => typeApp_sound tyStep)) h
    cases h
    exact ⟨rfl,.args hn hf hs⟩
  · rw [run_bind_ok (accept_no hf)] at h
    cases h
    exact ⟨rfl,.nullary hn⟩

private theorem not_single {x y} (hx : Reads name ts i x j)
    (hf : SymbolAt ts j "of" ∨ SymbolAt ts j "|")
    (h : (sepBy1 "|" ctor).run ⟨ts,i⟩ = .ok ([(y,[])],u)) : False := by
  obtain ⟨_,v,hc,h⟩ := bind_inv h
  obtain ⟨_,_,hm,h⟩ := bind_inv h
  cases h
  rw [ctor,run_bind_ok hx] at hc
  by_cases he : SymbolAt ts j "of"
  · simp only [run_bind_ok (accept_yes he),↓reduceIte] at hc
    obtain ⟨_,_,⟨_,_,_,rfl,_⟩,hc⟩ := step (sepBy_sound (fun _ _ _ => typeApp_sound tyStep)) hc
    cases hc
  rw [run_bind_ok (accept_no he)] at hc
  cases hc
  have hh := (many_series (accept_separator "|") ctor_sound hm).2.2 rfl
  unfold Reads at hh
  rw [accept_yes (hf.resolve_left he)] at hh
  cases hh

private theorem get_run : (get : P Cursor).run ⟨ts,i⟩ = .ok (⟨ts,i⟩,⟨ts,i⟩) := rfl
private theorem set_run (v : Cursor) : (set v : P PUnit).run ⟨ts,i⟩ = .ok ((),v) := rfl

private theorem typeBody_sound : Sound ts typeBody (TypeBodySyntax ts) := by
  intro i t u h
  unfold typeBody at h
  by_cases he : SymbolAt ts i "="
  case neg => rw [run_bind_ok (accept_no he)] at h; cases h; exact ⟨rfl,.opaque⟩
  simp only [run_bind_ok (accept_yes he),↓reduceIte] at h
  by_cases hr : SymbolAt ts (i+1) "<|"
  · simp only [run_bind_ok (accept_yes hr),↓reduceIte] at h
    obtain ⟨_,_,⟨hn,hs⟩,h⟩ := step (semiList_sound typed_field) h
    obtain ⟨ht,h⟩ := expectedStep h
    cases h
    exact ⟨rfl,.record he hr (hn rfl) hs ht⟩
  simp only [run_bind_ok (accept_no hr),Bool.false_eq_true,↓reduceIte] at h
  by_cases hb : SymbolAt ts (i+1) "|"
  · simp only [run_bind_ok (accept_yes hb),↓reduceIte] at h
    obtain ⟨_,_,hs,h⟩ := step (sepBy_sound ctor_sound) h
    cases h
    exact ⟨rfl,.marked he hb hs⟩
  obtain ⟨b,hb',_⟩ := nameStart_run ts (i+1)
  simp only [run_bind_ok (accept_no hb),Bool.false_eq_true,↓reduceIte,run_bind_ok hb'] at h
  have syn (h : (do return TypeBody.abbrev (← ty) : P _).run ⟨ts,i+1⟩ = .ok (t,u)) :
      u.tokens = ts ∧ TypeBodySyntax ts i t u.index := by
    obtain ⟨_,_,ht,h⟩ := step tyStep h
    cases h
    exact ⟨rfl,.synonym he ht⟩
  cases b
  · exact syn h
  simp only [↓reduceIte,run_bind_ok get_run] at h
  obtain ⟨_,k,hn,h⟩ := step (fun _ _ _ => name_sound) h
  simp only [run_bind_ok peek_run,run_bind_ok (set_run _)] at h
  split at h <;> try exact syn h
  all_goals
    have hf : SymbolAt ts k "of" ∨ SymbolAt ts k "|" := by
      first | exact .inl (symbol_of_peek ‹_›) | exact .inr (symbol_of_peek ‹_›)
    obtain ⟨cs,_,hc,h⟩ := bind_inv h
    obtain ⟨hu,hs⟩ := sepBy_sound ctor_sound _ _ _ hc
    cases h
    exact ⟨hu,.variant he hs (by rintro x rfl; exact not_single (name_complete hn) hf hc)⟩

private theorem raw_string : Sound ts stringVal (fun i raw j =>
    (∃ d s, At ts i (.literal (.str raw d)) s) ∧ j = i+1) := by
  intro i t u h
  rw [stringVal,run_bind_ok peek_run] at h
  cases he : ts[i]? with
  | none => rw [he] at h; cases h
  | some v =>
    obtain ⟨k,s,g⟩ := v
    simp only [he,Option.getD_some] at h
    split at h <;> cases h
    exact ⟨rfl,⟨_,_,g,he⟩,rfl⟩

theorem typeDef_sound {t} (h : typeDef.run ⟨ts,i⟩ = .ok (t,u)) :
    u.tokens = ts ∧ TypeDefSyntax ts i t u.index := by
  unfold typeDef at h
  obtain ⟨_,_,hx,h⟩ := step (fun _ _ _ => name_sound) h
  obtain ⟨_,k,hs,h⟩ := step params_sound h
  by_cases ha : SymbolAt ts k "["
  · simp only [run_bind_ok (accept_yes ha),↓reduceIte] at h
    obtain ⟨_,_,hy,h⟩ := step (fun _ _ _ => name_sound) h
    obtain ⟨he,h⟩ := expectedStep h
    obtain ⟨_,_,⟨⟨_,_,ht⟩,rfl⟩,h⟩ := step raw_string h
    obtain ⟨hr,h⟩ := expectedStep h
    obtain ⟨_,_,hb,h⟩ := step typeBody_sound h
    cases h
    exact ⟨rfl,.decl hx hs (.some ha hy he ht hr) hb⟩
  · simp only [run_bind_ok (accept_no ha),Bool.false_eq_true,↓reduceIte] at h
    obtain ⟨_,_,hb,h⟩ := step typeBody_sound h
    cases h
    exact ⟨rfl,.decl hx hs .none hb⟩

private theorem typed_field_lt {x} (h : TypedField ts i x j) : i < j := by
  cases h with | field hn _ ht => have := hn.covers.1; have := ht.covers.1; omega

private theorem ctor_covers {x} (h : ConstructorSyntax ts i x j) : ∃ s, Covers ts i j s := by
  cases h with
  | nullary hn => exact ⟨_,hn.covers⟩
  | args hn _ hs =>
    obtain ⟨_,hc⟩ := separated_covers hs (fun _ _ _ ht => ⟨_,ht.covers⟩)
    exact ⟨_,covers_join hn.covers hc (by omega)⟩

private theorem params_cover {xs s k} (hc : Covers ts i j s)
    (h : Series Eq (ParamSyntax ts) j xs k) : ∃ r, Covers ts i k r := by
  induction h generalizing s with
  | nil => exact ⟨_,hc⟩
  | cons he hp _ ih =>
    cases he
    cases hp with
    | ty ht | length ht => exact ih (covers_join hc (covers_one ht (by simp)) (by omega))

private theorem name_section_cover {x s k} (hc : Covers ts i j s)
    (h : NameSection ts j x k) : ∃ r, Covers ts i k r := by
  cases h with
  | none => exact ⟨_,hc⟩
  | some _ hx _ _ hr =>
    exact ⟨_,covers_join hc (covers_one hr.choose_spec (by simp)) (by have := hx.covers.1; omega)⟩

theorem typeDef_covers {d} (h : TypeDefSyntax ts i d j) : ∃ s, Covers ts i j s := by
  cases h with
  | decl hn hp ha hb =>
    obtain ⟨_,hc⟩ := params_cover hn.covers hp
    obtain ⟨_,hc⟩ := name_section_cover hc ha
    cases hb with
    | «opaque» => exact ⟨_,hc⟩
    | synonym _ ht => exact ⟨_,covers_join hc ht.covers (by omega)⟩
    | record _ _ _ hs hr =>
      have := semis_le hs (fun _ _ _ => typed_field_lt)
      exact ⟨_,covers_join hc (covers_one hr.choose_spec (by simp)) (by omega)⟩
    | marked _ _ hs | variant _ hs _ =>
      obtain ⟨_,he⟩ := separated_covers hs (fun _ _ _ => ctor_covers)
      exact ⟨_,covers_join hc he (by omega)⟩

end Silmaril.Proofs.Logic.Lem.Surface.Parser
