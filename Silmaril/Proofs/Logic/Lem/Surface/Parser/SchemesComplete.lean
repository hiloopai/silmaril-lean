module

public import Silmaril.Logic.Lem.Surface.Parser.Schemes.Defs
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
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.BinderComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Schemes
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.GroupsComplete

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private theorem class_pair {p} (hp : PathSyntax ts i p j)
    (h : isClassPair (here ts j) (here ts (j+1))) : ClassPrefix ts i := by
  unfold isClassPair at h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  have hv : ∃ x, ParamSyntax ts j x (j+1) := by
    cases he : ts[j]? with
    | none => simp [here,he] at ha
    | some v =>
      obtain ⟨k,s,g⟩ := v
      simp only [here,he,Option.getD_some] at ha
      split at ha
      · exact ⟨_,.ty ⟨g,he⟩⟩
      · exact ⟨_,.length ⟨g,he⟩⟩
      · contradiction
  obtain ⟨_,hv⟩ := hv
  refine ⟨_,_,.cls hp hv (by simp),?_⟩
  cases he : ts[j+1]? with
  | none => simp [here,he] at hb
  | some v =>
    obtain ⟨k,s,g⟩ := v
    simp only [here,he,Option.getD_some] at hb
    split at hb
    · exact .inl ⟨_,g,he⟩
    · exact .inr (.inl ⟨_,g,he⟩)
    · exact .inr (.inr ⟨_,g,he⟩)
    · contradiction

private theorem class_no (h : Reads nameStart ts i false i) : Reads classStart ts i false i := by
  rw [Reads,classStart,run_bind_ok h]; rfl

private theorem class_path {p} (hp : PathSyntax ts i p j) (he : AtomEnd ts j)
    (h : ¬ ClassPrefix ts i) : Reads classStart ts i false i := by
  have ht := class_look hp he
  cases hb : isClassPair (here ts j) (here ts (j+1))
  · rwa [hb] at ht
  · exact (h (class_pair hp hb)).elim

-- Any leading path of a type has a well-defined endpoint. This also
-- rules out a failure while speculatively reading a dotted prefix.
private theorem class_type {l x} (h : TypeSyntax ts l i x j) :
    l ≠ .arg → AtomEnd ts j → ¬ ClassPrefix ts i → Reads classStart ts i false i := by
  induction h using TypeSyntax.rec (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ => True) with
  | wild ht | var ht | backend ht | applyBackend ht _ _ _ =>
    exact fun _ _ _ => class_no (nameStart_no ht (by simp) (by simp))
  | paren ht hx _ _ => exact fun _ _ _ => class_no (nameStart_paren ht (arg_nonop (type_first hx).1))
  | named hp _ => exact fun _ => class_path hp
  | applyName hp hs _ _ =>
    intro _ hf hh
    cases hs with
    | nil => exact class_path hp hf hh
    | cons he hx _ => cases he; exact class_path hp (starts_arg hx) hh
  | simple _ ih | product _ ih | ty _ ih => exact fun _ => ih (by simp)
  | arrow _ ha _ ih _ =>
    exact fun _ _ => ih (by simp) ⟨in_bounds ha.choose_spec,excludes ha.choose_spec (by simp)⟩
  | tuple _ hn hs _ ih _ =>
    intro _ _
    cases hs with
    | nil => contradiction
    | cons hh _ _ =>
      exact ih (by simp) ⟨in_bounds hh.1.choose_spec,excludes hh.1.choose_spec (by simp)⟩
  | _ => intros; trivial

private theorem length_no_class {l x} (h : LengthSyntax (At ts) l i x j) : Reads classStart ts i false i := by
  induction h with
  | var ht | const ht _ => exact class_no (nameStart_no ht (by simp) (by simp))
  | paren ht hx _ _ => exact class_no (nameStart_paren ht (arg_nonop (length_first hx).1))
  | sum _ ih | product _ ih | times _ _ _ ih _ | plus _ _ _ ih _ => exact ih

private theorem class_read {inst x} (h : ClassSyntax ts inst i x j) : Reads (classConstraint inst) ts i x j := by
  cases h with
  | cls hp hv hh =>
    have hr := path_complete hp (param_end hv).1 (param_end hv).2
    have ht := param_read hv
    cases hv with
    | ty h | length h =>
      obtain ⟨_,h⟩ := h
      cases inst <;> try {obtain ⟨_,he⟩ := hh rfl; cases he}
      all_goals
        simp only [Reads,classConstraint,run_bind_ok hr,run_bind_ok peek_run,h,Option.getD_some]
        unfold Reads at ht
        simp [ht]; rfl

private theorem classes_read {inst xs} (h : Separated ts "," (ClassSyntax ts inst) i xs j)
    (hf : SymbolAt ts j ";" ∨ SymbolAt ts j "=>") :
    Reads classStart ts i true i ∧ Reads (sepBy1 "," (classConstraint inst)) ts i xs j := by
  constructor
  · obtain ⟨x,_,k,_,hc,hs⟩ := h
    have hv : ClassSyntax ts false i x k := by cases hc with | cls hx hp _ => exact .cls hx hp (by simp)
    apply class_look_yes
    cases hs with
    | nil => exact ⟨_,_,hv,.inr hf⟩
    | cons he => exact ⟨_,_,hv,.inl he.1⟩
  · rcases hf with hf | hf <;>
      exact separated_read h (in_bounds hf.choose_spec) (excludes hf.choose_spec (by simp))
        (fun _ _ _ hx => (class_cover hx).choose_spec.1) (fun _ _ _ hx _ => class_read hx)

private theorem length_until {x op} (h : LengthSyntax (At ts) .sum i x j) (hf : SymbolAt ts j op)
    (hn : op ∉ ["*","+"]) : Reads length ts i x j :=
  length_complete h (in_bounds hf.choose_spec) (excludes hf.choose_spec (by simp_all))
    (excludes hf.choose_spec (by simp_all))

private theorem range_read {x op} (h : RangeSyntax ts i x j) (hf : SymbolAt ts j op)
    (hn : op ∉ ["*","+"]) : Reads rangeConstraint ts i x j := by
  cases h with
  | fixed hx hs hy =>
    have hb := either_read (a := "=") (b := ">=") (k := true) hs (by simp)
    rw [Reads,rangeConstraint,run_bind_ok (length_until hx hs (by simp)),run_bind_ok hb,
      run_bind_ok (length_until hy hf hn)]
    rfl
  | bounded hx hs hy =>
    have hb := either_read (a := "=") (b := ">=") (k := false) hs (by simp)
    rw [Reads,rangeConstraint,run_bind_ok (length_until hx hs (by simp)),run_bind_ok hb,
      run_bind_ok (length_until hy hf hn)]
    rfl

private theorem ranges_read {xs} (h : Separated ts "," (RangeSyntax ts) i xs j) (hf : SymbolAt ts j "=>") :
    Reads classStart ts i false i ∧ Reads isLength ts i true i ∧ Reads (sepBy1 "," rangeConstraint) ts i xs j := by
  have hr := separated_read (p := rangeConstraint) h (in_bounds hf.choose_spec) (excludes hf.choose_spec (by simp))
    (fun _ _ _ hx => (range_cover hx).choose_spec.1) (by
      rintro _ _ _ hx (hc | rfl)
      · exact range_read hx hc (by simp)
      · exact range_read hx hf (by simp))
  obtain ⟨_,_,_,_,hx,_⟩ := h
  cases hx with
  | fixed ht he | bounded ht he =>
    refine ⟨length_no_class ht,?_,hr⟩
    have hb := (length_first ht).2 (ts.size-i) (by have := in_bounds he.choose_spec; omega)
    exact hb ▸ isLength_run

private theorem quant_read {inst q} (h : QuantSyntax ts inst i q j) (hn : ¬ SymbolAt ts j "forall")
    (hc : ¬ ClassPrefix ts j → Reads classStart ts j false j)
    (hl : inst = false → Reads isLength ts j false j) :
    Reads (quantification inst) ts i q j := by
  cases h with
  | none => rw [Reads,quantification,run_bind_ok (accept_no hn)]; rfl
  | explicit ha hp hd hs =>
    have hr := params_until (ops := []) hp (.inr ⟨_,hd,by simp⟩)
    simp only [Reads,quantification,run_bind_ok (accept_yes ha),↓reduceIte,run_bind_ok hr,run_bind_ok (expect_yes hd)]
    cases hs with
    | bare hh =>
      rw [run_bind_ok (hc hh)]
      cases inst
      · simp only [Bool.false_eq_true,↓reduceIte,pure_bind,List.isEmpty_nil,run_bind_ok (hl rfl)]
        rfl
      · rfl
    | classes hv he =>
      obtain ⟨ha,hb⟩ := classes_read hv (.inr he)
      simp only [run_bind_ok ha,↓reduceIte,run_bind_ok hb,separated_nonempty hv,Bool.false_eq_true]
      cases inst
      · have no := excludes (op := ";") he.choose_spec (by simp)
        simp only [Bool.false_eq_true,↓reduceIte,run_bind_ok (accept_no no),pure_bind,Bool.false_and,
          run_bind_ok (expect_yes he)]; rfl
      · simp only [↓reduceIte,pure_bind,Bool.false_eq_true,Bool.false_and,run_bind_ok (expect_yes he)]; rfl
    | ranges hv he =>
      obtain ⟨ha,hb,hr⟩ := ranges_read hv he
      simp only [run_bind_ok ha,Bool.false_eq_true,↓reduceIte,pure_bind,List.isEmpty_nil,run_bind_ok hb,
        run_bind_ok hr,separated_nonempty hv,Bool.true_and,run_bind_ok (expect_yes he)]
      rfl
    | both hv hs hw he =>
      obtain ⟨ha,hb⟩ := classes_read hv (.inl hs)
      have hr := (ranges_read hw he).2.2
      simp only [run_bind_ok ha,Bool.false_eq_true,↓reduceIte,run_bind_ok hb,separated_nonempty hv,
        run_bind_ok (accept_yes hs),run_bind_ok hr,Bool.false_and,run_bind_ok (expect_yes he)]
      rfl

theorem scheme_complete {x} (h : SchemeSyntax ts i x j) (hf : TypeEnd ts j) : Reads scheme ts i x j := by
  cases h with
  | body hq ht =>
    have hr := quant_read hq (at_exclude (arg_excludes ht rfl))
      (class_type ht (by simp) (type_end hf).1.1.1) (fun _ => by
        have he := (type_first ht).2 (by simp)
        exact he _ ▸ isLength_run)
    rw [Reads,scheme,run_bind_ok hr,run_bind_ok (ty_complete ht hf)]
    rfl

private theorem instance_quant {q p k} (h : QuantSyntax ts true i q j) (hl : SymbolAt ts j "(")
    (hp : PathSyntax ts (j+1) p k) : Reads (quantification true) ts i q j := by
  apply quant_read h (excludes hl.choose_spec (by simp)) _ (by simp)
  exact fun _ => class_no (nameStart_paren hl.choose_spec (arg_nonop (starts_named hp.choose_spec.1).1))

theorem instanceArg_complete {x} (h : InstanceArgSyntax ts i x j) (hf : SymbolAt ts j ")") :
    Reads instanceArg ts i x j := by
  cases h with
  | ty ht =>
    have he := (type_first ht).2 (by simp) (ts.size-i)
    rw [Reads,instanceArg,run_bind_ok isLength_run,he]
    exact ty_complete ht (.inr ⟨_,hf,by simp⟩)
  | length ht =>
    have he := (length_first ht).2 (ts.size-i) (by have := in_bounds hf.choose_spec; omega)
    simp only [Reads,instanceArg,run_bind_ok isLength_run,he,↓reduceIte,run_bind_ok (length_until ht hf (by simp))]
    rfl

end Silmaril.Proofs.Logic.Lem.Surface.Parser
