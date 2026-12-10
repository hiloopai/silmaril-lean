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
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Expressions

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private theorem param_lt {x} (h : ParamSyntax ts i x j) : i < j := by cases h <;> omega

private theorem param_end {x} (h : ParamSyntax ts i x j) : AtomEnd ts i := by
  cases h with
  | ty h | length h => exact ⟨in_bounds h,excludes h (by simp)⟩

private theorem range_sound : Sound ts rangeConstraint (RangeSyntax ts) := by
  intro i t u h
  obtain ⟨_,_,hx,h⟩ := step lengthStep h
  obtain ⟨b,_,⟨hs,rfl⟩,h⟩ := step either_sound h
  obtain ⟨_,_,hy,h⟩ := step lengthStep h
  cases b <;> cases h
  · exact ⟨rfl,.bounded hx hs hy⟩
  · exact ⟨rfl,.fixed hx hs hy⟩

private theorem class_sound {inst} : Sound ts (classConstraint inst) (ClassSyntax ts inst) := by
  intro i t u h
  unfold classConstraint at h
  obtain ⟨_,j,hx,h⟩ := step (fun _ _ _ => path_sound) h
  rw [run_bind_ok peek_run] at h
  dsimp only at h
  split at h <;> cases inst <;> try cases h
  all_goals
    obtain ⟨_,_,hp,h⟩ := step param_sound h
    cases h
    refine ⟨rfl,.cls hx hp ?_⟩
    intro e; try contradiction
  cases hp with
  | ty => exact ⟨_,rfl⟩
  | length hv => obtain ⟨_,hv⟩ := hv; simp_all

private def isClassPair (a b : Kind) : Bool :=
  (a matches .tyvar _ | .nvar _) && (b matches .sym "," | .sym ";" | .sym "=>")

private theorem class_look {p} (h : PathSyntax ts i p j) (hf : AtomEnd ts j) :
    Reads classStart ts i (isClassPair (here ts j) (here ts (j+1))) i := by
  have hv : (current 1).run ⟨ts,j⟩ = .ok (ts[j+1]?.getD ⟨.eof,default,.adjacent⟩,⟨ts,j⟩) := rfl
  simp only [Reads,classStart,run_bind_ok (nameStart_yes h.choose_spec.1),↓reduceIte,run_bind_ok get_run,
    run_bind_ok (path_complete h hf.1 hf.2),run_bind_ok peek_run,run_bind_ok hv,run_bind_ok (set_run _)]
  rfl

private theorem class_look_yes (h : ClassPrefix ts i) : Reads classStart ts i true i := by
  obtain ⟨x,k,h,hf⟩ := h
  cases h with
  | cls hp h _ =>
    have hr := class_look hp (param_end h)
    cases h with
    | ty ht | length ht =>
      rcases hf with hf | hf | hf <;> rw [here_at ht,here_at hf.choose_spec] at hr <;> exact hr

private theorem class_restores {b} (h : classStart.run ⟨ts,i⟩ = .ok (b,u)) : u = ⟨ts,i⟩ := by
  obtain ⟨b,hb,_⟩ := nameStart_run ts i
  simp only [classStart,run_bind_ok hb] at h
  cases b
  · cases h; rfl
  simp only [↓reduceIte,run_bind_ok get_run] at h
  obtain ⟨_,_,_,h⟩ := bind_inv h
  cases h; rfl

private theorem not_class (h : Reads classStart ts i false i) : ¬ ClassPrefix ts i := by
  intro he
  cases (h.unique (class_look_yes he)).1

private theorem separated_nonempty {α op} {r : Nat → α → Nat → Prop} {xs}
    (h : Separated ts op r i xs j) : xs.isEmpty = false := by
  obtain ⟨_,_,_,rfl,_⟩ := h
  rfl

private theorem isLength_run : Reads isLength ts i (startsLength ts i (ts.size-i)) i := rfl

theorem quant_sound {inst q} (h : (quantification inst).run ⟨ts,i⟩ = .ok (q,u)) :
    u.tokens = ts ∧ QuantSyntax ts inst i q u.index := by
  unfold quantification at h
  by_cases he : SymbolAt ts i "forall"
  case neg => rw [run_bind_ok (accept_no he)] at h; cases h; exact ⟨rfl,.none⟩
  simp only [run_bind_ok (accept_yes he),↓reduceIte] at h
  obtain ⟨_,_,hp,h⟩ := step params_sound h
  obtain ⟨hd,h⟩ := expectedStep h
  obtain ⟨b,_,hb,h⟩ := bind_inv h
  cases class_restores hb
  cases b
  · have hh := not_class hb
    cases inst
    · simp only [Bool.false_eq_true,↓reduceIte,pure_bind,List.isEmpty_nil,run_bind_ok isLength_run] at h
      split at h
      · obtain ⟨_,_,hr,h⟩ := step (sepBy_sound range_sound) h
        simp only [separated_nonempty hr] at h
        obtain ⟨ha,h⟩ := expectedStep h
        cases h
        exact ⟨rfl,.explicit he hp hd (.ranges hr ha)⟩
      · cases h; exact ⟨rfl,.explicit he hp hd (.bare hh)⟩
    · cases h; exact ⟨rfl,.explicit he hp hd (.bare hh)⟩
  · simp only [↓reduceIte] at h
    obtain ⟨_,k,hc,h⟩ := step (sepBy_sound class_sound) h
    simp only [separated_nonempty hc,Bool.false_eq_true,↓reduceIte] at h
    cases inst
    · by_cases hs : SymbolAt ts k ";"
      · simp only [Bool.false_eq_true,↓reduceIte,run_bind_ok (accept_yes hs)] at h
        obtain ⟨_,_,hr,h⟩ := step (sepBy_sound range_sound) h
        obtain ⟨ha,h⟩ := expectedStep h
        cases h; exact ⟨rfl,.explicit he hp hd (.both hc hs hr ha)⟩
      · simp only [Bool.false_eq_true,↓reduceIte,run_bind_ok (accept_no hs),pure_bind] at h
        obtain ⟨ha,h⟩ := expectedStep h
        cases h; exact ⟨rfl,.explicit he hp hd (.classes hc ha)⟩
    · simp only [↓reduceIte,pure_bind,Bool.false_eq_true] at h
      obtain ⟨ha,h⟩ := expectedStep h
      cases h; exact ⟨rfl,.explicit he hp hd (.classes hc ha)⟩

theorem scheme_sound {t} (h : scheme.run ⟨ts,i⟩ = .ok (t,u)) :
    u.tokens = ts ∧ SchemeSyntax ts i t u.index := by
  obtain ⟨_,_,hq,h⟩ := step (fun _ _ _ => quant_sound) h
  obtain ⟨_,_,ht,h⟩ := step tyStep h
  cases h; exact ⟨rfl,.body hq ht⟩

theorem instanceArg_sound {t} (h : instanceArg.run ⟨ts,i⟩ = .ok (t,u)) :
    u.tokens = ts ∧ InstanceArgSyntax ts i t u.index := by
  rw [instanceArg,run_bind_ok isLength_run] at h
  split at h
  · obtain ⟨_,_,hx,h⟩ := step lengthStep h
    cases h; exact ⟨rfl,.length hx⟩
  · exact ⟨(ty_sound h).1,.ty (ty_sound h).2.1⟩

private theorem class_cover {inst x} (h : ClassSyntax ts inst i x j) : ∃ s, Covers ts i j s := by
  cases h with
  | cls hx hp _ => exact params_cover hx.covers.choose_spec (.cons rfl hp .nil)

private theorem range_cover {x} (h : RangeSyntax ts i x j) : ∃ s, Covers ts i j s := by
  cases h with
  | fixed hx _ hy | bounded hx _ hy =>
    exact ⟨_,covers_join ⟨hx.progress,hx.endpoints⟩ ⟨hy.progress,hy.endpoints⟩ (by omega)⟩

private theorem quant_cover {inst q} (h : QuantSyntax ts inst i q j) :
    i = j ∨ ∃ s, Covers ts i j s := by
  cases h with
  | none => exact .inl rfl
  | explicit ht hp hd hc =>
    obtain ⟨_,hh⟩ := params_cover (covers_one ht.choose_spec (by simp)) hp
    have hr := covers_join hh (covers_one hd.choose_spec (by simp)) (Nat.le_refl _)
    apply Or.inr
    cases hc with
    | bare => exact ⟨_,hr⟩
    | classes hc ha =>
      have := (separated_covers hc (fun _ _ _ => class_cover)).choose_spec.1
      exact ⟨_,covers_join hr (covers_one ha.choose_spec (by simp)) (by omega)⟩
    | ranges hs ha =>
      have := (separated_covers hs (fun _ _ _ => range_cover)).choose_spec.1
      exact ⟨_,covers_join hr (covers_one ha.choose_spec (by simp)) (by omega)⟩
    | both hc _ hs ha =>
      have := (separated_covers hc (fun _ _ _ => class_cover)).choose_spec.1
      have := (separated_covers hs (fun _ _ _ => range_cover)).choose_spec.1
      exact ⟨_,covers_join hr (covers_one ha.choose_spec (by simp)) (by omega)⟩

theorem scheme_cover {x} (h : SchemeSyntax ts i x j) : ∃ s, Covers ts i j s := by
  cases h with
  | body hq ht =>
    rcases quant_cover hq with rfl | ⟨_,hc⟩
    · exact ⟨_,ht.covers⟩
    · exact ⟨_,covers_join hc ht.covers (Nat.le_refl _)⟩

end Silmaril.Proofs.Logic.Lem.Surface.Parser
