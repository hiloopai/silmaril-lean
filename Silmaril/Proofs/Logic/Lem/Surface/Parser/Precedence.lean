module

public import Silmaril.Logic.Lem.Surface.Parser.Precedence.Defs
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Thms

public section
namespace Silmaril.Logic.Lem.Surface.Parser.Precedence.Proofs
open Lexer

private def summary (t : Terminal) :=
  let a := t.operands
  ((a.level, a.right == a.level), a.extending, decide (t = .ColonColon))

private theorem classify (s : String) :
    (terminal? s).map summary =
      (infixInfo s).map (fun p => (p, !s.startsWith ">=", s == "::")) := by
  have pre : s.startsWith ">=" = decide (['>','='] <+: s.toList) := by
    rw [Bool.eq_iff_iff, String.startsWith_string_iff, decide_eq_true_eq]
    rfl
  rw [pre]
  by_cases eq : s = "="
  · subst s; decide +kernel
  by_cases ge : s = ">="
  · subst s; decide +kernel
  unfold terminal?
  split <;> first | rfl | decide +kernel | skip
  have nn : (s == "::") = false := by simp_all
  rw [nn]
  simp only [infixInfo, *]
  generalize h : s.toList = cs
  split <;> simp only [*, Option.map_some, Option.map_none]
  all_goals first | rfl | (split <;> rfl) | skip
  all_goals
    generalize decide (['>', '='] <+: _) = b
    cases b <;> rfl

variable {ts : Array Token} {t : Terminal} {op : Name} {w : Nat} {r : Bool}

theorem terminal_spec {s} (h : terminal? s = some t) :
    let a := t.operands
    infixInfo s = some (a.level, a.right == a.level) ∧
      a.extending = !s.startsWith ">=" ∧ (t = .ColonColon ↔ s = "::") := by
  have eq := classify s
  rw [h] at eq
  cases h' : infixInfo s with
  | none => simp [h'] at eq
  | some p =>
    simp only [h', Option.map_some, Option.some.injEq, summary, Prod.mk.injEq] at eq
    exact ⟨congrArg some eq.1.symm, eq.2.1, by simpa using congrArg (· = true) eq.2.2⟩

private theorem exists_terminal (h : infixInfo op.val = some (w,r)) :
    ∃ t, terminal? op.val = some t := by
  have hs := classify op.val
  cases he : terminal? op.val with
  | none => simp [h, he] at hs
  | some t => exact ⟨t,rfl⟩

private theorem build_eq (h : terminal? op.val = some t) (x y : Expr) :
    t.build op x y = binary op x y := by
  simp only [Terminal.build, binary, beq_iff_eq, (terminal_spec h).2.2]

private theorem powers (t : Terminal) :
    let a := t.operands
    let r := a.right == a.level
    1 ≤ a.level ∧ a.level ≤ 9 ∧
      a.left = (if r then a.level + 1 else a.level) ∧
      a.right = (if r then a.level else a.level + 1) := by
  cases t <;> decide

private theorem member (t : Terminal) : t ∈ Terminal.all := by
  cases t <;> decide

private theorem levels {p : Nat} : p ∈ [9,8,7,6,5,4,3,2,1] ↔ 1 ≤ p ∧ p ≤ 9 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem pass {p e} (hp : 1 ≤ p) (hp' : p ≤ 9) : .pass p e ∈ productions := by
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨p, levels.mpr ⟨hp,hp'⟩, ?_⟩
  cases e <;> simp [alternatives]

private theorem bin {p e a b} : .bin p e a t b ∈ productions ↔
    p = t.operands.level ∧ a = t.operands.left ∧ b = t.operands.right ∧
    (e = true → t.operands.extending = true) := by
  simp only [productions, List.mem_append, List.mem_flatMap, alternatives,
    List.mem_cons, List.not_mem_nil, List.mem_map, List.mem_filter,
    reduceCtorEq, Production.bin.injEq, false_or, or_false, Bool.and_eq_true, beq_iff_eq]
  have := powers t
  have := member t
  cases e <;> grind

variable {p q i j : Nat} {e : Bool} {x : Expr} {app ext : Nat → Expr → Nat → Prop}

private theorem weaken (h : Derives productions ts app ext p e i x j)
    (lo : 1 ≤ q) (le : q ≤ p) (hi : p ≤ 10) :
    Derives productions ts app ext q e i x j := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases eq : q = p+1
    · simpa [eq]
    exact ih (.pass (pass (by omega) (by omega)) h) lo (by omega) (by omega)

private theorem toInfix (h : Derives productions ts app ext p e i x j)
    (le : q ≤ p) (allow : e = true → r = true) : InfixSyntax ts app ext q r i x j := by
  induction h generalizing q r with
  | app a => exact .app a
  | ext a => cases allow rfl; exact .ext a
  | pass hp h ih => exact ih (by omega) allow
  | @bin p e a t b i x j op y k h ht hs l r' ihl ihr =>
    obtain ⟨rfl, rfl, rfl, ok⟩ := bin.mp h
    obtain ⟨info, extend, _⟩ := terminal_spec hs
    rw [build_eq hs]
    refine .bin ⟨ht, info⟩ le (ihl (Nat.le_of_eq (powers t).2.2.1.symm) id)
      (ihr (Nat.le_of_eq (powers t).2.2.2.symm) ?_)
    intro ee
    rw [allow ee, ← extend, ok ee]; rfl

private theorem fromInfix (h : InfixSyntax ts app ext p r i x j) (lo : 1 ≤ p) (hi : p ≤ 10) :
    ∃ e, (e = true → r = true) ∧ Derives productions ts app ext p e i x j := by
  induction h with
  | app a => exact ⟨false, by simp, weaken (.app a) lo hi (by decide)⟩
  | ext a => exact ⟨true, id, weaken (.ext a) lo hi (by decide)⟩
  | @bin p r i j k op w assoc x y ho le l r' ihl ihr =>
    obtain ⟨t,hs⟩ := exists_terminal ho.2
    obtain ⟨info, extend, _⟩ := terminal_spec hs
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (ho.2.symm.trans info))
    obtain ⟨lb,ub,lp,rp⟩ := powers t
    rw [← lp] at ihl
    rw [← rp, ← extend] at ihr
    obtain ⟨b,hb,l⟩ := ihl (by split at lp <;> omega) (by split at lp <;> omega)
    have : b = false := by cases b <;> first | rfl | cases hb rfl
    subst b
    obtain ⟨e,he,y'⟩ := ihr (by split at rp <;> omega) (by split at rp <;> omega)
    simp only [Bool.and_eq_true] at he
    refine ⟨e, fun h => (he h).1, ?_⟩
    rw [← build_eq hs]
    exact weaken (.bin (bin.mpr ⟨rfl,rfl,rfl,fun h => (he h).2⟩) ho.1 hs l y') lo le (by omega)

theorem tiers (lo : 1 ≤ p) (hi : p ≤ 10) :
    InfixSyntax ts app ext p r i x j ↔
      ∃ e, (e = true → r = true) ∧ Derives productions ts app ext p e i x j :=
  ⟨fun h => fromInfix h lo hi, fun ⟨_,hr,h⟩ => toInfix h (Nat.le_refl _) hr⟩

theorem expression :
    ExprSyntax ts .full i x j ↔ Expression productions ts i x j := by
  constructor
  · intro h; cases h; rename_i h
    obtain ⟨e,_,a⟩ := fromInfix h (by decide) (by decide)
    exact ⟨e, List.mem_append_right _ (by cases e <;> simp), a⟩
  · rintro ⟨_,_,a⟩
    exact .op (toInfix a (by decide) fun _ => rfl)

end Silmaril.Logic.Lem.Surface.Parser.Precedence.Proofs
