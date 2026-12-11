module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Mly.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Thms

/-! # Closure of the numbered productions used in a file derivation -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
open Silmaril.Logic.Lem.Surface Parser.Certificate

private def live (s : String) : Bool :=
  s != "semi_backtickstrings" && s != "semi_backtickstrings_help"

set_option maxRecDepth 5000

private theorem closed : grammar.toList.all (fun r => !live r.1 || r.2.all live) = true := by
  decide +kernel

private theorem unused {n} (h : 362 ≤ n ∧ n ≤ 366) : (rule? grammar n).any (live ∘ Prod.fst) = false := by
  have : n = 362 ∨ n = 363 ∨ n = 364 ∨ n = 365 ∨ n = 366 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem allowed {n lhs rhs span args v} (hr : rule? grammar n = some (lhs,rhs))
    (hl : live lhs = true) (ha : applyAction n span args = some v) :
    FileRule n ∧ rhs.all live = true := by
  have range : 1 ≤ n ∧ n ≤ 376 ∧ (lhs,rhs) ∈ grammar.toList := by
    cases n with
    | zero => contradiction
    | succ i =>
      change grammar[i]? = some _ at hr
      have lt := (Array.getElem?_eq_some_iff.mp hr).choose
      have sz : grammar.size = 376 := rfl
      refine ⟨by omega, by omega, List.mem_of_getElem? (i := i) ?_⟩
      simpa using hr
  have distinct : n < 362 ∨ 366 < n := by
    by_cases e : 362 ≤ n ∧ n ≤ 366
    · have := unused e
      simp [hr,hl] at this
    · omega
  refine ⟨⟨range.1,range.2.1,?_,?_,distinct⟩,?_⟩
  · rintro rfl
    change none = some v at ha
    contradiction
  · rintro rfl
    change none = some v at ha
    contradiction
  · simpa [hl] using List.all_eq_true.mp closed _ range.2.2

private theorem replay_rule {w syms ts i vs j n} (hr : replay ts w syms i = some (vs,j))
    (hi : i ≤ ts.size) (hs : syms.all live = true) (hu : w.Uses n) :
    FileRule n ∧ ∃ p, rule? grammar n = some p ∧ Reduction ts n p := by
  induction w generalizing syms i vs j with
  | nil => contradiction
  | shift rest ih =>
    cases syms with
    | nil => simp [replay] at hr
    | cons _ _ =>
      simp only [replay,bind,Option.bind_eq_some_iff] at hr
      obtain ⟨t,ht,h⟩ := hr
      split at h
      · contradiction
      · obtain ⟨⟨_,_⟩,hw,_⟩ := Option.bind_eq_some_iff.mp h
        exact ih hw (Array.getElem?_eq_some_iff.mp ht).choose (Bool.and_eq_true_iff.mp hs).2 hu
  | reduce m kids rest a b =>
    cases syms with
    | nil => simp [replay] at hr
    | cons sym _ =>
      simp only [replay,bind,Option.bind_eq_some_iff] at hr
      obtain ⟨⟨lhs,rhs⟩,hp,h⟩ := hr
      split at h
      · contradiction
      · rename_i he
        have : lhs = sym := Decidable.byContradiction he
        subst lhs
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨args,k⟩,hx,v,ha,⟨_,_⟩,hy,_⟩ := h
        obtain ⟨hl,ht⟩ := Bool.and_eq_true_iff.mp hs
        obtain ⟨hm,hc⟩ := allowed hp hl ha
        have hb := replay_sound hx
        obtain ⟨lo,up⟩ := hb.generates.bounds hi
        rcases hu with rfl | h | h
        · exact ⟨hm,_,hp,i,k,args,v,lo,up,hb,ha⟩
        · exact a hx hi hc h
        · exact b hy up ht h

theorem file_rule {ts w ds n} (hr : reconstruct ts w = some ds) (hu : w.Uses n) :
    FileRule n ∧ ∃ p, rule? grammar n = some p ∧ Reduction ts n p :=
  replay_rule (reconstruct_iff.mp hr) (Nat.zero_le _) (by decide) hu

theorem recorded {d text ts w ds n} (h : Mly.Records d text)
    (hr : reconstruct ts w = some ds) (hu : w.Uses n) :
    FileRule n ∧ ∃ p body, d.rows[n-1]? = some (p, body) ∧ Reduction ts n p := by
  obtain ⟨hn,p,hp,step⟩ := file_rule hr hu
  have pos := hn.1
  rw [← show n-1+1 = n by omega] at hp
  obtain ⟨body,hb⟩ := h.rule_iff.mp hp
  exact ⟨hn,p,body,hb,step⟩

theorem checked {d text w f} (h : Mly.Records d text) (hf : check w f = true) :
    ∃ ts : Array Lexer.Token, Lexer.ScanSyntax {file := f.filename} .adjacent f.source.toList (.ok ts.toList) ∧
      Builds (d.rows.map Prod.fst).toArray ts ["file"] 0 [.decls f.decls] ts.size ∧
      ∀ n, w.Uses n → FileRule n ∧ ∃ p body, d.rows[n-1]? = some (p, body) ∧ Reduction ts n p := by
  obtain ⟨ts,ht,hb⟩ := check_iff.mp hf
  rw [h.numbered]
  exact ⟨ts,ht,replay_sound hb,fun _ hu => recorded h (reconstruct_iff.mpr hb) hu⟩

end Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
