module

public import Silmaril.Logic.Isabelle.Logics.CCL.Observation.Defs

public section
namespace Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Observation

open Silmaril.Logic.Isabelle.Logics.CCL
variable {s t u s' t' : Term} {v w : Value}

theorem embed_run (t c x y : Term) : t.embed.run c x y = t := by
  induction t <;> simp [Term.embed, Body.run, *]

private theorem ctx_trans (h : Contextual s t) (k : Contextual t u) : Contextual s u :=
  fun b c a => k b c (h b c a)

private theorem close (h : Contextual s t) (b : Body) (c : Term) :
    Contextual (b.call c s) (b.call c t) := by
  intro d e
  simpa only [Body.call, Body.run, embed_run] using h (.subst d e.embed b b) c

private theorem preserves (h : Below s t) (e : Terminates s) : Terminates t := by
  obtain ⟨v, e⟩ := e
  obtain ⟨w, f, _⟩ := h.unfold v e
  exact ⟨w, f⟩

private theorem sound (h : Below s t) : Contextual s t :=
  fun b c => preserves (compatible b (.refl c) h h)

private theorem transport (h : Contextual s t) (e : Equiv s s') (f : Equiv t t') :
    Contextual s' t' :=
  ctx_trans (sound (eq_iff.mp e).2) (ctx_trans h (sound (eq_iff.mp f).1))

/-- Distinguish the four canonical heads by returning true exactly at one head. -/
private def tag : Value → ℕ
  | .bit true => 0
  | .bit false => 1
  | .pair _ _ => 2
  | .lam _ _ => 3

private def hit (n i : ℕ) : Term := if n = i then .tt else .bot
private def test (n : ℕ) : Body :=
  .cases .x (hit n 0).embed (hit n 1).embed (hit n 2).embed (hit n 3).embed .env

private theorem test_eq (n : ℕ) (v : Value) : Equiv ((test n).call .tt v.term) (hit n (tag v)) := by
  simp only [test, Body.call, Body.run, embed_run]
  have h := case_beta v (hit n 0) (hit n 1) (hit n 2).embed (hit n 3).embed .tt
  cases v with
  | bit b => cases b <;> exact h
  | pair | lam => simpa only [tag, Value.select, Body.call, embed_run] using h

private theorem same_tag (h : Contextual v.term w.term) : tag v = tag w := by
  have k := transport (close h (test (tag v)) .tt) (test_eq _ _) (test_eq _ _)
  by_contra hn
  simp only [hit, ite_true, hn, ite_false] at k
  obtain ⟨z, e⟩ := k .x .tt ⟨.bit true, .bit true⟩
  exact bot_diverges z e

private theorem components (h : Contextual v.term w.term) : Matches Contextual v w := by
  have ht := same_tag h
  cases v <;> cases w
  case pair.pair a b c d =>
    have split (p : Body) : Contextual (p.run .tt a b) (p.run .tt c d) :=
      transport (close h (.cases .x .bot .bot p .bot .env) .tt)
        (case_beta (.pair a b) .bot .bot p .bot .tt) (case_beta (.pair c d) .bot .bot p .bot .tt)
    exact ⟨split .x, split .y⟩
  case lam.lam f c g d =>
    exact fun x => transport (close h (.app .x .env) x) (app_beta f c x) (app_beta g d x)
  case bit.bit a b => cases a <;> cases b <;> simp [tag, Matches] at *
  case bit.pair a _ _ | bit.lam a _ _ => cases a <;> simp [tag] at ht
  case pair.bit _ _ b | lam.bit _ _ b => cases b <;> simp [tag] at ht
  all_goals simp [tag] at ht

theorem contextual_iff : Below s t ↔ Contextual s t := by
  refine ⟨sound, fun h => ⟨Contextual, ?_, h⟩⟩
  intro a b k v e
  obtain ⟨w, f⟩ := k .x .tt ⟨v, e⟩
  exact ⟨w, f, components (transport k e.equiv f.equiv)⟩

end Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Observation
