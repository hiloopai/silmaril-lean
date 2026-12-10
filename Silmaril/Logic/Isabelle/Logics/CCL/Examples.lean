module

public import Silmaril.Logic.Isabelle.Logics.CCL.Thms
public import Silmaril.Logic.Isabelle.Logics.CCL.Quotation
import Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Examples

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.CCL.Examples

open Computational

/-- Parity by unary letrec over the tagged sum encoding of zero and successor. -/
def parity (n : Term) :=
  let step := Body.cases (.app .env .x) (.bit false) (.bit true) .bot .bot .env
  Term.letrec (Body.when .x (.bit true) step .env) (.app .x .env) n

theorem parity_three : (logic.{0} axioms).Derives Ground.signature ∅
    (sentence (evaluation (parity (.succ (.succ (.succ .zero)))) (.bit false))) :=
  (eval_pure_iff _ _).mp ⟨20, rfl⟩

example : eval? 20 (parity (.succ (.succ .zero))) = some (.bit true) := rfl

def stream := Term.fix (.pair (.bit true) .x) .tt
def doubled := Term.fix (.pair (.bit true) (.pair (.bit true) .x)) .tt

theorem stream_eval : Eval stream (.pair .tt stream) := .app (.lam _ _) (.pair _ _)
theorem doubled_eval : Eval doubled (.pair .tt (.pair .tt doubled)) := .app (.lam _ _) (.pair _ _)

/-- Project the tail, then force just its first cell. -/
theorem recursive_tail : (logic.{0} axioms).Derives Ground.signature ∅
    (sentence (evaluation stream.snd (.pair .tt stream))) :=
  (eval_iff _ _).mp (.cases stream_eval stream_eval)

theorem wrong_tail : ¬ (logic.{0} axioms).Derives Ground.signature ∅
    (sentence (evaluation stream.snd (.bit false))) :=
  fun h => Value.noConfusion (((eval_iff _ _).mpr recursive_tail).deterministic ((eval_iff _ _).mpr h))

/-- These two different recursive programs are observationally identical. -/
theorem streams : Equiv stream doubled :=
  Proofs.Logic.Isabelle.Logics.CCL.Examples.streams stream_eval doubled_eval

theorem streams_in_EQ : edge EQ stream doubled := EQ_iff.mp streams

/-- Prove the same equality by a three-row derivation through EQgen. -/
theorem streams_pure : (logic.{0} axioms).Derives Ground.signature ∅
    (sentence (seq (equal stream doubled))) :=
  finite_eq (Proofs.Logic.Isabelle.Logics.CCL.Examples.stream_rows stream_eval doubled_eval) (by simp)

/-- Alternatively the semantic proof transfers by regular completeness. -/
theorem streams_regular : Regular [stream, doubled, .pair .tt doubled, .tt] :=
  Proofs.Logic.Isabelle.Logics.CCL.Examples.regular_streams stream_eval doubled_eval

example : (logic.{0} axioms).Derives Ground.signature ∅ (sentence (seq (equal stream doubled))) :=
  (regular_equality_iff streams_regular (by simp) (by simp)).mp streams

theorem stream_terminates : (logic.{0} axioms).Derives Ground.signature ∅ (sentence (seq (Trm stream))) :=
  (trm_iff stream).mp ⟨_, stream_eval⟩

/-- Bottom is an order row against this stream, but cannot equal it. -/
theorem not_bottom_stream : ¬ (logic.{0} axioms).Derives Ground.signature ∅
    (sentence (seq (equal .bot stream))) :=
  fun d => eq_bot_iff.mp ((valid_equal standard _ _).mp (pure_sound standard d)).symm _ stream_eval

theorem stream_unfold : (logic.{0} axioms).Derives Ground.signature ∅
    (sentence (seq (equal stream (.pair .tt stream)))) :=
  (Ground.derives_empty_iff system code _).mp
    (Law.applyB (.subst (.pair (.bit true) .x) .env (.app .x .x) (.app .x .x)) .tt _).derives

theorem lazy_left : (logic.{0} axioms).Derives Ground.signature ∅
    (sentence (seq (equal (.inl .bot) .bot).neg)) :=
  (Ground.derives_empty_iff system code _).mp (Law.distinct (.pair .tt .bot)).derives

theorem no_bottom_result (v : Value) :
    ¬ (logic.{0} axioms).Derives Ground.signature ∅ (sentence (evaluation .bot v)) :=
  fun d => bot_diverges v ((eval_iff _ _).mpr d)

theorem po_unfold : system.derives [] (seq (setEq (.gfp (.gen false)) (.map (.gen false) (.gfp (.gen false))))) :=
  mp (Law.gfp_tarski (.gen false)).derives (Law.gen_mono false).derives

theorem monotonicity_needed :
    ¬ system.derives [] (seq (setEq (.gfp .compl) (.map .compl (.gfp .compl)))) :=
  fun d => Proofs.Logic.Isabelle.Logics.CCL.Examples.complement_not_fixed _
    ((valid_setEq standard _ _).mp (sound standard d))

open scoped CCL.Quotation

example : eval? 8 ccl%[(λx y :: i. x) true bot] = some (.bit true) := rfl
example : eval? 8 ccl%[(λx :: i. (λx :: i. x) false) true] = some (.bit false) := rfl
example : eval? 8 ccl%[fst (fix (λx :: i. pair true x))] = some (.bit true) := rfl
example : eval? 8 ccl%[(λx :: i. ‹stream.embed›) false] = some (.pair .tt stream) := rfl

theorem quoted_head : (logic.{0} axioms).Derives Ground.signature ∅
    (sentence (evaluation ccl%[fst (fix (λx :: i. pair true x))] (.bit true))) :=
  (eval_pure_iff _ _).mp ⟨8, rfl⟩

end Silmaril.Logic.Isabelle.Logics.CCL.Examples
