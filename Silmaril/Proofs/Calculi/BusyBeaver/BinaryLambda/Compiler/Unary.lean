module

public import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Compiler.Church
public import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Compiler.Compile

public section

open Cslib (SKI)
open Nat.Partrec (Code)
open Relation (ReflTransGen)
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open scoped Cslib.SKI Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Proofs

private theorem toLambda_eq_toCSLib (t : Term) : toLambda t = toCSLib t := by
  induction t <;> simp [toLambda, toCSLib, *]

private theorem fv_empty_of_steps {a b : Lambda} (h : ReflTransGen FullBeta a b) (ha : a.fv = ∅) :
    b.fv = ∅ := by
  induction h with
  | refl => exact ha
  | tail _ step ih => exact Finset.subset_empty.mp ((FullBeta.step_not_fv step).trans_eq ih)

private theorem halts_iff_normalizes {t : Term} (ht : Closed t) :
    BinaryLambda.Halts t ↔ Normalizes (toLambda t) := by
  rw [halts_iff_exists_betaNormal, Normalizes, toLambda_eq_toCSLib, and_iff_right ht]
  constructor
  · rintro ⟨u, h, hn⟩
    exact ⟨_, betaSteps_iff.mp h, hn⟩
  · rintro ⟨u, h, hn⟩
    obtain ⟨v, rfl⟩ := (exists_toCSLib_iff _).mpr (fv_empty_of_steps h (toCSLib_fv t))
    exact ⟨_, betaSteps_iff.mpr h, hn⟩

theorem halts_encode_iff {t : Term} : Halts (encode t) ↔ BinaryLambda.Halts t := by
  constructor
  · rintro ⟨u, hu, hc, hn⟩
    have e := Option.some.inj ((decode_encode t).symm.trans hu)
    subst u
    exact (halts_iff_normalizes hc).mpr hn
  · intro h
    have hc := (halts_iff_exists_betaNormal.mp h).1
    exact ⟨t, decode_encode t, hc, (halts_iff_normalizes hc).mp h⟩

private theorem normal_stays {a b : Term} (ha : Closed a) (hn : BetaNormal a)
    (h : BetaSteps a b) : a = b := by
  rcases h.cases_head with e | ⟨c, hc, _⟩
  · exact e
  · exact (betaNormal_iff_no_betaStep ha |>.mp hn c hc).elim

private theorem halts_iff_of_steps {a b : Term} (ha : Closed a) (steps : BetaSteps a b) :
    BinaryLambda.Halts a ↔ BinaryLambda.Halts b := by
  simp only [halts_iff_exists_betaNormal]
  constructor
  · rintro ⟨_, u, hu, hnu⟩
    obtain ⟨v, hbv, huv⟩ := betaStep_confluent steps hu
    have e := normal_stays (betaSteps_closed hu ha) hnu huv
    exact ⟨betaSteps_closed steps ha, u, e ▸ hbv, hnu⟩
  · rintro ⟨_, u, hu, hnu⟩
    exact ⟨ha, u, steps.trans hu, hnu⟩

private theorem closed_round (test : Term) (ht : Closed test) : Closed (round test) :=
  (closed_search ht (closed_ofSKI .I) (closed_ofSKI .I)).1.1.1

theorem compileUnaryWith_closed (q c : Code) : Closed (compileUnaryWith q c) := by
  have hRound := scoped_mono (closed_round (query q) (closed_ofSKI _)) (Nat.zero_le 1)
  have hPair := scoped_mono (closed_ofSKI SKI.NatPair) (Nat.zero_le 1)
  have hCode := scoped_mono (closed_ofSKI (SKI.toChurch (Encodable.encode c))) (Nat.zero_le 1)
  have hFuel := scoped_mono (closed_ofSKI (SKI.toChurch 0)) (Nat.zero_le 1)
  exact ⟨⟨⟨hRound, hRound⟩, ⟨⟨hPair, hCode⟩, Nat.zero_lt_one⟩⟩, hFuel⟩

private theorem compileUnaryWith_step (q c : Code) {input : Term} (hi : Closed input) :
    BetaStep (.app (compileUnaryWith q c) input)
      (search (query q) (packInput c input) (ofSKI (SKI.toChurch 0))) := by
  let arg := toLambda input
  let argBody := toLambda (search (query q) (packInput c (.var 0)) (ofSKI (SKI.toChurch 0)))
  have hr := closed_toLambda (closed_round (query q) (closed_ofSKI _))
  have hp := closed_toLambda (closed_ofSKI SKI.NatPair)
  have hc := closed_toLambda (closed_ofSKI (SKI.toChurch (Encodable.encode c)))
  have hz := closed_toLambda (closed_ofSKI (SKI.toChurch 0))
  have opened : argBody.open' arg =
      toLambda (search (query q) (packInput c input) (ofSKI (SKI.toChurch 0))) := by
    simp only [argBody, arg, search, packInput, toLambda, open', openRec_app, openRec_bvar,
      ite_true, open_lc _ _ _ hr, open_lc _ _ _ hp, open_lc _ _ _ hc, open_lc _ _ _ hz]
  have h : (argBody.abs.app arg).FullBeta (argBody.open' arg) :=
    .base (.beta (closed_toLambda (compileUnaryWith_closed q c)) (closed_toLambda hi))
  rw [opened] at h
  simpa only [BetaStep, ← toLambda_eq_toCSLib, compileUnaryWith, toLambda] using h

theorem compileUnaryWith_ski_exact {q : Code} (hq : TestCode q) (c : Code) (n : Nat) :
    (c.eval n).Dom ↔ BinaryLambda.Halts (.app (compileUnaryWith q c) (ofSKI (SKI.toChurch n))) := by
  let input := packInput c (ofSKI (SKI.toChurch n))
  let packed := Nat.pair (Encodable.encode c) n
  let program := search (query q) input (ofSKI (SKI.toChurch 0))
  have hi := closed_ofSKI (SKI.toChurch n)
  have hInput : Closed input := closed_ofSKI (SKI.NatPair ⬝ _ ⬝ _)
  have hScope : Closed program := closed_search (closed_ofSKI _) hInput (closed_ofSKI _)
  have hSearch := search_normalizes (query q) input (fun k => ofSKI (SKI.toChurch k))
    (fun k => boundedHit (Nat.pair packed k))
    (closed_ofSKI _) hInput (fun _ => closed_ofSKI _) (fun _ => rfl) (fun k =>
      query_correct_of_isChurch hq
        (SKI.natPair_correct _ _ _ _ (SKI.toChurch_correct _) (SKI.toChurch_correct _)) k)
  have hApp : Closed (.app (compileUnaryWith q c) (ofSKI (SKI.toChurch n))) :=
    ⟨compileUnaryWith_closed q c, hi⟩
  rw [halts_iff_of_steps hApp (.single (compileUnaryWith_step q c hi)),
    halts_iff_normalizes hScope, hSearch, evaln_hit]
  simp [boundedHit, packed, Nat.unpair_pair, Denumerable.ofNat_encode]

theorem compileUnaryWith_exact {q : Code} (hq : TestCode q) (c : Code) (n : Nat) :
    (c.eval n).Dom ↔ BinaryLambda.Halts (.app (compileUnaryWith q c) (churchNumeral n)) := by
  have hFn := (closed_iff_lc _).mp (compileUnaryWith_closed q c)
  have hScope : Closed (.app (compileUnaryWith q c) (ofSKI (SKI.toChurch n))) :=
    ⟨compileUnaryWith_closed q c, closed_ofSKI _⟩
  have hSteps : BetaSteps (.app (compileUnaryWith q c) (ofSKI (SKI.toChurch n)))
      (.app (compileUnaryWith q c) (churchNumeral n)) :=
    betaSteps_iff.mpr (FullBeta.redex_app_r_cong (betaSteps_iff.mp (churchNumeral_steps n)) hFn)
  exact (compileUnaryWith_ski_exact hq c n).trans (halts_iff_of_steps hScope hSteps)

set_option maxRecDepth 4096 in
theorem compileUnaryWith_computable (q : Code) : Computable (fun c => encode (compileUnaryWith q c)) := by
  let searchBits := encode (round (query q))
  let leadingBits : List Bool :=
    [false, false, false, true, false, true, false, true] ++ searchBits ++ searchBits ++
      [false, true, false, true] ++ encode (ofSKI SKI.NatPair)
  let suffix : List Bool := encode (.var 0) ++ encode (ofSKI (SKI.toChurch 0))
  have index := encode_numeral_computable.comp (Computable.encode (α := Code))
  refine (Computable.list_append.comp
    (Computable.list_append.comp (Computable.const leadingBits) index)
    (Computable.const suffix)).of_eq ?_
  intro c
  simp only [compileUnaryWith, search, packInput, encode, leadingBits, searchBits, suffix,
    List.append_assoc, List.cons_append, List.nil_append]

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Proofs
