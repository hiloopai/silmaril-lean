module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Defs
import all Silmaril.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Defs
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Thms
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Thms

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs

open Cslib Cslib.LambdaCalculus.LocallyNameless
open Untyped.Term (BetaAt BetaNormal FullBeta LC Leftmost Xi)

public theorem wordHalts_iff_decoded_halts {word : List Bool} :
    WordHalts word ↔ ∃ term, decode word = some term ∧ Halts term := by
  constructor
  · rintro ⟨t, n, hd, hc, steps, hn⟩
    have hfv : n.fv = ∅ := by
      clear hn
      induction steps with
      | refl => exact toCSLib_fv t
      | tail _ step ih =>
        exact Finset.subset_empty.mp (ih ▸ FullBeta.step_not_fv step)
    obtain ⟨normal, rfl⟩ := (exists_toCSLib_iff n).mpr hfv
    exact ⟨t, hd, halts_iff_exists_betaNormal.mpr ⟨hc, normal, betaSteps_iff.mpr steps, hn⟩⟩
  · rintro ⟨t, hd, hh⟩
    obtain ⟨hc, normal, steps, hn⟩ := halts_iff_exists_betaNormal.mp hh
    exact ⟨t, toCSLib normal, hd, hc, betaSteps_iff.mp steps, hn⟩

public theorem halts_iff_leftmost {word : List Bool} :
    WordHalts word ↔ ∃ term normal, decode word = some term ∧ Closed term ∧
      Relation.ReflTransGen Leftmost (toCSLib term) normal ∧ normal.BetaNormal := by
  constructor
  · rintro ⟨t, n, hw, hc, steps, hn⟩
    exact ⟨t, n, hw, hc, Leftmost.normalization ((closed_iff_lc t).mp hc) steps hn, hn⟩
  · rintro ⟨t, n, hw, hc, steps, hn⟩
    have relax {a b : LTerm} (ha : LC a) (hs : Relation.ReflTransGen Leftmost a b) :
        Relation.ReflTransGen FullBeta a b ∧ LC b := by
      induction hs with
      | refl => exact ⟨.refl, ha⟩
      | tail _ step ih => exact ⟨ih.1.tail (BetaAt.to_step step ih.2), step.lc_r ih.2⟩
    exact ⟨t, n, hw, hc, (relax ((closed_iff_lc t).mp hc) steps).1, hn⟩

private theorem serialize_embed (t : Term) :
    serialize (toCSLib t) = some (encode t) := by
  induction t <;> simp_all [toCSLib, serialize, encode]

private theorem serialize_inv {s : LTerm} {word : List Bool}
    (h : serialize s = some word) :
    ∃ t : Term, s = toCSLib t ∧ word = encode t := by
  induction s generalizing word with
  | bvar i =>
    cases h
    exact ⟨.var i, rfl, rfl⟩
  | fvar x => simp [serialize] at h
  | abs body ih =>
    obtain ⟨bits, hb, hw⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨t, rfl, rfl⟩ := ih hb
    exact ⟨.lam t, rfl, hw.symm⟩
  | app fn arg ihFn ihArg =>
    simp only [serialize, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨left, hl, right, hr, hw⟩ := h
    obtain ⟨l, rfl, rfl⟩ := ihFn hl
    obtain ⟨r, rfl, rfl⟩ := ihArg hr
    exact ⟨.app l r, rfl, Option.some.inj hw.symm⟩

private theorem mem_freeNames {x : Nat} {t : LTerm} : x ∈ freeNames t ↔ x ∈ t.fv := by
  induction t <;> simp_all [freeNames]

private theorem root_sound {source target : LTerm} (h : root (source, target)) :
    FullBeta source target := by
  cases source with
  | app fn arg =>
    cases fn with
    | abs body =>
      simp only [root, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hBody, hArg⟩, rfl⟩ := h
      exact .base (.beta ((Untyped.Term.lcAt_iff_LC _).mp hBody)
        ((Untyped.Term.lcAt_iff_LC _).mp hArg))
    | _ => simp [root] at h
  | _ => simp [root] at h

private theorem descend_sound {pair next : LTerm × LTerm} {edge : Direction}
    (h : descend pair edge = some next) (hs : FullBeta next.1 next.2) :
    FullBeta pair.1 pair.2 := by
  rcases pair with ⟨source, target⟩
  rcases edge with (left | x)
  · cases left <;> cases source <;> cases target <;> simp [descend] at h
    · obtain ⟨⟨rfl, hlc⟩, rfl⟩ := h
      exact .appR ((Untyped.Term.lcAt_iff_LC _).mp hlc) hs
    · obtain ⟨⟨rfl, hlc⟩, rfl⟩ := h
      exact .appL ((Untyped.Term.lcAt_iff_LC _).mp hlc) hs
  · cases source <;> cases target <;> simp [descend, mem_freeNames] at h
    rename_i body body'
    obtain ⟨⟨hx, hx'⟩, rfl⟩ := h
    rw [Untyped.Term.open_close x body 0 hx, Untyped.Term.open_close x body' 0 hx']
    exact FullBeta.step_abs_close hs

private theorem fold_path_none (path : Path) :
    path.foldl pathStep none = none := by
  induction path <;> simp_all [pathStep]

private theorem checkStep_sound {pair : LTerm × LTerm} {path : Path}
    (h : checkStep pair.1 pair.2 path) : FullBeta pair.1 pair.2 := by
  induction path generalizing pair with
  | nil => exact root_sound h
  | cons edge path ih =>
    rcases pair with ⟨source, target⟩
    cases hd : descend (source, target) edge with
    | none => simp [checkStep, pathStep, hd, fold_path_none] at h
    | some next =>
      apply descend_sound hd
      apply ih (pair := next)
      simpa [checkStep, pathStep, hd] using h

private theorem checkStep_complete {source target : LTerm} (step : FullBeta source target) :
    ∃ path, checkStep source target path = true := by
  induction step with
  | base h =>
    cases h with
    | beta hBody hArg =>
      exact ⟨[], by simp only [checkStep, List.foldl_nil, Option.any_some, root,
        (Untyped.Term.lcAt_iff_LC _).mpr hBody, (Untyped.Term.lcAt_iff_LC _).mpr hArg,
        decide_true, Bool.and_self]⟩
  | appL h _ ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨.inl true :: p, by simpa [checkStep, pathStep, descend, (Untyped.Term.lcAt_iff_LC _).mpr h]
      using hp⟩
  | appR h _ ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨.inl false :: p, by simpa [checkStep, pathStep, descend, (Untyped.Term.lcAt_iff_LC _).mpr h]
      using hp⟩
  | @abs body body' xs _ ih =>
    obtain ⟨x, hx⟩ := fresh_exists (xs ∪ body.fv ∪ body'.fv)
    simp only [Finset.mem_union, not_or] at hx
    obtain ⟨p, hp⟩ := ih x hx.1.1
    exact ⟨.inr x :: p, by simpa [checkStep, pathStep, descend, mem_freeNames, hx.1.2, hx.2]
      using hp⟩

private theorem fold_trace_none (trace : Trace) :
    trace.foldl traceStep none = none := by
  induction trace <;> simp_all [traceStep]

private theorem traceEnd_sound {source target : LTerm} {trace : Trace}
    (h : traceEnd source trace = some target) :
    Relation.ReflTransGen FullBeta source target := by
  induction trace generalizing source with
  | nil =>
    cases h
    exact .refl
  | cons entry trace ih =>
    rcases entry with ⟨path, next⟩
    change trace.foldl traceStep (if checkStep source next path then some next else none) =
      some target at h
    split at h
    · exact (Relation.ReflTransGen.single (checkStep_sound (pair := (source, next)) (by assumption))).trans
        (ih (source := next) h)
    · simp [fold_trace_none] at h

private theorem traceEnd_complete {source target : LTerm}
    (steps : Relation.ReflTransGen FullBeta source target) :
    ∃ trace, traceEnd source trace = some target := by
  induction steps with
  | refl => exact ⟨[], rfl⟩
  | @tail mid last _ step ih =>
    obtain ⟨trace, ht⟩ := ih
    obtain ⟨path, hp⟩ := checkStep_complete step
    refine ⟨trace ++ [(path, last)], ?_⟩
    unfold traceEnd at *
    simp [List.foldl_append, ht, traceStep, hp]

private theorem verify_sound {word : List Bool} {cert : Certificate} (h : verify word cert) :
    WordHalts word := by
  obtain ⟨start, trace⟩ := cert
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at h
  obtain ⟨⟨hs, hc⟩, normal, ht, hn⟩ := h
  obtain ⟨t, rfl, rfl⟩ := serialize_inv hs
  exact ⟨t, normal, decode_encode t,
    (closed_iff_lc t).mpr ((Untyped.Term.lcAt_iff_LC _).mp hc), traceEnd_sound ht, hn⟩

private theorem verify_complete {word : List Bool} (h : WordHalts word) :
    ∃ cert, verify word cert = true := by
  obtain ⟨t, n, hw, hc, steps, hn⟩ := h
  obtain ⟨trace, ht⟩ := traceEnd_complete steps
  refine ⟨(toCSLib t, trace), ?_⟩
  simp [verify, serialize_embed, decode_eq_some_iff.mp hw, ht, (show n.countRedexes = 0 from hn),
    (Untyped.Term.lcAt_iff_LC _).mpr ((closed_iff_lc t).mp hc)]

public theorem checkCertificate_sound {word : List Bool} {index : Nat}
    (h : checkCertificate word index = true) : WordHalts word := by
  unfold checkCertificate at h
  rw [Option.any_eq_true] at h
  obtain ⟨cert, _, hv⟩ := h
  exact verify_sound hv

public theorem checkCertificate_complete {word : List Bool} (h : WordHalts word) :
    ∃ index, checkCertificate word index = true := by
  let _ := termEncoding
  obtain ⟨cert, hv⟩ := verify_complete h
  exact ⟨Encodable.encode cert, by simp [checkCertificate, Encodable.encodek, hv]⟩

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs
