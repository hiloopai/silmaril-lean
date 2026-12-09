module

public import Silmaril.Formats.JsonQuery.JqPathSupport.Defs
public import Silmaril.Formats.JsonQuery.Thms
public import Silmaril.Formats.JsonQuery.Category.Thms

/-!
# Proofs for `Silmaril.Formats.JsonQuery.JqPathSupport`

Restated in `Silmaril.Formats.JsonQuery.JqPathSupport.Thms`.
-/

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonQuery.JqPathSupport

open CategoryTheory
open Silmaril.Formats
open Silmaril.Formats.JsonQuery
open Silmaril.Formats.JsonQuery.JqPathSupport
open JsonPathProfile (ReadPath)

/-! ## `Except` reduction lemmas -/

section ExceptSimp
variable {ε α β : Type}

@[simp] theorem except_bind_ok (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
@[simp] theorem except_bind_error (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl
@[simp] theorem except_map_ok (f : α → β) (a : α) :
    (f <$> (Except.ok a : Except ε α)) = Except.ok (f a) := rfl
@[simp] theorem except_map_error (f : α → β) (e : ε) :
    (f <$> (Except.error e : Except ε α)) = Except.error e := rfl
@[simp] theorem except_pure (a : α) : (pure a : Except ε α) = Except.ok a := rfl

end ExceptSimp

/-! ## Reading observations -/

theorem readObs_eq_ok_iff {p : ReadPath} {o : Obs} {v : Doc} :
    readObs p o = .ok v ↔ o = .ok (some v) := by
  rcases o with e | (_ | w) <;> simp [readObs]

theorem readObs_eq_error_miss_iff {p q : ReadPath} {o : Obs} :
    readObs p o = .error (.miss q) ↔ q = p ∧ o = .ok none := by
  rcases o with e | (_ | w) <;> simp [readObs, eq_comm]

theorem readObs_eq_error_invalid_iff {p q : ReadPath} {o : Obs} {e : JsonWire.Path.LookupError} :
    readObs p o = .error (.invalid q e) ↔ q = p ∧ o = .error e := by
  rcases o with e' | (_ | w) <;> simp [readObs, eq_comm]

theorem readAll_append (ω : Observation) (ps qs : List ReadPath) :
    readAll ω (ps ++ qs) = (do
      let xs ← readAll ω ps
      let ys ← readAll ω qs
      pure (xs ++ ys)) := by
  induction ps with
  | nil => simp only [List.nil_append, readAll, except_bind_ok]; cases readAll ω qs <;> rfl
  | cons p ps ih =>
    simp only [List.cons_append, readAll, ih]
    cases readObs p (ω p) <;> simp only [except_bind_ok, except_bind_error]
    cases readAll ω ps <;> simp only [except_bind_ok, except_bind_error]
    cases readAll ω qs <;> rfl

/-! ## Observation extensionality -/

theorem readFields_congr {ω₁ ω₂ : Observation} :
    ∀ {fs : List (String × ReadPath)}, (∀ p ∈ fs.map Prod.snd, ω₁ p = ω₂ p) →
      readFields ω₁ fs = readFields ω₂ fs
  | [], _ => rfl
  | (k, p) :: rest, h => by
    simp only [readFields]
    rw [h p (by simp), readFields_congr (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem outputs_congr {ω₁ ω₂ : Observation} :
    ∀ {P : Prog}, (∀ p ∈ P.schedule, ω₁ p = ω₂ p) → P.outputs ω₁ = P.outputs ω₂
  | .read p, h => by simp only [Prog.outputs]; rw [h p (by simp [Prog.schedule])]
  | .lit _, _ => rfl
  | .comma a b, h => by
    simp only [Prog.outputs]
    rw [outputs_congr (fun p hp => h p (List.mem_append_left _ hp)),
      outputs_congr (fun p hp => h p (List.mem_append_right _ hp))]
  | .collect a, h => by
    simp only [Prog.outputs]; rw [outputs_congr (P := a) h]
  | .project fs, h => by
    simp only [Prog.outputs]; rw [readFields_congr h]

theorem mem_support_iff {P : Prog} {p : ReadPath} : p ∈ P.support ↔ p ∈ P.schedule :=
  List.mem_toFinset

theorem outputs_congr_support {P : Prog} {ω₁ ω₂ : Observation}
    (h : ∀ p ∈ P.support, ω₁ p = ω₂ p) : P.outputs ω₁ = P.outputs ω₂ :=
  outputs_congr fun p hp => h p (mem_support_iff.2 hp)

theorem outputs_eq_outputsOn (P : Prog) (ω : Observation) :
    P.outputs ω = P.outputsOn (fun p => ω p.1) :=
  outputs_congr_support fun p hp => by simp [hp]

/-! ## Order and multiplicity: read streams are their schedules -/

theorem outputs_eq_readAll_of_isReadStream (ω : Observation) :
    ∀ {P : Prog}, P.IsReadStream → P.outputs ω = readAll ω P.schedule
  | .read p, _ => by
    simp only [Prog.outputs, Prog.schedule, readAll]
    cases readObs p (ω p) <;> rfl
  | .comma a b, ⟨ha, hb⟩ => by
    simp only [Prog.outputs, Prog.schedule, readAll_append,
      outputs_eq_readAll_of_isReadStream ω ha, outputs_eq_readAll_of_isReadStream ω hb]

/-! ## Success is exactly reach; failures name a scheduled read -/

theorem readFields_ok_iff {ω : Observation} :
    ∀ {fs : List (String × ReadPath)},
      (∃ kvs, readFields ω fs = .ok kvs) ↔ ∀ p ∈ fs.map Prod.snd, ∃ v, ω p = .ok (some v)
  | [] => by simp [readFields]
  | (k, p) :: rest => by
    have ih := readFields_ok_iff (ω := ω) (fs := rest)
    simp only [readFields, List.map_cons, List.mem_cons, forall_eq_or_imp]
    rcases ho : ω p with e | (_ | v)
    · simp [readObs]
    · simp [readObs]
    · rw [← ih]
      simp only [readObs]
      cases readFields ω rest <;> simp

theorem outputs_ok_iff {ω : Observation} :
    ∀ {P : Prog}, (∃ vs, P.outputs ω = .ok vs) ↔ ∀ p ∈ P.schedule, ∃ v, ω p = .ok (some v)
  | .read p => by
    simp only [Prog.outputs, Prog.schedule, List.mem_singleton, forall_eq]
    rcases ω p with e | (_ | v) <;> simp [readObs, Except.map]
  | .lit _ => by simp [Prog.outputs, Prog.schedule]
  | .comma a b => by
    have iha := outputs_ok_iff (ω := ω) (P := a)
    have ihb := outputs_ok_iff (ω := ω) (P := b)
    simp only [Prog.outputs, Prog.schedule, List.mem_append]
    constructor
    · rintro ⟨vs, h⟩ p hp
      cases ha : a.outputs ω with
      | error e => simp [ha] at h
      | ok xs =>
        cases hb : b.outputs ω with
        | error e => simp [ha, hb] at h
        | ok ys => exact hp.elim (iha.1 ⟨xs, ha⟩ p) (ihb.1 ⟨ys, hb⟩ p)
    · intro h
      obtain ⟨xs, hx⟩ := iha.2 fun p hp => h p (.inl hp)
      obtain ⟨ys, hy⟩ := ihb.2 fun p hp => h p (.inr hp)
      exact ⟨xs ++ ys, by rw [hx, hy]; rfl⟩
  | .collect a => by
    have iha := outputs_ok_iff (ω := ω) (P := a)
    simp only [Prog.outputs, Prog.schedule, ← iha]
    cases a.outputs ω <;> simp
  | .project fs => by
    simp only [Prog.outputs, Prog.schedule, ← readFields_ok_iff]
    cases readFields ω fs <;> simp

theorem readFields_error {ω : Observation} {f : ReadFailure} :
    ∀ {fs : List (String × ReadPath)}, readFields ω fs = .error f →
      ∃ p ∈ fs.map Prod.snd, readObs p (ω p) = .error f
  | [], h => by cases h
  | (k, p) :: rest, h => by
    simp only [readFields] at h
    cases hp : readObs p (ω p) with
    | error e =>
      rw [hp] at h; cases h; exact ⟨p, by simp, hp⟩
    | ok v =>
      rw [hp] at h
      cases hr : readFields ω rest with
      | error e =>
        rw [hr] at h; cases h
        obtain ⟨q, hq, hq'⟩ := readFields_error hr
        exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩
      | ok kvs => rw [hr] at h; cases h

theorem outputs_error {ω : Observation} {f : ReadFailure} :
    ∀ {P : Prog}, P.outputs ω = .error f → ∃ p ∈ P.schedule, readObs p (ω p) = .error f
  | .read p, h => by
    simp only [Prog.outputs] at h
    cases hp : readObs p (ω p) with
    | error e => rw [hp] at h; cases h; exact ⟨p, by simp [Prog.schedule], hp⟩
    | ok v => rw [hp] at h; cases h
  | .lit _, h => by cases h
  | .comma a b, h => by
    simp only [Prog.outputs] at h
    cases ha : a.outputs ω with
    | error e =>
      rw [ha] at h; cases h
      obtain ⟨p, hp, hp'⟩ := outputs_error ha
      exact ⟨p, List.mem_append_left _ hp, hp'⟩
    | ok xs =>
      rw [ha] at h
      cases hb : b.outputs ω with
      | error e =>
        rw [hb] at h; cases h
        obtain ⟨p, hp, hp'⟩ := outputs_error hb
        exact ⟨p, List.mem_append_right _ hp, hp'⟩
      | ok ys => rw [hb] at h; cases h
  | .collect a, h => by
    simp only [Prog.outputs] at h
    cases ha : a.outputs ω with
    | error e => rw [ha] at h; cases h; exact outputs_error (P := a) ha
    | ok xs => rw [ha] at h; cases h
  | .project fs, h => by
    simp only [Prog.outputs] at h
    cases hr : readFields ω fs with
    | error e => rw [hr] at h; cases h; exact readFields_error hr
    | ok kvs => rw [hr] at h; cases h

theorem outputs_error_miss {ω : Observation} {P : Prog} {q : ReadPath}
    (h : P.outputs ω = .error (.miss q)) : q ∈ P.schedule ∧ ω q = .ok none := by
  obtain ⟨p, hp, hp'⟩ := outputs_error h
  obtain ⟨rfl, ho⟩ := readObs_eq_error_miss_iff.1 hp'
  exact ⟨hp, ho⟩

theorem outputs_error_invalid {ω : Observation} {P : Prog} {q : ReadPath}
    {e : JsonWire.Path.LookupError} (h : P.outputs ω = .error (.invalid q e)) :
    q ∈ P.schedule ∧ ω q = .error e := by
  obtain ⟨p, hp, hp'⟩ := outputs_error h
  obtain ⟨rfl, ho⟩ := readObs_eq_error_invalid_iff.1 hp'
  exact ⟨hp, ho⟩

/-! ## Agreement with `Jq.eval` -/

private theorem flatMap_singleton_eq_map {α β : Type} (f : α → β) :
    ∀ xs : List α, xs.flatMap (fun x => [f x]) = xs.map f
  | [] => rfl
  | x :: xs => by simp [flatMap_singleton_eq_map f xs]

private theorem objEntries_nil
    (invokeFn : String → Nat → Jq.Env Doc → Jq.Expr → Doc → Jq.Outcome Doc)
    (env : Jq.Env Doc) (doc : Doc) (partials : List (List (String × Doc))) :
    Jq.evalObjEntriesWith invokeFn env [] doc partials =
      Jq.Outcome.ok (partials.map Jq.JsonCarrier.mkObject) := rfl

private theorem objEntries_cons_lit
    (invokeFn : String → Nat → Jq.Env Doc → Jq.Expr → Doc → Jq.Outcome Doc)
    (env : Jq.Env Doc) (doc : Doc) (name : String) (valExpr : Jq.Expr)
    (rest : List (Jq.ObjEntry Jq.Expr)) (partials : List (List (String × Doc))) (v : Doc)
    (hv : Jq.evalWithCall invokeFn env valExpr doc = Jq.Outcome.pure v) :
    Jq.evalObjEntriesWith invokeFn env (⟨.lit name, valExpr⟩ :: rest) doc partials =
      Jq.evalObjEntriesWith invokeFn env rest doc
        (partials.map fun q => Jq.setAssoc q name v) := by
  show (match (Jq.evalWithCall invokeFn env valExpr doc).error? with
    | some e => Jq.Outcome.fail e
    | none => Jq.evalObjEntriesWith invokeFn env rest doc
        (partials.flatMap fun q => [name].flatMap fun kn =>
          (Jq.evalWithCall invokeFn env valExpr doc).outputs.map fun vv => Jq.setAssoc q kn vv)) = _
  rw [hv]
  simp [Jq.Outcome.pure, flatMap_singleton_eq_map]

private theorem objEntries_of_readFields
    (invokeFn : String → Nat → Jq.Env Doc → Jq.Expr → Doc → Jq.Outcome Doc)
    (env : Jq.Env Doc) (doc : Doc)
    (hread : ∀ p v, JsonPathProfile.resolve doc p = .ok (some v) →
      Jq.evalWithCall invokeFn env (readPathToJqExpr p) doc = Jq.Outcome.pure v) :
    ∀ (fs : List (String × ReadPath)) (kvs : List (String × Doc))
      (partials : List (List (String × Doc))),
      readFields (observe doc) fs = .ok kvs →
      Jq.evalObjEntriesWith invokeFn env
          (fs.map fun kp => ⟨.lit kp.1, readPathToJqExpr kp.2⟩) doc partials =
        Jq.Outcome.ok (partials.map fun q =>
          Jq.JsonCarrier.mkObject (kvs.foldl (fun acc kv => Jq.setAssoc acc kv.1 kv.2) q))
  | [], kvs, partials, h => by
    cases h; exact objEntries_nil invokeFn env doc partials
  | (k, p) :: rest, kvs, partials, h => by
    simp only [readFields] at h
    cases hp : readObs p (observe doc p) with
    | error e => rw [hp] at h; cases h
    | ok v =>
      rw [hp] at h
      cases hr : readFields (observe doc) rest with
      | error e => rw [hr] at h; cases h
      | ok kvs' =>
        rw [hr] at h; cases h
        have hv := hread p v (readObs_eq_ok_iff.1 hp)
        rw [List.map_cons, objEntries_cons_lit invokeFn env doc k _ _ partials v hv,
          objEntries_of_readFields invokeFn env doc hread rest kvs' _ hr, List.map_map]
        rfl

theorem eval_toExpr_of_outputs_ok {doc : Doc} (hsc : AllKeysScalarUnicode doc)
    (env : Jq.Env Doc) :
    ∀ {P : Prog} {vs : List Doc}, P.outputs (observe doc) = .ok vs →
      Jq.eval env P.toExpr doc = Jq.Outcome.ok vs
  | .read p, vs, h => by
    simp only [Prog.outputs] at h
    cases hp : readObs p (observe doc p) with
    | error e => rw [hp] at h; cases h
    | ok v =>
      rw [hp] at h; cases h
      exact jq_eval_of_readPath_resolve_some hsc (readObs_eq_ok_iff.1 hp) env
  | .lit l, vs, h => by cases h; rfl
  | .comma a b, vs, h => by
    simp only [Prog.outputs] at h
    cases ha : a.outputs (observe doc) with
    | error e => rw [ha] at h; cases h
    | ok xs =>
      rw [ha] at h
      cases hb : b.outputs (observe doc) with
      | error e => rw [hb] at h; cases h
      | ok ys =>
        rw [hb] at h; cases h
        show (Jq.eval env a.toExpr doc).append (Jq.eval env b.toExpr doc) = _
        rw [eval_toExpr_of_outputs_ok hsc env ha, eval_toExpr_of_outputs_ok hsc env hb]
        rfl
  | .collect a, vs, h => by
    simp only [Prog.outputs] at h
    cases ha : a.outputs (observe doc) with
    | error e => rw [ha] at h; cases h
    | ok xs =>
      rw [ha] at h; cases h
      exact Jq.eval_array_ok env a.toExpr doc xs (eval_toExpr_of_outputs_ok hsc env ha)
  | .project fs, vs, h => by
    simp only [Prog.outputs] at h
    cases hr : readFields (observe doc) fs with
    | error e => rw [hr] at h; cases h
    | ok kvs =>
      rw [hr] at h; cases h
      exact objEntries_of_readFields _ env doc
        (fun p v hp => jq_eval_of_readPath_resolve_some hsc hp env) fs kvs [[]] hr

theorem eval_toExpr_of_allReach {doc : Doc} (hsc : AllKeysScalarUnicode doc)
    (env : Jq.Env Doc) {P : Prog} (hreach : P.AllReach doc) :
    ∃ vs, P.outputs (observe doc) = .ok vs ∧ Jq.eval env P.toExpr doc = Jq.Outcome.ok vs := by
  obtain ⟨vs, h⟩ := outputs_ok_iff.2 hreach
  exact ⟨vs, h, eval_toExpr_of_outputs_ok hsc env h⟩

theorem getPath_of_read_outputs {doc : Doc} (hsc : AllKeysScalarUnicode doc)
    {p : ReadPath} {vs : List Doc} (h : (Prog.read p).outputs (observe doc) = .ok vs) :
    ∃ v, vs = [v] ∧ Jq.getPath doc (readPathToJqPath p) = Jq.Outcome.pure v := by
  simp only [Prog.outputs] at h
  cases hp : readObs p (observe doc p) with
  | error e => rw [hp] at h; cases h
  | ok v =>
    rw [hp] at h; cases h
    exact ⟨v, rfl, jq_getPath_of_readPath_resolve_some hsc (readObs_eq_ok_iff.1 hp)⟩

/-! ## The byte-level square -/

theorem liftFormat_query {F : JsonFormat ReadPath Obs} (b : F.Bytes) (P : Prog) :
    (liftFormat F).query b P = (F.interpret b).map (Prog.outputs · P) := by
  simp only [JsonFormat.query, JsonFormat.interpret, liftFormat, liftVariant, Option.map_map]
  rfl

theorem wireFormat_query_of_parse {b : Bytes} {doc : Doc} (hdec : parseWireBytes b = .ok doc)
    (P : Prog) : (liftFormat wireFormat).query b P = some (P.outputs (observe doc)) := by
  simp only [JsonFormat.query, liftFormat, liftVariant, hdec]
  rfl

theorem jqOnWireBytes_of_parse {b : Bytes} {doc : Doc} (hdec : parseWireBytes b = .ok doc)
    (P : Prog) (env : Jq.Env Doc) : jqOnWireBytes P b env = .ok (Jq.eval env P.toExpr doc) := by
  simp only [jqOnWireBytes, hdec]
  rfl

theorem jqOnWireBytes_of_query_ok {b : Bytes} {doc : Doc} (hdec : parseWireBytes b = .ok doc)
    (hsc : AllKeysScalarUnicode doc) {P : Prog} {vs : List Doc}
    (hq : (liftFormat wireFormat).query b P = some (.ok vs)) (env : Jq.Env Doc) :
    jqOnWireBytes P b env = .ok (Jq.Outcome.ok vs) := by
  rw [wireFormat_query_of_parse hdec, Option.some_inj] at hq
  rw [jqOnWireBytes_of_parse hdec, eval_toExpr_of_outputs_ok hsc env hq]

theorem wireFormat_query_eq_none_iff (b : Bytes) (P : Prog) (env : Jq.Env Doc) :
    (liftFormat wireFormat).query b P = none ↔ ∃ e, jqOnWireBytes P b env = .error e := by
  simp only [JsonFormat.query, liftFormat, jqOnWireBytes]
  cases parseWireBytes b <;> simp [Except.toOption, Except.map, Option.map]

end Silmaril.Proofs.Formats.JsonQuery.JqPathSupport
