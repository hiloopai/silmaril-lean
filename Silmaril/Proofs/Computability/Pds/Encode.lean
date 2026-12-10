module

public import Silmaril.Computability.Pds.Encode.Defs
public import Silmaril.Proofs.Computability.Pds.Cost
public import Silmaril.Computability.MeasuredFamily.Defs

public section

namespace Silmaril.Proofs.Computability.Pds.Encode

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Solver
open Silmaril.Computability.Pds.Cost
open Silmaril.Computability.Pds.Encode

universe u

variable {α : Type u}

/-! ## Numbers -/

theorem encNat_succ (n : Nat) : encNat (n + 1) = Tok.u :: encNat n := by
  simp [encNat, List.replicate_succ]

theorem encNat_zero : encNat 0 = [Tok.s] := by simp [encNat]

theorem length_encNat (n : Nat) : (encNat n).length = n + 1 := by
  simp [encNat]

theorem decNat_encNat (n : Nat) (rest : List Tok) :
    decNat (encNat n ++ rest) = some (n, rest) := by
  induction n with
  | zero => simp [encNat_zero, decNat]
  | succ n ih => rw [encNat_succ, List.cons_append, decNat, ih]; rfl

/-- **The parse determines the string**: a token list the number decoder accepts is the
encoding of the number it returns, followed by what it did not consume. -/
theorem decNat_sound : ∀ (ts : List Tok) (n : Nat) (rest : List Tok),
    decNat ts = some (n, rest) → ts = encNat n ++ rest := by
  intro ts
  induction ts with
  | nil => intro n rest h; simp [decNat] at h
  | cons t ts ih =>
    cases t with
    | u =>
      intro n rest h
      rw [decNat] at h
      cases hd : decNat ts with
      | none => rw [hd] at h; simp at h
      | some p =>
        rw [hd] at h
        simp only [Option.map_some] at h
        obtain ⟨hn, hrest⟩ := Prod.mk.injEq .. ▸ (Option.some.injEq _ _ ▸ h)
        subst hn
        subst hrest
        rw [ih p.1 p.2 hd, encNat_succ, List.cons_append]
    | s =>
      intro n rest h
      rw [decNat] at h
      obtain ⟨hn, hrest⟩ := Prod.mk.injEq .. ▸ (Option.some.injEq _ _ ▸ h)
      subst hn
      subst hrest
      rw [encNat_zero]
      rfl
    | l => intro n rest h; simp [decNat] at h
    | r => intro n rest h; simp [decNat] at h

/-! ## States -/

theorem length_encState (x : Nat ⊕ Nat) :
    (encState x).length = (match x with | Sum.inl i => i | Sum.inr j => j) + 2 := by
  cases x with
  | inl i => simp [encState, length_encNat]
  | inr j => simp [encState, length_encNat]

theorem decState_encState (x : Nat ⊕ Nat) (rest : List Tok) :
    decState (encState x ++ rest) = some (x, rest) := by
  cases x with
  | inl i => simp [encState, decState, decNat_encNat]
  | inr j => simp [encState, decState, decNat_encNat]

theorem decState_sound : ∀ (ts : List Tok) (x : Nat ⊕ Nat) (rest : List Tok),
    decState ts = some (x, rest) → ts = encState x ++ rest := by
  intro ts
  cases ts with
  | nil => intro x rest h; simp [decState] at h
  | cons t ts =>
    cases t with
    | u => intro x rest h; simp [decState] at h
    | s => intro x rest h; simp [decState] at h
    | l =>
      intro x rest h
      rw [decState] at h
      cases hd : decNat ts with
      | none => rw [hd] at h; simp at h
      | some p =>
        rw [hd] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hx, hrest⟩ := h
        subst hx
        subst hrest
        rw [decNat_sound ts p.1 p.2 hd]
        rfl
    | r =>
      intro x rest h
      rw [decState] at h
      cases hd : decNat ts with
      | none => rw [hd] at h; simp at h
      | some p =>
        rw [hd] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hx, hrest⟩ := h
        subst hx
        subst hrest
        rw [decNat_sound ts p.1 p.2 hd]
        rfl

/-! ## Lists -/

theorem length_encListWith (f : α → List Tok) (l : List α) :
    (encListWith f l).length = l.length + 1 + (l.map fun a => (f a).length).sum := by
  rw [encListWith, List.length_append, length_encNat, List.length_flatMap]

theorem decCount_enc {f : α → List Tok} {d : List Tok → Option (α × List Tok)}
    (hd : ∀ (a : α) (rest : List Tok), d (f a ++ rest) = some (a, rest)) :
    ∀ (l : List α) (rest : List Tok),
      decCount d l.length (l.flatMap f ++ rest) = some (l, rest) := by
  intro l
  induction l with
  | nil => intro rest; simp [decCount]
  | cons a l ih =>
    intro rest
    rw [List.length_cons, List.flatMap_cons, List.append_assoc]
    simp only [decCount, hd, ih]

theorem decListWith_enc {f : α → List Tok} {d : List Tok → Option (α × List Tok)}
    (hd : ∀ (a : α) (rest : List Tok), d (f a ++ rest) = some (a, rest)) (l : List α)
    (rest : List Tok) : decListWith d (encListWith f l ++ rest) = some (l, rest) := by
  rw [encListWith, List.append_assoc]
  simp only [decListWith, decNat_encNat]
  exact decCount_enc hd l rest

theorem decCount_sound {f : α → List Tok} {d : List Tok → Option (α × List Tok)}
    (hd : ∀ (ts : List Tok) (a : α) (rest : List Tok),
      d ts = some (a, rest) → ts = f a ++ rest) :
    ∀ (n : Nat) (ts : List Tok) (l : List α) (rest : List Tok),
      decCount d n ts = some (l, rest) → ts = l.flatMap f ++ rest ∧ l.length = n := by
  intro n
  induction n with
  | zero =>
    intro ts l rest h
    simp only [decCount, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hl, hrest⟩ := h
    subst hl
    subst hrest
    exact ⟨by simp, rfl⟩
  | succ n ih =>
    intro ts l rest h
    simp only [decCount] at h
    cases hd1 : d ts with
    | none => simp [hd1] at h
    | some p =>
      simp only [hd1] at h
      cases hd2 : decCount d n p.2 with
      | none => simp [hd2] at h
      | some p2 =>
        simp only [hd2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hl, hrest⟩ := h
        subst hl
        subst hrest
        obtain ⟨hts2, hlen⟩ := ih p.2 p2.1 p2.2 hd2
        refine ⟨?_, by simp [hlen]⟩
        rw [hd ts p.1 p.2 hd1, hts2, List.flatMap_cons, List.append_assoc]

theorem decListWith_sound {f : α → List Tok} {d : List Tok → Option (α × List Tok)}
    (hd : ∀ (ts : List Tok) (a : α) (rest : List Tok),
      d ts = some (a, rest) → ts = f a ++ rest) (ts : List Tok) (l : List α)
    (rest : List Tok) (h : decListWith d ts = some (l, rest)) :
    ts = encListWith f l ++ rest := by
  simp only [decListWith] at h
  cases hn : decNat ts with
  | none => simp [hn] at h
  | some p =>
    simp only [hn] at h
    obtain ⟨hts, hlen⟩ := decCount_sound hd p.1 p.2 l rest h
    rw [decNat_sound ts p.1 p.2 hn, hts, encListWith, hlen, List.append_assoc]

/-! ## The components -/

theorem decTarget_encTarget (tg : Target Nat Nat) (rest : List Tok) :
    decTarget (encTarget tg ++ rest) = some (tg, rest) := by
  rw [encTarget, List.append_assoc]
  simp only [decTarget, decNat_encNat, decListWith_enc decNat_encNat]

theorem decTarget_sound (ts : List Tok) (tg : Target Nat Nat) (rest : List Tok)
    (h : decTarget ts = some (tg, rest)) : ts = encTarget tg ++ rest := by
  simp only [decTarget] at h
  cases h1 : decNat ts with
  | none => simp [h1] at h
  | some p =>
    simp only [h1] at h
    cases h2 : decListWith decNat p.2 with
    | none => simp [h2] at h
    | some p2 =>
      simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨htg, hrest⟩ := h
      subst hrest
      rw [decNat_sound ts p.1 p.2 h1, decListWith_sound decNat_sound p.2 p2.1 p2.2 h2,
        ← htg, encTarget, List.append_assoc]

theorem decRule_encRule (r : Rule Nat Nat) (rest : List Tok) :
    decRule (encRule r ++ rest) = some (r, rest) := by
  rw [encRule, List.append_assoc, List.append_assoc]
  simp only [decRule, decNat_encNat, decListWith_enc decTarget_encTarget]

theorem decRule_sound (ts : List Tok) (r : Rule Nat Nat) (rest : List Tok)
    (h : decRule ts = some (r, rest)) : ts = encRule r ++ rest := by
  simp only [decRule] at h
  cases h1 : decNat ts with
  | none => simp [h1] at h
  | some p1 =>
    simp only [h1] at h
    cases h2 : decNat p1.2 with
    | none => simp [h2] at h
    | some p2 =>
      simp only [h2] at h
      cases h3 : decListWith decTarget p2.2 with
      | none => simp [h3] at h
      | some p3 =>
        simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hr, hrest⟩ := h
        subst hrest
        rw [decNat_sound ts p1.1 p1.2 h1, decNat_sound p1.2 p2.1 p2.2 h2,
          decListWith_sound decTarget_sound p2.2 p3.1 p3.2 h3, ← hr, encRule,
          List.append_assoc, List.append_assoc]

theorem decEdge_encEdge (e : Edge (Nat ⊕ Nat) Nat) (rest : List Tok) :
    decEdge (encEdge e ++ rest) = some (e, rest) := by
  rw [encEdge, List.append_assoc, List.append_assoc]
  simp only [decEdge, decState_encState, decNat_encNat, decListWith_enc decState_encState]

theorem decEdge_sound (ts : List Tok) (e : Edge (Nat ⊕ Nat) Nat) (rest : List Tok)
    (h : decEdge ts = some (e, rest)) : ts = encEdge e ++ rest := by
  simp only [decEdge] at h
  cases h1 : decState ts with
  | none => simp [h1] at h
  | some p1 =>
    simp only [h1] at h
    cases h2 : decNat p1.2 with
    | none => simp [h2] at h
    | some p2 =>
      simp only [h2] at h
      cases h3 : decListWith decState p2.2 with
      | none => simp [h3] at h
      | some p3 =>
        simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨he, hrest⟩ := h
        subst hrest
        rw [decState_sound ts p1.1 p1.2 h1, decNat_sound p1.2 p2.1 p2.2 h2,
          decListWith_sound decState_sound p2.2 p3.1 p3.2 h3, ← he, encEdge,
          List.append_assoc, List.append_assoc]

/-! ## The query -/

/-- **Roundtrip.** -/
theorem decQuery_encQuery (q : Query) : decQuery (encQuery q) = some q := by
  rw [encQuery]
  rw [show encListWith encState q.states ++ encListWith encNat q.letters ++
      encListWith encRule q.rules ++ encListWith encEdge q.edges ++
      encListWith encState q.final ++ encState q.queryState ++ encListWith encNat q.stack
      = encListWith encState q.states ++ (encListWith encNat q.letters ++
        (encListWith encRule q.rules ++ (encListWith encEdge q.edges ++
          (encListWith encState q.final ++ (encState q.queryState ++
            (encListWith encNat q.stack ++ ([] : List Tok)))))))
      from by simp]
  simp only [decQuery, decListWith_enc decState_encState, decListWith_enc decNat_encNat,
    decListWith_enc decRule_encRule, decListWith_enc decEdge_encEdge, decState_encState,
    ite_true]

/-- **The parse determines the string**: a token list the query decoder accepts is exactly
the encoding of the query it returns. So the format is unambiguous, the encoder is
injective, and the length of an accepted string is the encoded length of its query. -/
theorem decQuery_sound (ts : List Tok) (q : Query) (h : decQuery ts = some q) :
    ts = encQuery q := by
  simp only [decQuery] at h
  cases h1 : decListWith decState ts with
  | none => simp [h1] at h
  | some p1 =>
    simp only [h1] at h
    cases h2 : decListWith decNat p1.2 with
    | none => simp [h2] at h
    | some p2 =>
      simp only [h2] at h
      cases h3 : decListWith decRule p2.2 with
      | none => simp [h3] at h
      | some p3 =>
        simp only [h3] at h
        cases h4 : decListWith decEdge p3.2 with
        | none => simp [h4] at h
        | some p4 =>
          simp only [h4] at h
          cases h5 : decListWith decState p4.2 with
          | none => simp [h5] at h
          | some p5 =>
            simp only [h5] at h
            cases h6 : decState p5.2 with
            | none => simp [h6] at h
            | some p6 =>
              simp only [h6] at h
              cases h7 : decListWith decNat p6.2 with
              | none => simp [h7] at h
              | some p7 =>
                simp only [h7] at h
                by_cases hnil : p7.2 = []
                · simp only [hnil, ite_true, Option.some.injEq] at h
                  rw [decListWith_sound decState_sound ts p1.1 p1.2 h1,
                    decListWith_sound decNat_sound p1.2 p2.1 p2.2 h2,
                    decListWith_sound decRule_sound p2.2 p3.1 p3.2 h3,
                    decListWith_sound decEdge_sound p3.2 p4.1 p4.2 h4,
                    decListWith_sound decState_sound p4.2 p5.1 p5.2 h5,
                    decState_sound p5.2 p6.1 p6.2 h6,
                    decListWith_sound decNat_sound p6.2 p7.1 p7.2 h7, hnil, ← h, encQuery]
                  simp
                · simp only [hnil, ite_false] at h
                  simp at h

/-- The encoder is injective. -/
theorem encQuery_injective {q q' : Query} (h : encQuery q = encQuery q') : q = q' := by
  have h1 : decQuery (encQuery q) = some q := decQuery_encQuery q
  rw [h, decQuery_encQuery q'] at h1
  exact (Option.some.injEq _ _ ▸ h1).symm

/-! ## Every size parameter is bounded by the encoded length

This is what the unary encoding buys. Each index and each list length costs at least one
token, so no short string can ask for many states, and the whole `size` parameter of
[the charged model](../../../Computability/Pds/Cost/Defs.lean) is below the encoded
length. -/

section Sizes

theorem sum_map_le_sum_map {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [List.map_cons, List.sum_cons]
    omega

theorem length_le_length_encListWith (f : α → List Tok) (l : List α) :
    l.length ≤ (encListWith f l).length := by
  rw [length_encListWith]
  omega

theorem length_encTarget_ge (tg : Target Nat Nat) :
    1 + tg.push.length ≤ (encTarget tg).length := by
  rw [encTarget, List.length_append, length_encNat, length_encListWith]
  omega

theorem ruleSize_le_length_encRule (r : Rule Nat Nat) :
    ruleSize r ≤ (encRule r).length := by
  have hsum : (r.targets.map fun tg => 1 + tg.push.length).sum
      ≤ (r.targets.map fun tg => (encTarget tg).length).sum :=
    sum_map_le_sum_map fun tg _ => length_encTarget_ge tg
  rw [ruleSize, encRule, List.length_append, List.length_append, length_encNat,
    length_encNat, length_encListWith]
  omega

theorem systemSize_le_length (s : System Nat Nat) :
    systemSize s ≤ (encListWith encRule s.rules).length := by
  have hsum : (s.rules.map ruleSize).sum
      ≤ (s.rules.map fun r => (encRule r).length).sum :=
    sum_map_le_sum_map fun r _ => ruleSize_le_length_encRule r
  rw [systemSize, length_encListWith]
  omega

theorem length_encEdge_ge (e : Edge (Nat ⊕ Nat) Nat) :
    1 + e.targets.length ≤ (encEdge e).length := by
  rw [encEdge, List.length_append, List.length_append, length_encListWith]
  have := length_encState e.source
  omega

theorem automatonSize_le_length (A : Automaton (Nat ⊕ Nat) Nat) :
    automatonSize A
      ≤ (encListWith encEdge A.edges).length + (encListWith encState A.final).length := by
  have hsum : (A.edges.map fun e => 1 + e.targets.length).sum
      ≤ (A.edges.map fun e => (encEdge e).length).sum :=
    sum_map_le_sum_map fun e _ => length_encEdge_ge e
  have hfinal : A.final.length ≤ (encListWith encState A.final).length :=
    length_le_length_encListWith encState A.final
  rw [automatonSize, length_encListWith]
  omega

/-- **The size parameter is below the encoded length.** -/
theorem size_le_length (q : Query) : q.size ≤ (encQuery q).length := by
  have h1 : q.states.length ≤ (encListWith encState q.states).length :=
    length_le_length_encListWith encState q.states
  have h2 : q.letters.length ≤ (encListWith encNat q.letters).length :=
    length_le_length_encListWith encNat q.letters
  have h3 : systemSize q.system ≤ (encListWith encRule q.rules).length :=
    systemSize_le_length q.system
  have h4 : automatonSize q.automaton
      ≤ (encListWith encEdge q.edges).length + (encListWith encState q.final).length :=
    automatonSize_le_length q.automaton
  have h5 : q.stack.length ≤ (encListWith encNat q.stack).length :=
    length_le_length_encListWith encNat q.stack
  rw [Query.size, Cost.size, encQuery]
  simp only [List.length_append]
  omega

theorem states_length_le_length (q : Query) : q.states.length ≤ (encQuery q).length := by
  have := size_le_length q
  rw [Query.size, Cost.size] at this
  omega

theorem letters_length_le_length (q : Query) : q.letters.length ≤ (encQuery q).length := by
  have := size_le_length q
  rw [Query.size, Cost.size] at this
  omega

theorem letters_length_le_size (q : Query) :
    q.letters.length ≤ Cost.size q.states q.letters q.system q.automaton q.stack := by
  rw [Cost.size]
  omega

end Sizes

/-! ## Well-formedness gives the solver's hypotheses -/

section WellFormed

theorem wellFormed_parts {q : Query} (h : q.wellFormed = true) :
    q.edges.Nodup ∧
      (∀ e ∈ q.edges, (e.source ∈ q.states ∧ e.letter ∈ q.letters) ∧
        e.targets = canon q.states e.targets) ∧
      (∀ r ∈ q.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ q.states ∧ r.pop ∈ q.letters) := by
  rw [Query.wellFormed, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hnodup, hedges⟩, hrules⟩ := h
  refine ⟨by simpa using hnodup, ?_, ?_⟩
  · intro e he
    have hb := List.all_eq_true.1 hedges e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hb
  · intro r hr
    have hb := List.all_eq_true.1 hrules r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hb

theorem wellFormed_nodup {q : Query} (h : q.wellFormed = true) :
    q.automaton.edges.Nodup := (wellFormed_parts h).1

theorem wellFormed_cand {q : Query} (h : q.wellFormed = true) :
    ∀ e ∈ q.automaton.edges, e ∈ candidateEdges q.states q.letters := by
  intro e he
  obtain ⟨⟨hsrc, hlet⟩, hcanon⟩ := (wellFormed_parts h).2.1 e he
  refine Saturation.mem_candidateEdges hsrc hlet ?_
  rw [hcanon]
  exact Saturation.canon_sublist

theorem wellFormed_source {q : Query} (h : q.wellFormed = true) :
    ∀ r ∈ q.system.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ q.states :=
  fun r hr => ((wellFormed_parts h).2.2 r hr).1

theorem wellFormed_pop {q : Query} (h : q.wellFormed = true) :
    ∀ r ∈ q.system.rules, r.pop ∈ q.letters :=
  fun r hr => ((wellFormed_parts h).2.2 r hr).2

end WellFormed

/-! ## Behaviour on invalid strings -/

theorem decideEncodedWith_eq_false_of_none {cmp : Nat} {ts : List Tok}
    (h : decQuery ts = none) : decideEncodedWith cmp ts = false := by
  rw [decideEncodedWith, h]

theorem decideEncodedWith_eq_false_of_not_wellFormed {cmp : Nat} {ts : List Tok} {q : Query}
    (h : decQuery ts = some q) (hwf : q.wellFormed = false) :
    decideEncodedWith cmp ts = false := by
  rw [decideEncodedWith, h]
  simp only [hwf, Bool.false_eq_true, ite_false]

theorem encodedCharge_eq_zero_of_none {cmp : Nat} {ts : List Tok}
    (h : decQuery ts = none) : encodedCharge cmp ts = 0 := by
  rw [encodedCharge, h]

/-- On a well-formed encoding the answer is the fast solver's own decision: the tabulated
acceptance check on the automaton the early-stop loop returns. -/
theorem decideEncodedWith_encQuery {cmp : Nat} {q : Query} (hwf : q.wellFormed = true) :
    decideEncodedWith cmp (encQuery q)
      = acceptsCheckDp q.states (saturateFix q.states q.system q.automaton q.fuel)
          q.queryState q.stack := by
  rw [decideEncodedWith, decQuery_encQuery]
  simp only [hwf, ite_true, decideQuery]
  exact Cost.solveAndCheckC_value cmp q.states q.system q.automaton q.fuel q.queryState
    q.stack

/-! ## The charge, in the encoded length -/

section Charge

theorem pow_mono_two {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem self_le_two_pow (n : Nat) : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self)

/-- The fuel the solver is run at is at most `2 ^ (3n)` for `n` the encoded length: it is
`|states| · |letters| · 2 ^ |states| + 1`, and each factor is at most `2 ^ n`. -/
theorem fuel_le {q : Query} {n : Nat} (hs : q.states.length ≤ n)
    (hl : q.letters.length ≤ n) : q.fuel ≤ 2 ^ (3 * n) + 1 := by
  have h1 : q.states.length ≤ 2 ^ n := le_trans hs (self_le_two_pow n)
  have h2 : q.letters.length ≤ 2 ^ n := le_trans hl (self_le_two_pow n)
  have h3 : (2 : Nat) ^ q.states.length ≤ 2 ^ n := pow_mono_two hs
  have h4 : q.states.length * (q.letters.length * 2 ^ q.states.length)
      ≤ 2 ^ n * (2 ^ n * 2 ^ n) := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
  have h5 : (2 : Nat) ^ n * (2 ^ n * 2 ^ n) = 2 ^ (3 * n) := by
    rw [show 3 * n = n + (n + n) by omega, Nat.pow_add, Nat.pow_add]
  rw [Query.fuel, Solver.fixFuel]
  omega

/-- **The charge of the solver core on a decoded query, in the encoded length.** -/
theorem decideQuery_cost_le (cmp : Nat) (q : Query) (hwf : q.wellFormed = true) :
    (decideQuery cmp q).cost
      ≤ 2 ^ (188 * (encQuery q).length + 188) * (cmp + 1) := by
  set n := (encQuery q).length with hn
  have hsize : q.size ≤ n := size_le_length q
  have hs : q.states.length ≤ n := states_length_le_length q
  have hl : q.letters.length ≤ n := letters_length_le_length q
  have hfuel : q.fuel ≤ 2 ^ (3 * n) + 1 := fuel_le hs hl
  -- the proved bound of the charged model, at this query
  have hbase : (decideQuery cmp q).cost
      ≤ (q.size + q.fuel + 2) ^ 47 * 2 ^ (47 * (q.states.length + 1)) * (cmp + 1) :=
    Cost.solveAndCheckC_cost_single_exponential cmp (letters_length_le_size q)
      (wellFormed_source hwf) (wellFormed_pop hwf) (wellFormed_nodup hwf)
      (wellFormed_cand hwf) q.queryState
  -- collapse the polynomial and the fuel into one exponential
  have hbig : q.size + q.fuel + 2 ≤ 2 ^ (3 * n + 3) := by
    have h0 : 1 ≤ (2 : Nat) ^ (3 * n) := Nat.one_le_two_pow
    have h1 : n ≤ 2 ^ (3 * n) := le_trans (self_le_two_pow n) (pow_mono_two (by omega))
    have h2 : (2 : Nat) ^ (3 * n + 3) = 2 ^ (3 * n) * 8 := by rw [Nat.pow_add]
    omega
  have hpoly : (q.size + q.fuel + 2) ^ 47 ≤ 2 ^ (141 * n + 141) := by
    calc (q.size + q.fuel + 2) ^ 47 ≤ (2 ^ (3 * n + 3)) ^ 47 := Nat.pow_le_pow_left hbig 47
      _ = 2 ^ (141 * n + 141) := by rw [← Nat.pow_mul]; congr 1; omega
  have hstates : (2 : Nat) ^ (47 * (q.states.length + 1)) ≤ 2 ^ (47 * n + 47) :=
    pow_mono_two (by omega)
  refine le_trans hbase (Nat.mul_le_mul_right _ ?_)
  calc (q.size + q.fuel + 2) ^ 47 * 2 ^ (47 * (q.states.length + 1))
      ≤ 2 ^ (141 * n + 141) * 2 ^ (47 * n + 47) := Nat.mul_le_mul hpoly hstates
    _ = 2 ^ (188 * n + 188) := by rw [← Nat.pow_add]; congr 1; omega

/-- **The charge of the whole decision, for every input string.** A string that does not
decode, or decodes to a query failing the structural checks, costs nothing: the solver is
not run. -/
theorem encodedCharge_le (cmp : Nat) (ts : List Tok) :
    encodedCharge cmp ts ≤ 2 ^ (188 * ts.length + 188) * (cmp + 1) := by
  rw [encodedCharge]
  cases h : decQuery ts with
  | none => simp
  | some q =>
    by_cases hwf : q.wellFormed = true
    · simp only [hwf, ite_true]
      have hts : ts = encQuery q := decQuery_sound ts q h
      rw [hts]
      exact decideQuery_cost_le cmp q hwf
    · simp only [Bool.not_eq_true] at hwf
      simp only [hwf, Bool.false_eq_true, ite_false]
      exact Nat.zero_le _

/-- **With each index comparison charged its own unary length.** An index of the input is
written in unary, so it is at most the input length, and comparing two of them costs at most
that; charging `cmp := |ts|` keeps the bound single-exponential in the input length, with no
hypotheses at all. -/
theorem encodedCharge_indexCharge_le (ts : List Tok) :
    encodedCharge ts.length ts ≤ 2 ^ (189 * ts.length + 189) := by
  refine le_trans (encodedCharge_le ts.length ts) ?_
  have h1 : ts.length + 1 ≤ 2 ^ (ts.length + 1) := le_trans (by omega) (self_le_two_pow _)
  calc 2 ^ (188 * ts.length + 188) * (ts.length + 1)
      ≤ 2 ^ (188 * ts.length + 188) * 2 ^ (ts.length + 1) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (189 * ts.length + 189) := by rw [← Nat.pow_add]; congr 1; omega

end Charge

/-! ## The shape of the bound, against the repository's clock budgets

`Silmaril.Computability.PolynomialClock.exponentialBudget` is `2 ^ (c · (n + 1) ^ d)`, which
at the linear clock `⟨c, 1⟩` is exactly `2 ^ (c · n + c)` — the shape of the bounds above.
These two theorems record that, and **nothing more**: they are arithmetic, there is no
machine and no `Program` here, so they are not `Complexity.EXPTIME` statements. See the
survey in [the docs](../../../../docs/projects/computability/pds-encoded-input.md). -/

section ClockShape

open Silmaril.Computability

theorem chargeClock_exponentialBudget (n : Nat) :
    PolynomialClock.exponentialBudget chargeClock n = 2 ^ (188 * n + 188) := by
  rw [PolynomialClock.exponentialBudget, PolynomialClock.budget]
  simp only [chargeClock, Nat.pow_one]
  congr 1

theorem indexChargeClock_exponentialBudget (n : Nat) :
    PolynomialClock.exponentialBudget indexChargeClock n = 2 ^ (189 * n + 189) := by
  rw [PolynomialClock.exponentialBudget, PolynomialClock.budget]
  simp only [indexChargeClock, Nat.pow_one]
  congr 1

/-- **The charge bound has the shape of an exponential clock budget.** This is the arithmetic
identity only: no `Program`, no `HasTimeDecider`, no complexity class. -/
theorem encodedCharge_le_exponentialBudget (cmp : Nat) (ts : List Tok) :
    encodedCharge cmp ts
      ≤ PolynomialClock.exponentialBudget chargeClock ts.length * (cmp + 1) := by
  rw [chargeClock_exponentialBudget]
  exact encodedCharge_le cmp ts

theorem encodedCharge_indexCharge_le_exponentialBudget (ts : List Tok) :
    encodedCharge ts.length ts
      ≤ PolynomialClock.exponentialBudget indexChargeClock ts.length := by
  rw [indexChargeClock_exponentialBudget]
  exact encodedCharge_indexCharge_le ts

end ClockShape

/-! ## The front end, as far as it goes

For a fixed machine the compiled instance's **state count** is linear in the word length.
The syntax size of the compiled *system* is the outstanding front-end lemma; and in either
case the *time* to compile is not charged anywhere. -/

section FrontEnd

open Silmaril.Computability.Pushdown
open Silmaril.Computability.Pds.Bridge

variable {Q T Γ : Type}

/-- **The solver's state count is linear in the word length**, for a fixed machine: one
auxiliary state and one root per control state per position. -/
theorem length_solverStates (m : Alternating.Machine Q T Γ) (w : List T) :
    (solverStates m w).length = 1 + m.controlStates.length * (w.length + 1) := by
  rw [solverStates, List.length_cons, List.length_flatMap]
  simp only [List.length_map, List.length_range]
  rw [Saturation.sum_map_const]
  omega

end FrontEnd

end Silmaril.Proofs.Computability.Pds.Encode
