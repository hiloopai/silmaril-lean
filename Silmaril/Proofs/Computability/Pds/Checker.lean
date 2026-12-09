module

public import Silmaril.Computability.Pds.Checker.Defs
public import Silmaril.Proofs.Computability.Pds.Encode

public section

namespace Silmaril.Proofs.Computability.Pds.Checker

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Solver
open Silmaril.Computability.Pds.Cost
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Checker

universe u

variable {α : Type u}

/-! ## Erasure of the charged decoders

Each charged decoder's value is the uncharged decoder of
[`Encode`](../../../Computability/Pds/Encode/Defs.lean). -/

theorem decNatC_value (ts : List Tok) : (decNatC ts).value = decNat ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [decNatC, decNat, ih]

theorem decStateC_value (ts : List Tok) : (decStateC ts).value = decState ts := by
  cases ts with
  | nil => rfl
  | cons t ts => cases t <;> simp [decStateC, decState, decNatC_value]

theorem decCountC_value {d : List Tok → Charged (Option (α × List Tok))}
    {dv : List Tok → Option (α × List Tok)} (h : ∀ ts, (d ts).value = dv ts) :
    ∀ (n : Nat) (ts : List Tok), (decCountC d n ts).value = decCount dv n ts := by
  intro n
  induction n with
  | zero => intro ts; rfl
  | succ n ih =>
    intro ts
    rw [decCountC, decCount]
    simp only [h ts]
    cases hv : dv ts with
    | none => simp 
    | some p =>
      simp only 
      rw [show (decCountC d n p.2).value = decCount dv n p.2 from ih p.2]
      cases hw : decCount dv n p.2 with
      | none => simp 
      | some p2 => simp 

theorem decListWithC_value {d : List Tok → Charged (Option (α × List Tok))}
    {dv : List Tok → Option (α × List Tok)} (h : ∀ ts, (d ts).value = dv ts)
    (ts : List Tok) : (decListWithC d ts).value = decListWith dv ts := by
  rw [decListWithC, decListWith]
  simp only [decNatC_value]
  cases hv : decNat ts with
  | none => simp 
  | some p => simp [decCountC_value h]

theorem decTargetC_value (ts : List Tok) : (decTargetC ts).value = decTarget ts := by
  rw [decTargetC, decTarget]
  simp only [decNatC_value]
  cases hv : decNat ts with
  | none => simp 
  | some p =>
    simp only [decListWithC_value decNatC_value]
    cases hw : decListWith decNat p.2 with
    | none => simp 
    | some p2 => simp 

theorem decRuleC_value (ts : List Tok) : (decRuleC ts).value = decRule ts := by
  rw [decRuleC, decRule]
  simp only [decNatC_value]
  cases h1 : decNat ts with
  | none => simp 
  | some p1 =>
    simp only 
    cases h2 : decNat p1.2 with
    | none => simp 
    | some p2 =>
      simp only [decListWithC_value decTargetC_value]
      cases h3 : decListWith decTarget p2.2 with
      | none => simp 
      | some p3 => simp 

theorem decEdgeC_value (ts : List Tok) : (decEdgeC ts).value = decEdge ts := by
  rw [decEdgeC, decEdge]
  simp only [decStateC_value, decNatC_value]
  cases h1 : decState ts with
  | none => simp 
  | some p1 =>
    simp only 
    cases h2 : decNat p1.2 with
    | none => simp 
    | some p2 =>
      simp only [decListWithC_value decStateC_value]
      cases h3 : decListWith decState p2.2 with
      | none => simp 
      | some p3 => simp 

/-- **The charged decoder decodes.** -/
theorem decQueryC_value (ts : List Tok) : (decQueryC ts).value = decQuery ts := by
  rw [decQueryC, decQuery]
  simp only [decListWithC_value decStateC_value]
  cases h1 : decListWith decState ts with
  | none => simp 
  | some p1 =>
    simp only [decListWithC_value decNatC_value]
    cases h2 : decListWith decNat p1.2 with
    | none => simp 
    | some p2 =>
      simp only [decListWithC_value decRuleC_value]
      cases h3 : decListWith decRule p2.2 with
      | none => simp 
      | some p3 =>
        simp only [decListWithC_value decEdgeC_value]
        cases h4 : decListWith decEdge p3.2 with
        | none => simp 
        | some p4 =>
          simp only [decStateC_value]
          cases h5 : decListWith decState p4.2 with
          | none => simp 
          | some p5 =>
            simp only 
            cases h6 : decState p5.2 with
            | none => simp 
            | some p6 =>
              simp only 
              cases h7 : decListWith decNat p6.2 with
              | none => simp 
              | some p7 =>
                by_cases hnil : p7.2 = []
                · simp [hnil]
                · simp [hnil]

/-! ## Arithmetic for the decoder bounds

Every decoder bound is a power of `|ts| + 2`: a polynomial in the token length. -/

section Arith

variable {b x y z t k l : Nat}

theorem one_le_pow' (hb : 2 ≤ b) : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)

theorem pow_le_pow_exp (hb : 2 ≤ b) (h : k ≤ l) : b ^ k ≤ b ^ l :=
  Nat.pow_le_pow_right (by omega) h

theorem pow_norm {b x k l : Nat} (h : x ≤ b ^ k) (he : k = l) : x ≤ b ^ l := he ▸ h

theorem add_le_pow2 (hb : 2 ≤ b) (hx : x ≤ b ^ k) (hy : y ≤ b ^ k) : x + y ≤ b ^ (k + 1) := by
  have h : b ^ (k + 1) = b ^ k * b := by rw [Nat.pow_succ]
  have h2 : 2 * b ^ k ≤ b * b ^ k := Nat.mul_le_mul_right _ hb
  rw [h, Nat.mul_comm]
  omega

theorem add_le_pow4 (hb : 2 ≤ b) (hx : x ≤ b ^ k) (hy : y ≤ b ^ k) (hz : z ≤ b ^ k)
    (ht : t ≤ b ^ k) : x + y + z + t ≤ b ^ (k + 2) := by
  have h1 : x + y ≤ b ^ (k + 1) := add_le_pow2 hb hx hy
  have h2 : z + t ≤ b ^ (k + 1) := add_le_pow2 hb hz ht
  have h3 : x + y + (z + t) ≤ b ^ (k + 2) := add_le_pow2 hb h1 h2
  omega

theorem add_le_pow3 (hb : 2 ≤ b) (hx : x ≤ b ^ k) (hy : y ≤ b ^ k) (hz : z ≤ b ^ k) :
    x + y + z ≤ b ^ (k + 2) := by
  have h := add_le_pow4 hb hx hy hz (one_le_pow' hb (k := k))
  omega

end Arith

/-! ## What a decoder consumes

A unary length field is itself unary, so the count it yields is below the input length; and
every decoder's remainder is a suffix of its input. Together these keep a list loop from
running longer than the string — which is what makes the bounds polynomial on malformed
input, truncated prefixes and overshooting length fields alike. -/

section Consumes

theorem decNat_rest_le {ts : List Tok} {n : Nat} {rest : List Tok}
    (h : decNat ts = some (n, rest)) : rest.length ≤ ts.length ∧ n ≤ ts.length := by
  have hs := Encode.decNat_sound ts n rest h
  have hlen : ts.length = n + 1 + rest.length := by
    rw [hs, List.length_append, Encode.length_encNat]
  omega

theorem decState_rest_le {ts : List Tok} {x : Nat ⊕ Nat} {rest : List Tok}
    (h : decState ts = some (x, rest)) : rest.length ≤ ts.length := by
  have hs := Encode.decState_sound ts x rest h
  have hlen : ts.length = (encState x).length + rest.length := by
    rw [hs, List.length_append]
  omega

theorem decListWith_rest_le {f : α → List Tok} {d : List Tok → Option (α × List Tok)}
    (hd : ∀ (ts : List Tok) (a : α) (rest : List Tok), d ts = some (a, rest) →
      ts = f a ++ rest)
    {ts : List Tok} {l : List α} {rest : List Tok} (h : decListWith d ts = some (l, rest)) :
    rest.length ≤ ts.length := by
  have hs := Encode.decListWith_sound hd ts l rest h
  have hlen : ts.length = (encListWith f l).length + rest.length := by
    rw [hs, List.length_append]
  omega

theorem decTarget_rest_le {ts : List Tok} {tg : Target Nat Nat} {rest : List Tok}
    (h : decTarget ts = some (tg, rest)) : rest.length ≤ ts.length := by
  have hs := Encode.decTarget_sound ts tg rest h
  have hlen : ts.length = (encTarget tg).length + rest.length := by
    rw [hs, List.length_append]
  omega

theorem decRule_rest_le {ts : List Tok} {r : Rule Nat Nat} {rest : List Tok}
    (h : decRule ts = some (r, rest)) : rest.length ≤ ts.length := by
  have hs := Encode.decRule_sound ts r rest h
  have hlen : ts.length = (encRule r).length + rest.length := by
    rw [hs, List.length_append]
  omega

theorem decEdge_rest_le {ts : List Tok} {e : Edge (Nat ⊕ Nat) Nat} {rest : List Tok}
    (h : decEdge ts = some (e, rest)) : rest.length ≤ ts.length := by
  have hs := Encode.decEdge_sound ts e rest h
  have hlen : ts.length = (encEdge e).length + rest.length := by
    rw [hs, List.length_append]
  omega

end Consumes

/-! ## The charge of decoding

One unit per token examined, and polynomial in the token length for **every** input. -/

section DecodeCost

theorem decNatC_cost_le (ts : List Tok) : (decNatC ts).cost ≤ ts.length + 1 := by
  induction ts with
  | nil => simp [decNatC]
  | cons t ts ih =>
    cases t <;> simp only [decNatC, List.length_cons] <;> omega

theorem decNatC_cost (ts : List Tok) : (decNatC ts).cost ≤ (ts.length + 2) ^ 1 := by
  rw [Nat.pow_one]
  have := decNatC_cost_le ts
  omega

theorem decStateC_cost (ts : List Tok) : (decStateC ts).cost ≤ (ts.length + 2) ^ 1 := by
  rw [Nat.pow_one]
  cases ts with
  | nil => simp [decStateC]
  | cons t ts =>
    cases t <;> simp only [decStateC, List.length_cons] <;>
      first
        | omega
        | (have := decNatC_cost_le ts; omega)

/-- The generic count loop: at most `n + 1` steps, each bounded by the element decoder's
bound at the original length. -/
theorem decCountC_cost {d : List Tok → Charged (Option (α × List Tok))} {k : Nat}
    (hd : ∀ ts : List Tok, (d ts).cost ≤ (ts.length + 2) ^ k)
    (hrest : ∀ (ts : List Tok) (a : α) (rest : List Tok),
      (d ts).value = some (a, rest) → rest.length ≤ ts.length) :
    ∀ (n : Nat) (ts : List Tok),
      (decCountC d n ts).cost ≤ (n + 1) * ((ts.length + 2) ^ k + 1) := by
  intro n
  induction n with
  | zero =>
    intro ts
    have h1 : 1 ≤ (ts.length + 2) ^ k := one_le_pow' (by omega)
    simp only [decCountC, Nat.zero_add, Nat.one_mul]
    omega
  | succ n ih =>
    intro ts
    have hA : (decCountC d (n + 1) ts).cost ≤
        (d ts).cost + (n + 1) * ((ts.length + 2) ^ k + 1) + 1 := by
      rw [decCountC]
      cases hv : (d ts).value with
      | none => simp only [hv]; omega
      | some p =>
        have hle : p.2.length ≤ ts.length := hrest ts p.1 p.2 hv
        have hmono : ((p.2.length + 2) : Nat) ^ k ≤ (ts.length + 2) ^ k :=
          Nat.pow_le_pow_left (by omega) k
        have hih : (decCountC d n p.2).cost ≤ (n + 1) * ((p.2.length + 2) ^ k + 1) := ih p.2
        have hih' : (decCountC d n p.2).cost ≤ (n + 1) * ((ts.length + 2) ^ k + 1) :=
          le_trans hih (Nat.mul_le_mul_left _ (by omega))
        simp only [hv]
        cases hw : (decCountC d n p.2).value with
        | none => simp only ; omega
        | some p2 => simp only ; omega
    have hstep := hd ts
    have hexp : (n + 1 + 1) * ((ts.length + 2) ^ k + 1)
        = (n + 1) * ((ts.length + 2) ^ k + 1) + ((ts.length + 2) ^ k + 1) := by
      rw [Nat.succ_mul]
    omega

/-- The list loop, with the count taken from a unary prefix: polynomial, three exponents
above the element decoder's. -/
theorem decListWithC_cost {d : List Tok → Charged (Option (α × List Tok))}
    {dv : List Tok → Option (α × List Tok)} {k : Nat}
    (_herase : ∀ ts, (d ts).value = dv ts)
    (hd : ∀ ts : List Tok, (d ts).cost ≤ (ts.length + 2) ^ k)
    (hrest : ∀ (ts : List Tok) (a : α) (rest : List Tok),
      (d ts).value = some (a, rest) → rest.length ≤ ts.length) (ts : List Tok) :
    (decListWithC d ts).cost ≤ (ts.length + 2) ^ (k + 3) := by
  have hb : 2 ≤ ts.length + 2 := by omega
  have hA : 1 ≤ (ts.length + 2) ^ k := one_le_pow' hb
  have hnat := decNatC_cost_le ts
  rw [decListWithC]
  simp only [decNatC_value]
  cases hv : decNat ts with
  | none =>
    simp only 
    refine le_trans ?_ (pow_le_pow_exp hb (show 1 ≤ k + 3 by omega))
    rw [Nat.pow_one]
    omega
  | some p =>
    obtain ⟨hrest', hcount⟩ := decNat_rest_le hv
    have hcnt : (decCountC d p.1 p.2).cost ≤ (p.1 + 1) * ((p.2.length + 2) ^ k + 1) :=
      decCountC_cost hd hrest p.1 p.2
    have hmono : ((p.2.length + 2) : Nat) ^ k ≤ (ts.length + 2) ^ k :=
      Nat.pow_le_pow_left (by omega) k
    have hcnt' : (decCountC d p.1 p.2).cost
        ≤ (ts.length + 1) * ((ts.length + 2) ^ k + 1) := by
      refine le_trans hcnt (Nat.mul_le_mul (by omega) (by omega))
    have hbig : (ts.length + 1) * ((ts.length + 2) ^ k + 1) + (ts.length + 1)
        ≤ (ts.length + 2) ^ (k + 3) := by
      have hstep1 : (ts.length + 2) ^ k + 1 ≤ (ts.length + 2) ^ (k + 1) := by
        have hp1 : (ts.length + 2) ^ (k + 1) = (ts.length + 2) ^ k * (ts.length + 2) := by
          rw [Nat.pow_succ]
        have hm1 : (ts.length + 2) ^ k * 2 ≤ (ts.length + 2) ^ k * (ts.length + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have hmul : (ts.length + 1) * ((ts.length + 2) ^ k + 1)
          ≤ (ts.length + 2) * (ts.length + 2) ^ (k + 1) :=
        Nat.mul_le_mul (by omega) hstep1
      have heq1 : (ts.length + 2) * (ts.length + 2) ^ (k + 1) = (ts.length + 2) ^ (k + 2) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]
      have hge : ts.length + 2 ≤ (ts.length + 2) ^ (k + 2) :=
        Nat.le_self_pow (by omega) _
      have hdouble : 2 * (ts.length + 2) ^ (k + 2)
          ≤ (ts.length + 2) * (ts.length + 2) ^ (k + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      have heq2 : (ts.length + 2) * (ts.length + 2) ^ (k + 2)
          = (ts.length + 2) ^ (k + 3) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]
      omega
    simp only 
    omega

/-! ### The concrete decoders' charges

Each is a fixed power of `|ts| + 2`, so decoding is polynomial in the token length on every
input. -/

theorem decNatC_rest : ∀ (ts : List Tok) (a : Nat) (rest : List Tok),
    (decNatC ts).value = some (a, rest) → rest.length ≤ ts.length := by
  intro ts a rest h
  rw [decNatC_value] at h
  exact (decNat_rest_le h).1

theorem decStateC_rest : ∀ (ts : List Tok) (a : Nat ⊕ Nat) (rest : List Tok),
    (decStateC ts).value = some (a, rest) → rest.length ≤ ts.length := by
  intro ts a rest h
  rw [decStateC_value] at h
  exact decState_rest_le h

theorem natListC_cost (ts : List Tok) :
    (decListWithC decNatC ts).cost ≤ (ts.length + 2) ^ 4 :=
  decListWithC_cost decNatC_value decNatC_cost decNatC_rest ts

theorem stateListC_cost (ts : List Tok) :
    (decListWithC decStateC ts).cost ≤ (ts.length + 2) ^ 4 :=
  decListWithC_cost decStateC_value decStateC_cost decStateC_rest ts

theorem decTargetC_cost (ts : List Tok) : (decTargetC ts).cost ≤ (ts.length + 2) ^ 5 := by
  have hb : 2 ≤ ts.length + 2 := by omega
  have h1 : (decNatC ts).cost ≤ (ts.length + 2) ^ 4 :=
    le_trans (decNatC_cost ts) (pow_le_pow_exp hb (by omega))
  rw [decTargetC]
  cases hv : (decNatC ts).value with
  | none => simp only [hv]; exact le_trans h1 (pow_le_pow_exp hb (by omega))
  | some p =>
    have hle : p.2.length ≤ ts.length := decNatC_rest ts p.1 p.2 hv
    have h2 : (decListWithC decNatC p.2).cost ≤ (ts.length + 2) ^ 4 :=
      le_trans (natListC_cost p.2) (Nat.pow_le_pow_left (by omega) 4)
    simp only [hv]
    cases hw : (decListWithC decNatC p.2).value with
    | none => simp only ; exact add_le_pow2 hb h1 h2
    | some p2 => simp only ; exact add_le_pow2 hb h1 h2

theorem decTargetC_rest : ∀ (ts : List Tok) (a : Target Nat Nat) (rest : List Tok),
    (decTargetC ts).value = some (a, rest) → rest.length ≤ ts.length := by
  intro ts a rest h
  rw [decTargetC_value] at h
  exact decTarget_rest_le h

theorem targetListC_cost (ts : List Tok) :
    (decListWithC decTargetC ts).cost ≤ (ts.length + 2) ^ 8 :=
  decListWithC_cost decTargetC_value decTargetC_cost decTargetC_rest ts

theorem decRuleC_cost (ts : List Tok) : (decRuleC ts).cost ≤ (ts.length + 2) ^ 10 := by
  have hb : 2 ≤ ts.length + 2 := by omega
  have h1 : (decNatC ts).cost ≤ (ts.length + 2) ^ 8 :=
    le_trans (decNatC_cost ts) (pow_le_pow_exp hb (by omega))
  rw [decRuleC]
  cases hv : (decNatC ts).value with
  | none => simp only [hv]; exact le_trans h1 (pow_le_pow_exp hb (by omega))
  | some p1 =>
    have hle1 : p1.2.length ≤ ts.length := decNatC_rest ts p1.1 p1.2 hv
    have h2 : (decNatC p1.2).cost ≤ (ts.length + 2) ^ 8 :=
      le_trans (le_trans (decNatC_cost p1.2) (Nat.pow_le_pow_left (by omega) 1))
        (pow_le_pow_exp hb (by omega))
    simp only [hv]
    cases hw : (decNatC p1.2).value with
    | none =>
      exact le_trans (add_le_pow2 hb h1 h2) (pow_le_pow_exp hb (show (9:Nat) ≤ 10 by omega))
    | some p2 =>
      have hle2 : p2.2.length ≤ ts.length :=
        le_trans (decNatC_rest p1.2 p2.1 p2.2 hw) hle1
      have h3 : (decListWithC decTargetC p2.2).cost ≤ (ts.length + 2) ^ 8 :=
        le_trans (targetListC_cost p2.2) (Nat.pow_le_pow_left (by omega) 8)
      simp only 
      cases hx : (decListWithC decTargetC p2.2).value with
      | none => simp only ; exact add_le_pow3 hb h1 h2 h3
      | some p3 => simp only ; exact add_le_pow3 hb h1 h2 h3

theorem decRuleC_rest : ∀ (ts : List Tok) (a : Rule Nat Nat) (rest : List Tok),
    (decRuleC ts).value = some (a, rest) → rest.length ≤ ts.length := by
  intro ts a rest h
  rw [decRuleC_value] at h
  exact decRule_rest_le h

theorem ruleListC_cost (ts : List Tok) :
    (decListWithC decRuleC ts).cost ≤ (ts.length + 2) ^ 13 :=
  decListWithC_cost decRuleC_value decRuleC_cost decRuleC_rest ts

theorem decEdgeC_cost (ts : List Tok) : (decEdgeC ts).cost ≤ (ts.length + 2) ^ 6 := by
  have hb : 2 ≤ ts.length + 2 := by omega
  have h1 : (decStateC ts).cost ≤ (ts.length + 2) ^ 4 :=
    le_trans (decStateC_cost ts) (pow_le_pow_exp hb (by omega))
  rw [decEdgeC]
  cases hv : (decStateC ts).value with
  | none => simp only [hv]; exact le_trans h1 (pow_le_pow_exp hb (by omega))
  | some p1 =>
    have hle1 : p1.2.length ≤ ts.length := decStateC_rest ts p1.1 p1.2 hv
    have h2 : (decNatC p1.2).cost ≤ (ts.length + 2) ^ 4 :=
      le_trans (le_trans (decNatC_cost p1.2) (Nat.pow_le_pow_left (by omega) 1))
        (pow_le_pow_exp hb (by omega))
    simp only [hv]
    cases hw : (decNatC p1.2).value with
    | none =>
      exact le_trans (add_le_pow2 hb h1 h2) (pow_le_pow_exp hb (show (5:Nat) ≤ 6 by omega))
    | some p2 =>
      have hle2 : p2.2.length ≤ ts.length :=
        le_trans (decNatC_rest p1.2 p2.1 p2.2 hw) hle1
      have h3 : (decListWithC decStateC p2.2).cost ≤ (ts.length + 2) ^ 4 :=
        le_trans (stateListC_cost p2.2) (Nat.pow_le_pow_left (by omega) 4)
      simp only 
      cases hx : (decListWithC decStateC p2.2).value with
      | none => simp only ; exact add_le_pow3 hb h1 h2 h3
      | some p3 => simp only ; exact add_le_pow3 hb h1 h2 h3

theorem decEdgeC_rest : ∀ (ts : List Tok) (a : Edge (Nat ⊕ Nat) Nat) (rest : List Tok),
    (decEdgeC ts).value = some (a, rest) → rest.length ≤ ts.length := by
  intro ts a rest h
  rw [decEdgeC_value] at h
  exact decEdge_rest_le h

theorem edgeListC_cost (ts : List Tok) :
    (decListWithC decEdgeC ts).cost ≤ (ts.length + 2) ^ 9 :=
  decListWithC_cost decEdgeC_value decEdgeC_cost decEdgeC_rest ts

theorem decListWithC_rest {d : List Tok → Charged (Option (α × List Tok))}
    {dv : List Tok → Option (α × List Tok)} {f : α → List Tok}
    (herase : ∀ ts, (d ts).value = dv ts)
    (hsound : ∀ (ts : List Tok) (a : α) (rest : List Tok), dv ts = some (a, rest) →
      ts = f a ++ rest) :
    ∀ (ts : List Tok) (l : List α) (rest : List Tok),
      (decListWithC d ts).value = some (l, rest) → rest.length ≤ ts.length := by
  intro ts l rest h
  rw [decListWithC_value herase] at h
  exact decListWith_rest_le hsound h

/-- **The charge of decoding a whole query**: a fixed power of the token length, on every
input — a success, a truncated unary prefix, an overshooting length field, or a nested list
that runs out of tokens. -/
theorem decQueryC_cost (ts : List Tok) : (decQueryC ts).cost ≤ (ts.length + 2) ^ 16 := by
  have hb : 2 ≤ ts.length + 2 := by omega
  have lift13 : ∀ {x : Nat}, x ≤ (ts.length + 2) ^ 13 → x ≤ (ts.length + 2) ^ 15 :=
    fun hx => le_trans hx (pow_le_pow_exp hb (show (13 : Nat) ≤ 15 by omega))
  have up16 : ∀ {x k : Nat}, x ≤ (ts.length + 2) ^ k → k ≤ 16 → x ≤ (ts.length + 2) ^ 16 :=
    fun hx hk => le_trans hx (pow_le_pow_exp hb hk)
  have hlift : ∀ {x k : Nat}, x ≤ (ts.length + 2) ^ k → k ≤ 13 →
      x ≤ (ts.length + 2) ^ 13 := fun hx hk => le_trans hx (pow_le_pow_exp hb hk)
  have h1 : (decListWithC decStateC ts).cost ≤ (ts.length + 2) ^ 13 :=
    hlift (stateListC_cost ts) (by omega)
  rw [decQueryC]
  cases hv1 : (decListWithC decStateC ts).value with
  | none => simp only [hv1]; exact up16 h1 (show (13 : Nat) ≤ 16 by omega)
  | some p1 =>
    simp only [hv1]
    have hle1 : p1.2.length ≤ ts.length :=
      decListWithC_rest decStateC_value Encode.decState_sound ts p1.1 p1.2 hv1
    have h2 : (decListWithC decNatC p1.2).cost ≤ (ts.length + 2) ^ 13 :=
      hlift (le_trans (natListC_cost p1.2) (Nat.pow_le_pow_left (by omega) 4)) (by omega)
    cases hv2 : (decListWithC decNatC p1.2).value with
    | none => simp only ; exact up16 (add_le_pow2 hb h1 h2) (show (14 : Nat) ≤ 16 by omega)
    | some p2 =>
      simp only 
      have hle2 : p2.2.length ≤ ts.length :=
        le_trans (decListWithC_rest decNatC_value Encode.decNat_sound p1.2 p2.1 p2.2 hv2)
          hle1
      have h3 : (decListWithC decRuleC p2.2).cost ≤ (ts.length + 2) ^ 13 :=
        hlift (le_trans (ruleListC_cost p2.2) (Nat.pow_le_pow_left (by omega) 13)) (by omega)
      cases hv3 : (decListWithC decRuleC p2.2).value with
      | none => simp only ; exact up16 (add_le_pow3 hb h1 h2 h3) (show (15 : Nat) ≤ 16 by omega)
      | some p3 =>
        simp only 
        have hle3 : p3.2.length ≤ ts.length :=
          le_trans (decListWithC_rest decRuleC_value Encode.decRule_sound p2.2 p3.1 p3.2 hv3)
            hle2
        have h4 : (decListWithC decEdgeC p3.2).cost ≤ (ts.length + 2) ^ 13 :=
          hlift (le_trans (edgeListC_cost p3.2) (Nat.pow_le_pow_left (by omega) 9)) (by omega)
        cases hv4 : (decListWithC decEdgeC p3.2).value with
        | none => simp only ; exact up16 (add_le_pow4 hb h1 h2 h3 h4) (show (15 : Nat) ≤ 16 by omega)
        | some p4 =>
          simp only 
          have hle4 : p4.2.length ≤ ts.length :=
            le_trans
              (decListWithC_rest decEdgeC_value Encode.decEdge_sound p3.2 p4.1 p4.2 hv4) hle3
          have h5 : (decListWithC decStateC p4.2).cost ≤ (ts.length + 2) ^ 13 :=
            hlift (le_trans (stateListC_cost p4.2) (Nat.pow_le_pow_left (by omega) 4))
              (by omega)
          have hA : (decListWithC decStateC ts).cost + (decListWithC decNatC p1.2).cost
              + (decListWithC decRuleC p2.2).cost + (decListWithC decEdgeC p3.2).cost
              ≤ (ts.length + 2) ^ 15 := add_le_pow4 hb h1 h2 h3 h4
          cases hv5 : (decListWithC decStateC p4.2).value with
          | none =>
            simp only 
            have := pow_norm (add_le_pow2 hb hA (lift13 h5)) (show 15 + 1 = 16 by omega)
            omega
          | some p5 =>
            simp only 
            have hle5 : p5.2.length ≤ ts.length :=
              le_trans
                (decListWithC_rest decStateC_value Encode.decState_sound p4.2 p5.1 p5.2 hv5)
                hle4
            have h6 : (decStateC p5.2).cost ≤ (ts.length + 2) ^ 13 :=
              hlift (le_trans (decStateC_cost p5.2) (Nat.pow_le_pow_left (by omega) 1))
                (by omega)
            cases hv6 : (decStateC p5.2).value with
            | none =>
              simp only 
              have hB : (decListWithC decStateC p4.2).cost + (decStateC p5.2).cost
                  ≤ (ts.length + 2) ^ 14 := add_le_pow2 hb h5 h6
              have hB' : (decListWithC decStateC p4.2).cost + (decStateC p5.2).cost
                  ≤ (ts.length + 2) ^ 15 :=
                le_trans hB (pow_le_pow_exp hb (show (14 : Nat) ≤ 15 by omega))
              have := pow_norm (add_le_pow2 hb hA hB') (show 15 + 1 = 16 by omega)
              omega
            | some p6 =>
              simp only 
              have hle6 : p6.2.length ≤ ts.length :=
                le_trans (decStateC_rest p5.2 p6.1 p6.2 hv6) hle5
              have h7 : (decListWithC decNatC p6.2).cost ≤ (ts.length + 2) ^ 13 :=
                hlift (le_trans (natListC_cost p6.2) (Nat.pow_le_pow_left (by omega) 4))
                  (by omega)
              have hB : (decListWithC decStateC p4.2).cost + (decStateC p5.2).cost
                  + (decListWithC decNatC p6.2).cost + 1 ≤ (ts.length + 2) ^ 15 :=
                add_le_pow4 hb h5 h6 h7 (one_le_pow' hb (k := 13))
              have hC := pow_norm (add_le_pow2 hb hA hB) (show 15 + 1 = 16 by omega)
              cases hv7 : (decListWithC decNatC p6.2).value with
              | none => simp only ; omega
              | some p7 =>
                by_cases hnil : p7.2 = []
                · simp only [hnil, ite_true]
                  omega
                · simp only [hnil, ite_false]
                  omega

end DecodeCost


/-! ## Erasure of the charged validator -/

section ValidErasure

theorem chain6 (b1 b2 b3 b4 b5 b6 : Bool) :
    (if !b1 then false else if !b2 then false else if !b3 then false else if !b4 then false
      else b5 && b6) = (b1 && b2 && b3 && b4 && b5 && b6) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl

theorem allRightC_value : ∀ l : List (Nat ⊕ Nat),
    (allRightC l).value = l.all fun t => t.isRight := by
  intro l
  induction l with
  | nil => rfl
  | cons t rest ih =>
    rw [allRightC]
    by_cases h : t.isRight = true
    · simp [h, ih]
    · simp only [Bool.not_eq_true] at h
      simp [h]

theorem edgeNoRootC_value (e : Edge (Nat ⊕ Nat) Nat) :
    (edgeNoRootC e).value = edgeNoRoot e := by
  rw [edgeNoRootC, edgeNoRoot, allRightC_value]

theorem decide_nodup_cons (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)) :
    decide (e :: es).Nodup = ((!decide (e ∈ es)) && decide es.Nodup) := by
  by_cases h1 : e ∈ es
  · simp [List.nodup_cons, h1]
  · by_cases h2 : es.Nodup <;> simp [List.nodup_cons, h1, h2]

theorem nodupEdgesC_value (cmp : Nat) :
    ∀ es : List (Edge (Nat ⊕ Nat) Nat), (nodupEdgesC cmp es).value = decide es.Nodup := by
  intro es
  induction es with
  | nil => simp [nodupEdgesC]
  | cons e es ih =>
    rw [nodupEdgesC, decide_nodup_cons]
    simp only [Cost.memEdgesC_value]
    cases hb : decide (e ∈ es) with
    | true => simp only [ite_true, Bool.not_true, Bool.false_and]
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and, ih]

theorem edgeChecksC_value (cmp : Nat) (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (e : Edge (Nat ⊕ Nat) Nat) :
    (edgeChecksC cmp states letters e).value = edgeOk states letters e := by
  simp [edgeChecksC, edgeOk, apply_ite (f := Charged.value), Cost.memC_value,
    Cost.eqListC_value, Cost.canonC_value, edgeNoRootC_value, Bool.and_assoc]

theorem edgesChecksC_value (cmp : Nat) (states : List (Nat ⊕ Nat)) (letters : List Nat) :
    ∀ es : List (Edge (Nat ⊕ Nat) Nat),
      (edgesChecksC cmp states letters es).value = es.all (edgeOk states letters) := by
  intro es
  induction es with
  | nil => simp [edgesChecksC]
  | cons e es ih =>
    rw [edgesChecksC, List.all_cons]
    cases hb : edgeOk states letters e with
    | true =>
      simp only [edgeChecksC_value, hb, ite_true, Cost.tick_value, ih, Bool.true_and]
    | false =>
      simp only [edgeChecksC_value, hb, Bool.false_eq_true, ite_false, Bool.false_and]

theorem allMemC_value (cmp : Nat) (states : List (Nat ⊕ Nat)) :
    ∀ xs : List (Nat ⊕ Nat),
      (allMemC cmp states xs).value = xs.all fun x => decide (x ∈ states) := by
  intro xs
  induction xs with
  | nil => simp [allMemC]
  | cons x xs ih =>
    rw [allMemC, List.all_cons]
    by_cases h : x ∈ states
    · simp only [Cost.memC_value, h, decide_true, ite_true, Cost.tick_value, ih,
        Bool.true_and]
    · simp only [Cost.memC_value, h, decide_false, Bool.false_eq_true, ite_false,
        Bool.false_and]

theorem ruleChecksC_value (cmp : Nat) (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (r : Rule Nat Nat) :
    (ruleChecksC cmp states letters r).value = ruleOk states letters r := by
  simp [ruleChecksC, ruleOk, apply_ite (f := Charged.value), Cost.memC_value, allMemC_value,
    List.all_map, Function.comp_def, Bool.and_assoc]

theorem rulesChecksC_value (cmp : Nat) (states : List (Nat ⊕ Nat)) (letters : List Nat) :
    ∀ rs : List (Rule Nat Nat),
      (rulesChecksC cmp states letters rs).value = rs.all (ruleOk states letters) := by
  intro rs
  induction rs with
  | nil => simp [rulesChecksC]
  | cons r rs ih =>
    rw [rulesChecksC, List.all_cons]
    cases hb : ruleOk states letters r with
    | true =>
      simp only [ruleChecksC_value, hb, ite_true, Cost.tick_value, ih, Bool.true_and]
    | false =>
      simp only [ruleChecksC_value, hb, Bool.false_eq_true, ite_false, Bool.false_and]

/-- **The charged validator validates.** -/
theorem validC_value (cmp : Nat) (q : Query) : (validC cmp q).value = valid q := rfl

/-- The charged validator's charge is `validCost`. -/
theorem validC_cost (cmp : Nat) (q : Query) : (validC cmp q).cost = validCost cmp q := rfl

end ValidErasure

/-! ## Validity gives every hypothesis the solver's `iff` needs -/

section ValidHyps

variable {q : Query}

theorem valid_parts (h : valid q = true) :
    q.edges.Nodup ∧ (∀ e ∈ q.edges, edgeOk q.states q.letters e = true) ∧
      (∀ x ∈ q.final, x ∈ q.states) ∧
      (∀ r ∈ q.rules, ruleOk q.states q.letters r = true) ∧
      q.queryState.isLeft = true ∧ q.queryState ∈ q.states := by
  rw [valid] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩ := h
  exact ⟨hb1, hb2, fun x hx => by simpa using hb3 x hx, hb4, hb5, hb6⟩

theorem valid_nodup (h : valid q = true) : q.automaton.edges.Nodup := (valid_parts h).1

theorem valid_edge (h : valid q = true) :
    ∀ e ∈ q.automaton.edges, (e.source ∈ q.states ∧ e.letter ∈ q.letters) ∧
      e.targets = canon q.states e.targets ∧ edgeNoRoot e = true := by
  intro e he
  have hb := (valid_parts h).2.1 e he
  simp only [edgeOk] at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact ⟨⟨hb.1.1.1, hb.1.1.2⟩, hb.1.2, hb.2⟩

theorem valid_cand (h : valid q = true) :
    ∀ e ∈ q.automaton.edges, e ∈ candidateEdges q.states q.letters := by
  intro e he
  obtain ⟨⟨hs, hl⟩, hc, -⟩ := valid_edge h e he
  refine Saturation.mem_candidateEdges hs hl ?_
  rw [hc]
  exact Saturation.canon_sublist

theorem valid_noRootTargets (h : valid q = true) : NoRootTargets q.automaton := by
  intro e he t ht
  obtain ⟨-, -, hnr⟩ := valid_edge h e he
  simp only [edgeNoRoot, List.all_eq_true] at hnr
  have hr := hnr t ht
  cases t with
  | inl p => simp at hr
  | inr x => exact ⟨x, rfl⟩

theorem valid_final (h : valid q = true) : ∀ x ∈ q.automaton.final, x ∈ q.states :=
  (valid_parts h).2.2.1

theorem valid_rule (h : valid q = true) :
    ∀ r ∈ q.system.rules, ((Sum.inl r.source : Nat ⊕ Nat) ∈ q.states ∧ r.pop ∈ q.letters) ∧
      ∀ tg ∈ r.targets, (Sum.inl tg.location : Nat ⊕ Nat) ∈ q.states := by
  intro r hr
  have hb := (valid_parts h).2.2.2.1 r hr
  simp only [ruleOk] at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  refine ⟨⟨hb.1.1, hb.1.2⟩, fun tg htg => ?_⟩
  simpa using hb.2 tg htg

theorem valid_queryState (h : valid q = true) : q.queryState = Sum.inl (queryLoc q) := by
  have hl := (valid_parts h).2.2.2.2.1
  cases hq : q.queryState with
  | inl p => rw [queryLoc, hq]
  | inr x => rw [hq] at hl; simp at hl

theorem valid_queryState_mem (h : valid q = true) : q.queryState ∈ q.states :=
  (valid_parts h).2.2.2.2.2

end ValidHyps

/-! ## The accepted strings are a reachability language -/

section Reach

/-- **On a valid query the solver decides reachability**, with the target set taken to be
the automaton's own `Saturation.configSet` — which makes the solver's denotation hypotheses
hold by definition, while validity supplies every other one. -/
theorem valid_reach_iff {q : Query} (hv : valid q = true) :
    acceptsCheckDp q.states (saturateFix q.states q.system q.automaton q.fuel)
        q.queryState q.stack = true ↔
      q.system.Reaches (configSet q.automaton) (queryConfig q) := by
  have hloc : q.queryState = Sum.inl (queryLoc q) := valid_queryState hv
  have hstable : satStableDp q.states q.system
      (saturateFix q.states q.system q.automaton q.fuel) = true := by
    rw [Query.fuel]
    exact Solver.satStableDp_saturateFix_fixFuel (letters := q.letters) (valid_nodup hv)
      (valid_cand hv) (fun r hr => (valid_rule hv r hr).1.1)
      fun r hr => (valid_rule hv r hr).1.2
  have key := Solver.reaches_iff_acceptsCheckDp_fix_dom
    (letters := q.letters) (tgt := configSet q.automaton)
    (Dom := fun x => x ∈ q.states) (valid_noRootTargets hv)
    (fun _ _ _ hacc => hacc) (fun _ _ htgt => htgt)
    (fun e he => (valid_edge hv e he).1.1) (valid_final hv) (valid_cand hv)
    (fun r hr => (valid_rule hv r hr).1.1) (fun r hr => (valid_rule hv r hr).1.2)
    (fun r hr tg htg => (valid_rule hv r hr).2 tg htg)
    (fun r hr tg htg => (valid_rule hv r hr).2 tg htg) hstable
    (c := queryConfig q) (by rw [queryConfig]; exact hloc ▸ valid_queryState_mem hv)
    (by rw [queryConfig]; exact hloc ▸ valid_queryState_mem hv)
  rw [hloc]
  exact key

/-- **The checker accepts exactly the valid encodings of true reachability instances.** A
string that does not decode, or decodes to a query that fails validation, is rejected. -/
theorem decideEncodedReach_eq_true_iff (ts : List Tok) :
    decideEncodedReach ts = true ↔
      ∃ q : Query, decQuery ts = some q ∧ valid q = true ∧
        q.system.Reaches (configSet q.automaton) (queryConfig q) := by
  rw [decideEncodedReach, checkReachC]
  simp only [decQueryC_value]
  cases hd : decQuery ts with
  | none =>
    simp only 
    constructor
    · intro h; exact absurd h (by simp)
    · rintro ⟨q, hq, -, -⟩; exact absurd hq (by simp)
  | some q =>
    simp only [validC_value]
    by_cases hv : valid q = true
    · simp only [hv, Bool.not_true, Bool.false_eq_true, ite_false,
        Cost.solveAndCheckC_value]
      rw [valid_reach_iff hv]
      constructor
      · intro h; exact ⟨q, rfl, hv, h⟩
      · rintro ⟨q', hq', -, hr⟩
        rw [Option.some.injEq] at hq'
        subst hq'
        exact hr
    · simp only [Bool.not_eq_true] at hv
      simp only [hv, Bool.not_false, ite_true]
      constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨q', hq', hv', -⟩
        rw [Option.some.injEq] at hq'
        subst hq'
        rw [hv] at hv'
        exact absurd hv' (by simp)

end Reach

/-! ## The charge of validating

The scans and the rebuilds, bounded by a fixed power of the query's size parameter — which
[the encoded topic](../../../Computability/Pds/Encode/Defs.lean) bounds by the encoded
length. -/

section ValidCost

variable {cmp : Nat} {q : Query}

theorem edges_length_le_automatonSize (A : Automaton (Nat ⊕ Nat) Nat) :
    A.edges.length ≤ automatonSize A := by
  rw [automatonSize]
  have hsum : (A.edges.map fun e => 1 + e.targets.length).length
      ≤ (A.edges.map fun e => 1 + e.targets.length).sum :=
    Silmaril.Proofs.Computability.Pds.Cost.length_le_sum (by
      intro x hx
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
      omega)
  simp only [List.length_map] at hsum
  omega

/-! The query's parts, bounded by its size parameter. -/

theorem states_le_size (q : Query) : q.states.length ≤ q.size := by
  rw [Query.size, Cost.size]; omega

theorem letters_le_size (q : Query) : q.letters.length ≤ q.size := by
  rw [Query.size, Cost.size]; omega

theorem auto_le_size (q : Query) : automatonSize q.automaton ≤ q.size := by
  rw [Query.size, Cost.size]; omega

theorem sys_le_size (q : Query) : systemSize q.system ≤ q.size := by
  rw [Query.size, Cost.size]; omega

theorem edges_le_size (q : Query) : q.edges.length ≤ q.size :=
  le_trans (edges_length_le_automatonSize q.automaton) (auto_le_size q)

theorem final_le_size (q : Query) : q.final.length ≤ q.size :=
  le_trans (Silmaril.Proofs.Computability.Pds.Cost.final_length_le_automatonSize q.automaton) (auto_le_size q)

theorem rules_le_size (q : Query) : q.rules.length ≤ q.size :=
  le_trans (Silmaril.Proofs.Computability.Pds.Cost.rules_length_le_systemSize q.system) (sys_le_size q)

theorem edge_targets_le_size (q : Query) :
    ∀ e ∈ q.edges, e.targets.length ≤ q.size := fun _ he =>
  le_trans (Silmaril.Proofs.Computability.Pds.Cost.edge_targets_le_automatonSize
    (A := q.automaton) he) (auto_le_size q)

theorem rule_targets_le_size (q : Query) :
    ∀ r ∈ q.rules, r.targets.length ≤ q.size := fun r hr =>
  le_trans (le_trans (Silmaril.Proofs.Computability.Pds.Cost.targets_length_le_ruleSize r)
    (Silmaril.Proofs.Computability.Pds.Cost.ruleSize_le_systemSize (s := q.system) hr)) (sys_le_size q)

/-! The components' charges. -/

theorem nodupEdgesC_cost (hb : 2 ≤ q.size + 2) :
    ∀ es : List (Edge (Nat ⊕ Nat) Nat), (∀ e ∈ es, e.targets.length ≤ q.size + 2) →
      es.length ≤ q.size + 2 →
      (nodupEdgesC cmp es).cost ≤ (es.length + 1) * ((q.size + 2) ^ 7 * (cmp + 1)) := by
  intro es
  induction es with
  | nil =>
    intro _ _
    simp only [nodupEdgesC, List.length_nil, Nat.zero_add, Nat.one_mul]
    exact Cost.one_le_pow_mul hb (by omega)
  | cons e es ih =>
    intro hall hlen
    have hsub : es.length ≤ q.size + 2 := by
      simp only [List.length_cons] at hlen; omega
    have hmem : (Cost.memEdgesC cmp e es).cost + 1 ≤ (q.size + 2) ^ 7 * (cmp + 1) := by
      refine Cost.add_le_pow_succ hb ?_ (Cost.one_le_pow_mul hb (by omega))
      exact le_trans (Cost.memEdgesC_cost hb cmp (hall e (by simp)) (j := 1)
        (by simpa using hsub)) (Cost.pow_mul_mono hb (by omega))
    have hih := ih (fun e' he' => hall e' (by simp [he'])) hsub
    rw [nodupEdgesC]
    by_cases hv : (Cost.memEdgesC cmp e es).value = true
    · simp only [hv, ite_true, List.length_cons]
      exact le_trans hmem (Cost.le_mul_left_self _ _)
    · simp only [hv, Bool.false_eq_true, ite_false, List.length_cons]
      rw [Nat.succ_mul]
      omega

theorem edgeChecksC_cost (hb : 2 ≤ q.size + 2) (hstates : q.states.length ≤ q.size + 2)
    (hletters : q.letters.length ≤ q.size + 2) {e : Edge (Nat ⊕ Nat) Nat}
    (he : e.targets.length ≤ q.size + 2) :
    (edgeChecksC cmp q.states q.letters e).cost ≤ (q.size + 2) ^ 9 * (cmp + 1) := by
  have hsrc : (Cost.memC cmp e.source q.states).cost ≤ (q.size + 2) ^ 6 * (cmp + 1) :=
    le_trans (Cost.memC_cost hb cmp e.source (j := 1) (by simpa using hstates))
      (Cost.pow_mul_mono hb (by omega))
  have hlet : (Cost.memC cmp e.letter q.letters).cost ≤ (q.size + 2) ^ 6 * (cmp + 1) :=
    le_trans (Cost.memC_cost hb cmp e.letter (j := 1) (by simpa using hletters))
      (Cost.pow_mul_mono hb (by omega))
  have hcanon : (Cost.canonC cmp e.targets q.states).cost
      ≤ (q.size + 2) ^ 6 * (cmp + 1) := by
    refine Cost.canonC_cost hb cmp ?_ hstates
    refine le_trans he ?_
    have : (q.size + 2) ^ 1 ≤ (q.size + 2) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have heq : (Cost.eqListC cmp e.targets
      (Cost.canonC cmp e.targets q.states).value).cost ≤ (q.size + 2) ^ 6 * (cmp + 1) :=
    le_trans (Cost.eqListC_cost hb cmp (j := 1) (by simpa using he) _)
      (Cost.pow_mul_mono hb (by omega))
  have hnoroot : (edgeNoRootC e).cost ≤ (q.size + 2) ^ 6 * (cmp + 1) := by
    have hgo : ∀ l : List (Nat ⊕ Nat), (allRightC l).cost ≤ l.length + 1 := by
      intro l
      induction l with
      | nil => simp [allRightC]
      | cons t rest ih =>
        rw [allRightC]
        by_cases h : t.isRight = true
        · simp only [h, ite_true, Cost.tick_cost, List.length_cons]; omega
        · simp only [Bool.not_eq_true] at h
          simp only [h, Bool.false_eq_true, ite_false, List.length_cons]; omega
    rw [edgeNoRootC]
    refine le_trans (hgo e.targets) ?_
    exact Cost.small_pow_le hb (j := 1) (by simpa using he) (by omega) (by omega)
  rw [edgeChecksC]
  by_cases h1 : (Cost.memC cmp e.source q.states).value = true
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ite_false]
    by_cases h2 : (Cost.memC cmp e.letter q.letters).value = true
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ite_false]
      by_cases h3 : (Cost.eqListC cmp e.targets
          (Cost.canonC cmp e.targets q.states).value).value = true
      · simp only [h3, Bool.not_true, Bool.false_eq_true, ite_false]
        have h4 := Cost.add4_le_pow hb hsrc hlet hcanon heq
        have h5 := Cost.add_le_pow_succ hb h4
          (le_trans hnoroot (Cost.pow_mul_mono hb (show (6 : Nat) ≤ 8 by omega)))
        exact le_trans h5 (Cost.pow_mul_mono hb (show (8 + 1 : Nat) ≤ 9 by omega))
      · simp only [h3, Bool.not_false, ite_true]
        exact le_trans (Cost.add4_le_pow hb hsrc hlet hcanon heq)
          (Cost.pow_mul_mono hb (show (6 + 2 : Nat) ≤ 9 by omega))
    · simp only [h2, Bool.not_false, ite_true]
      exact le_trans (Cost.add_le_pow_succ hb hsrc hlet)
        (Cost.pow_mul_mono hb (show (6 + 1 : Nat) ≤ 9 by omega))
  · simp only [h1, Bool.not_false, ite_true]
    exact le_trans hsrc (Cost.pow_mul_mono hb (show (6 : Nat) ≤ 9 by omega))

theorem edgesChecksC_cost (hb : 2 ≤ q.size + 2) (hstates : q.states.length ≤ q.size + 2)
    (hletters : q.letters.length ≤ q.size + 2) :
    ∀ es : List (Edge (Nat ⊕ Nat) Nat), (∀ e ∈ es, e.targets.length ≤ q.size + 2) →
      (edgesChecksC cmp q.states q.letters es).cost
        ≤ (es.length + 1) * ((q.size + 2) ^ 10 * (cmp + 1)) := by
  intro es
  induction es with
  | nil =>
    intro _
    simp only [edgesChecksC, List.length_nil, Nat.zero_add, Nat.one_mul]
    exact Cost.one_le_pow_mul hb (by omega)
  | cons e es ih =>
    intro hall
    have hstep : (edgeChecksC cmp q.states q.letters e).cost + 1
        ≤ (q.size + 2) ^ 10 * (cmp + 1) :=
      Cost.add_le_pow_succ hb (edgeChecksC_cost hb hstates hletters (hall e (by simp)))
        (Cost.one_le_pow_mul hb (by omega))
    have hih := ih fun e' he' => hall e' (by simp [he'])
    rw [edgesChecksC]
    by_cases hv : (edgeChecksC cmp q.states q.letters e).value = true
    · simp only [hv, ite_true, Cost.tick_cost, List.length_cons]
      rw [Nat.succ_mul]
      omega
    · simp only [hv, Bool.false_eq_true, ite_false, List.length_cons]
      exact le_trans hstep (Cost.le_mul_left_self _ _)

theorem allMemC_cost (hb : 2 ≤ q.size + 2) (hstates : q.states.length ≤ q.size + 2) :
    ∀ xs : List (Nat ⊕ Nat),
      (allMemC cmp q.states xs).cost ≤ (xs.length + 1) * ((q.size + 2) ^ 3 * (cmp + 1)) := by
  intro xs
  induction xs with
  | nil =>
    simp only [allMemC, List.length_nil, Nat.zero_add, Nat.one_mul]
    exact Cost.one_le_pow_mul hb (by omega)
  | cons x xs ih =>
    have hstep : (Cost.memC cmp x q.states).cost + 1 ≤ (q.size + 2) ^ 3 * (cmp + 1) :=
      Cost.add_le_pow_succ hb
        (le_trans (Cost.memC_cost hb cmp x (j := 1) (by simpa using hstates))
          (Cost.pow_mul_mono hb (by omega))) (Cost.one_le_pow_mul hb (by omega))
    rw [allMemC]
    by_cases hv : (Cost.memC cmp x q.states).value = true
    · simp only [hv, ite_true, Cost.tick_cost, List.length_cons]
      rw [Nat.succ_mul]
      omega
    · simp only [hv, Bool.false_eq_true, ite_false, List.length_cons]
      exact le_trans hstep (Cost.le_mul_left_self _ _)

theorem ruleChecksC_cost (hb : 2 ≤ q.size + 2) (hstates : q.states.length ≤ q.size + 2)
    (hletters : q.letters.length ≤ q.size + 2) {r : Rule Nat Nat}
    (hr : r.targets.length ≤ q.size + 2) :
    (ruleChecksC cmp q.states q.letters r).cost ≤ (q.size + 2) ^ 8 * (cmp + 1) := by
  have hsrc : (Cost.memC cmp (Sum.inl r.source : Nat ⊕ Nat) q.states).cost
      ≤ (q.size + 2) ^ 6 * (cmp + 1) :=
    le_trans (Cost.memC_cost hb cmp (Sum.inl r.source : Nat ⊕ Nat) (j := 1)
      (by simpa using hstates)) (Cost.pow_mul_mono hb (by omega))
  have hpop : (Cost.memC cmp r.pop q.letters).cost ≤ (q.size + 2) ^ 6 * (cmp + 1) :=
    le_trans (Cost.memC_cost hb cmp r.pop (j := 1) (by simpa using hletters))
      (Cost.pow_mul_mono hb (by omega))
  have hall : (allMemC cmp q.states (r.targets.map fun tg => Sum.inl tg.location)).cost
      ≤ (q.size + 2) ^ 6 * (cmp + 1) := by
    refine le_trans (allMemC_cost hb hstates _) ?_
    refine le_trans (Cost.scan_le hb (j := 1) ?_ (le_refl ((q.size + 2) ^ 3 * (cmp + 1))))
      (Cost.pow_mul_mono hb (show (1 + 1 + 3 : Nat) ≤ 6 by omega))
    simpa using hr
  have hlast : r.targets.length + 1 ≤ (q.size + 2) ^ 6 * (cmp + 1) :=
    Cost.small_pow_le hb (j := 1) (by simpa using hr) (by omega) (by omega)
  rw [ruleChecksC]
  by_cases h1 : (Cost.memC cmp (Sum.inl r.source : Nat ⊕ Nat) q.states).value = true
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ite_false]
    by_cases h2 : (Cost.memC cmp r.pop q.letters).value = true
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ite_false]
      exact le_trans (Cost.add4_le_pow hb hsrc hpop hall hlast)
        (Cost.pow_mul_mono hb (show (6 + 2 : Nat) ≤ 8 by omega))
    · simp only [h2, Bool.not_false, ite_true]
      exact le_trans (Cost.add_le_pow_succ hb hsrc hpop)
        (Cost.pow_mul_mono hb (show (6 + 1 : Nat) ≤ 8 by omega))
  · simp only [h1, Bool.not_false, ite_true]
    exact le_trans hsrc (Cost.pow_mul_mono hb (show (6 : Nat) ≤ 8 by omega))

theorem rulesChecksC_cost (hb : 2 ≤ q.size + 2) (hstates : q.states.length ≤ q.size + 2)
    (hletters : q.letters.length ≤ q.size + 2) :
    ∀ rs : List (Rule Nat Nat), (∀ r ∈ rs, r.targets.length ≤ q.size + 2) →
      (rulesChecksC cmp q.states q.letters rs).cost
        ≤ (rs.length + 1) * ((q.size + 2) ^ 9 * (cmp + 1)) := by
  intro rs
  induction rs with
  | nil =>
    intro _
    simp only [rulesChecksC, List.length_nil, Nat.zero_add, Nat.one_mul]
    exact Cost.one_le_pow_mul hb (by omega)
  | cons r rs ih =>
    intro hall
    have hstep : (ruleChecksC cmp q.states q.letters r).cost + 1
        ≤ (q.size + 2) ^ 9 * (cmp + 1) :=
      Cost.add_le_pow_succ hb (ruleChecksC_cost hb hstates hletters (hall r (by simp)))
        (Cost.one_le_pow_mul hb (by omega))
    have hih := ih fun r' hr' => hall r' (by simp [hr'])
    rw [rulesChecksC]
    by_cases hv : (ruleChecksC cmp q.states q.letters r).value = true
    · simp only [hv, ite_true, Cost.tick_cost, List.length_cons]
      rw [Nat.succ_mul]
      omega
    · simp only [hv, Bool.false_eq_true, ite_false, List.length_cons]
      exact le_trans hstep (Cost.le_mul_left_self _ _)

/-- **The charge of validating a query**, a fixed power of its size parameter. -/
theorem validCost_le (cmp : Nat) (q : Query) :
    validCost cmp q ≤ (q.size + 2) ^ 15 * (cmp + 1) := by
  have hb : 2 ≤ q.size + 2 := by omega
  have hstates : q.states.length ≤ q.size + 2 := le_trans (states_le_size q) (by omega)
  have hletters : q.letters.length ≤ q.size + 2 := le_trans (letters_le_size q) (by omega)
  have hdeg : ∀ e ∈ q.edges, e.targets.length ≤ q.size + 2 := fun e he =>
    le_trans (edge_targets_le_size q e he) (by omega)
  have hrdeg : ∀ r ∈ q.rules, r.targets.length ≤ q.size + 2 := fun r hr =>
    le_trans (rule_targets_le_size q r hr) (by omega)
  have h1 : (nodupEdgesC cmp q.edges).cost ≤ (q.size + 2) ^ 12 * (cmp + 1) := by
    refine le_trans (nodupEdgesC_cost hb q.edges hdeg
      (le_trans (edges_le_size q) (by omega))) ?_
    refine le_trans (Cost.scan_le hb (j := 1) ?_ (le_refl ((q.size + 2) ^ 7 * (cmp + 1))))
      (Cost.pow_mul_mono hb (show (1 + 1 + 7 : Nat) ≤ 12 by omega))
    simpa using le_trans (edges_le_size q) (show q.size ≤ q.size + 2 by omega)
  have h2 : (edgesChecksC cmp q.states q.letters q.edges).cost
      ≤ (q.size + 2) ^ 12 * (cmp + 1) := by
    refine le_trans (edgesChecksC_cost hb hstates hletters q.edges hdeg) ?_
    refine le_trans (Cost.scan_le hb (j := 1) ?_ (le_refl ((q.size + 2) ^ 10 * (cmp + 1))))
      (Cost.pow_mul_mono hb (show (1 + 1 + 10 : Nat) ≤ 12 by omega))
    simpa using le_trans (edges_le_size q) (show q.size ≤ q.size + 2 by omega)
  have h3 : (allMemC cmp q.states q.final).cost ≤ (q.size + 2) ^ 12 * (cmp + 1) := by
    refine le_trans (allMemC_cost hb hstates q.final) ?_
    refine le_trans (Cost.scan_le hb (j := 1) ?_ (le_refl ((q.size + 2) ^ 3 * (cmp + 1))))
      (Cost.pow_mul_mono hb (show (1 + 1 + 3 : Nat) ≤ 12 by omega))
    simpa using le_trans (final_le_size q) (show q.size ≤ q.size + 2 by omega)
  have h4 : (rulesChecksC cmp q.states q.letters q.rules).cost
      ≤ (q.size + 2) ^ 12 * (cmp + 1) := by
    refine le_trans (rulesChecksC_cost hb hstates hletters q.rules hrdeg) ?_
    refine le_trans (Cost.scan_le hb (j := 1) ?_ (le_refl ((q.size + 2) ^ 9 * (cmp + 1))))
      (Cost.pow_mul_mono hb (show (1 + 1 + 9 : Nat) ≤ 12 by omega))
    simpa using le_trans (rules_le_size q) (show q.size ≤ q.size + 2 by omega)
  have h5 : (Cost.memC cmp q.queryState q.states).cost ≤ (q.size + 2) ^ 12 * (cmp + 1) :=
    le_trans (Cost.memC_cost hb cmp q.queryState (j := 1) (by simpa using hstates))
      (Cost.pow_mul_mono hb (by omega))
  have hone : (1 : Nat) ≤ (q.size + 2) ^ 12 * (cmp + 1) := Cost.one_le_pow_mul hb (by omega)
  have hsum : (nodupEdgesC cmp q.edges).cost
      + (edgesChecksC cmp q.states q.letters q.edges).cost
      + (allMemC cmp q.states q.final).cost
      + (rulesChecksC cmp q.states q.letters q.rules).cost
      + (Cost.memC cmp q.queryState q.states).cost + 1
      ≤ (q.size + 2) ^ 15 * (cmp + 1) := by
    have hA := Cost.add4_le_pow hb h1 h2 h3 h4
    have hB := Cost.add_le_pow_succ hb h5 hone
    have hC := Cost.add_le_pow_succ hb hA
      (le_trans hB (Cost.pow_mul_mono hb (show (12 + 1 : Nat) ≤ 14 by omega)))
    exact le_trans hC (Cost.pow_mul_mono hb (show (14 + 1 : Nat) ≤ 15 by omega))
  rw [validCost]
  by_cases hv1 : (nodupEdgesC cmp q.edges).value = true
  · simp only [hv1, Bool.not_true, Bool.false_eq_true, ite_false]
    by_cases hv2 : (edgesChecksC cmp q.states q.letters q.edges).value = true
    · simp only [hv2, Bool.not_true, Bool.false_eq_true, ite_false]
      by_cases hv3 : (allMemC cmp q.states q.final).value = true
      · simp only [hv3, Bool.not_true, Bool.false_eq_true, ite_false]
        by_cases hv4 : (rulesChecksC cmp q.states q.letters q.rules).value = true
        · simp only [hv4, Bool.not_true, Bool.false_eq_true, ite_false]
          exact hsum
        · simp only [hv4, Bool.not_false, ite_true]
          exact le_trans (Cost.add4_le_pow hb h1 h2 h3 h4)
            (Cost.pow_mul_mono hb (show (12 + 2 : Nat) ≤ 15 by omega))
      · simp only [hv3, Bool.not_false, ite_true]
        exact le_trans (Cost.add3_le_pow hb h1 h2 h3)
          (Cost.pow_mul_mono hb (show (12 + 2 : Nat) ≤ 15 by omega))
    · simp only [hv2, Bool.not_false, ite_true]
      exact le_trans (Cost.add_le_pow_succ hb h1 h2)
        (Cost.pow_mul_mono hb (show (12 + 1 : Nat) ≤ 15 by omega))
  · simp only [hv1, Bool.not_false, ite_true]
    exact le_trans h1 (Cost.pow_mul_mono hb (show (12 : Nat) ≤ 15 by omega))

end ValidCost

/-! ## The whole checker's charge

Decoding, validation and the solver core together, single-exponential in the token
length — for every input string. -/

section TotalCharge

theorem valid_wellFormed {q : Query} (h : valid q = true) :
    Encode.Query.wellFormed q = true := by
  rw [Encode.Query.wellFormed]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨valid_nodup h, fun e he => ?_⟩, fun r hr => ?_⟩
  · obtain ⟨⟨hs, hl⟩, hc, -⟩ := valid_edge h e he
    exact ⟨⟨hs, hl⟩, hc⟩
  · obtain ⟨⟨hs, hp⟩, -⟩ := valid_rule h r hr
    exact ⟨hs, hp⟩

theorem pow_base_le (n k : Nat) : (n + 2) ^ k ≤ 2 ^ (k * (n + 2)) := by
  have h1 : n + 2 ≤ 2 ^ (n + 2) := le_of_lt Nat.lt_two_pow_self
  calc (n + 2) ^ k ≤ (2 ^ (n + 2)) ^ k := Nat.pow_le_pow_left h1 k
    _ = 2 ^ ((n + 2) * k) := by rw [← Nat.pow_mul]
    _ = 2 ^ (k * (n + 2)) := by rw [Nat.mul_comm]

theorem two_pow_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

/-- **The checker's whole charge**, for every input string: decoding, validation and the
solver core, single-exponential in the token length. The decoder and the validator are
polynomial; the solver core is the exponential part. -/
theorem encodedChargeTotal_le (cmp : Nat) (ts : List Tok) :
    encodedChargeTotal cmp ts ≤ 2 ^ (188 * ts.length + 190) * (cmp + 1) := by
  have hW : 1 ≤ cmp + 1 := by omega
  have hbig : ∀ {x : Nat}, x ≤ 2 ^ (188 * ts.length + 188) →
      x ≤ 2 ^ (188 * ts.length + 188) * (cmp + 1) := by
    intro x hx
    refine le_trans hx ?_
    calc 2 ^ (188 * ts.length + 188) = 2 ^ (188 * ts.length + 188) * 1 := by omega
      _ ≤ 2 ^ (188 * ts.length + 188) * (cmp + 1) := Nat.mul_le_mul_left _ hW
  have hdec : (decQueryC ts).cost ≤ 2 ^ (188 * ts.length + 188) * (cmp + 1) := by
    refine hbig (le_trans (decQueryC_cost ts) ?_)
    refine le_trans (pow_base_le ts.length 16) (two_pow_mono ?_)
    omega
  have hgoal : ∀ {x : Nat}, x ≤ 2 ^ (188 * ts.length + 188) * (cmp + 1) * 4 →
      x ≤ 2 ^ (188 * ts.length + 190) * (cmp + 1) := by
    intro x hx
    have h4 : (2 : Nat) ^ (188 * ts.length + 190)
        = 2 ^ (188 * ts.length + 188) * 4 := by
      rw [show 188 * ts.length + 190 = (188 * ts.length + 188) + 2 by omega, Nat.pow_add]
    have h5 : 2 ^ (188 * ts.length + 190) * (cmp + 1)
        = 2 ^ (188 * ts.length + 188) * (cmp + 1) * 4 := by
      rw [h4, Nat.mul_right_comm]
    omega
  rw [encodedChargeTotal, checkReachC]
  simp only [decQueryC_value]
  cases hd : decQuery ts with
  | none =>
    dsimp only
    exact hgoal (by omega)
  | some q =>
    dsimp only
    simp only [validC_value, validC_cost]
    have hts : ts = encQuery q := Encode.decQuery_sound ts q hd
    have hsize : q.size ≤ ts.length := by
      rw [hts]
      exact Encode.size_le_length q
    have hval : validCost cmp q ≤ 2 ^ (188 * ts.length + 188) * (cmp + 1) := by
      refine le_trans (validCost_le cmp q) ?_
      refine Nat.mul_le_mul_right _ ?_
      refine le_trans (Nat.pow_le_pow_left (show q.size + 2 ≤ ts.length + 2 by omega) 15) ?_
      refine le_trans (pow_base_le ts.length 15) (two_pow_mono ?_)
      omega
    by_cases hv : valid q = true
    · simp only [hv, Bool.not_true, Bool.false_eq_true, ite_false]
      have hsolve : (Cost.solveAndCheckC cmp q.states q.system q.automaton q.fuel
          q.queryState q.stack).cost ≤ 2 ^ (188 * ts.length + 188) * (cmp + 1) := by
        have h := Encode.decideQuery_cost_le cmp q (valid_wellFormed hv)
        rw [Encode.decideQuery] at h
        rw [hts]
        exact h
      exact hgoal (by omega)
    · simp only [Bool.not_eq_true] at hv
      simp only [hv, Bool.not_false, ite_true]
      exact hgoal (by omega)

/-- The decoder's and the validator's own charges are **polynomial** in the token length;
only the solver core is exponential. -/
theorem decode_validate_poly (cmp : Nat) (ts : List Tok) {q : Query}
    (hd : decQuery ts = some q) :
    (decQueryC ts).cost + validCost cmp q
      ≤ (ts.length + 2) ^ 16 + (ts.length + 2) ^ 15 * (cmp + 1) := by
  have hts : ts = encQuery q := Encode.decQuery_sound ts q hd
  have hsize : q.size ≤ ts.length := by
    rw [hts]
    exact Encode.size_le_length q
  have h1 := decQueryC_cost ts
  have h2 : validCost cmp q ≤ (ts.length + 2) ^ 15 * (cmp + 1) :=
    le_trans (validCost_le cmp q)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 15))
  omega

end TotalCharge

end Silmaril.Proofs.Computability.Pds.Checker
