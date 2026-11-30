module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Defs
import all Silmaril.Calculi.BusyBeaver.BinaryLambda.Defs

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs

private theorem parseIndex_encode (index : Nat) (rest : List Bool) :
    parseIndex (List.replicate index true ++ false :: rest) = some (index, rest) := by
  induction index with
  | zero => rfl
  | succ index ih => simp [List.replicate_succ, parseIndex, ih]

private theorem parseIndex_sound {bits rest : List Bool} {index : Nat}
    (parsed : parseIndex bits = some (index, rest)) :
    bits = List.replicate index true ++ false :: rest := by
  induction bits generalizing index rest with
  | nil => simp [parseIndex] at parsed
  | cons bit bits ih =>
    cases bit with
    | false =>
      simp only [parseIndex, Option.some.injEq, Prod.mk.injEq] at parsed
      obtain ⟨rfl, rfl⟩ := parsed
      rfl
    | true =>
      simp only [parseIndex, Option.map_eq_some_iff] at parsed
      obtain ⟨⟨count, suffix⟩, parsedTail, result⟩ := parsed
      simp only [Prod.mk.injEq] at result
      obtain ⟨rfl, rfl⟩ := result
      rw [ih parsedTail, List.replicate_succ, List.cons_append]

private theorem parseTerm_encode (term : Term) (rest : List Bool) {fuel : Nat}
    (enough : (encode term).length ≤ fuel) :
    parseTerm fuel (encode term ++ rest) = some (term, rest) := by
  induction term generalizing fuel rest with
  | var index =>
    cases fuel with
    | zero => simp [encode, List.replicate_succ] at enough
    | succ fuel => simp [encode, List.replicate_succ, parseTerm, List.append_assoc, parseIndex_encode]
  | lam body ih =>
    cases fuel with
    | zero => simp [encode] at enough
    | succ fuel =>
      simp only [encode, List.length_cons] at enough
      simp [encode, parseTerm, ih rest (fuel := fuel) (by omega)]
  | app fn arg ihFn ihArg =>
    cases fuel with
    | zero => simp [encode] at enough
    | succ fuel =>
      simp only [encode, List.length_cons, List.length_append] at enough
      simp [encode, parseTerm, List.append_assoc,
        ihFn (encode arg ++ rest) (fuel := fuel) (by omega),
        ihArg rest (fuel := fuel) (by omega)]

private theorem parseTerm_sound {fuel : Nat} {bits rest : List Bool} {term : Term}
    (parsed : parseTerm fuel bits = some (term, rest)) : bits = encode term ++ rest := by
  induction fuel generalizing bits term rest with
  | zero => simp [parseTerm] at parsed
  | succ fuel ih =>
    match bits with
    | [] | [false] => simp [parseTerm] at parsed
    | true :: bits =>
      simp only [parseTerm, Option.map_eq_some_iff] at parsed
      obtain ⟨⟨index, suffix⟩, parsedIndex, result⟩ := parsed
      simp only [Prod.mk.injEq] at result
      obtain ⟨rfl, rfl⟩ := result
      simp [encode, List.replicate_succ, parseIndex_sound parsedIndex, List.append_assoc]
    | false :: false :: bits =>
      simp only [parseTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at parsed
      obtain ⟨⟨body, suffix⟩, parsedBody, result⟩ := parsed
      simp only [Option.some.injEq, Prod.mk.injEq] at result
      obtain ⟨rfl, rfl⟩ := result
      simp [encode, ih parsedBody]
    | false :: true :: bits =>
      simp only [parseTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at parsed
      obtain ⟨⟨fn, afterFn⟩, parsedFn, ⟨arg, suffix⟩, parsedArg, result⟩ := parsed
      change parseTerm fuel afterFn = some (arg, suffix) at parsedArg
      simp only [Option.some.injEq, Prod.mk.injEq] at result
      obtain ⟨rfl, rfl⟩ := result
      simp [encode, ih parsedFn, ih parsedArg, List.append_assoc]

public theorem parsePrefix_encode_append (term : Term) (rest : List Bool) :
    parsePrefix (encode term ++ rest) = some (term, rest) := by
  unfold parsePrefix
  apply parseTerm_encode
  simp

public theorem parsePrefix_eq_some_iff {bits rest : List Bool} {term : Term} :
    parsePrefix bits = some (term, rest) ↔ bits = encode term ++ rest := by
  refine ⟨fun parsed => parseTerm_sound parsed, ?_⟩
  rintro rfl
  exact parsePrefix_encode_append term rest

private theorem decode_eq_some_iff_parsePrefix {bits : List Bool} {term : Term} :
    decode bits = some term ↔ parsePrefix bits = some (term, []) := by
  cases parsed : parsePrefix bits with
  | none => simp [decode, parsed]
  | some result =>
    obtain ⟨parsedTerm, suffix⟩ := result
    cases suffix <;> simp [decode, parsed]

public theorem decode_eq_some_iff {bits : List Bool} {term : Term} :
    decode bits = some term ↔ bits = encode term := by
  rw [decode_eq_some_iff_parsePrefix, parsePrefix_eq_some_iff, List.append_nil]

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs
