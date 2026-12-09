module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs

@[expose] public section

/-! # Bounded, pruned configuration search

`boundedConfigurations` visits mixed-radix configurations in the order used by
`configurations`, while pruning a suffix as soon as every guard outcome is fixed by the
prefix. A pruned suffix is represented by its first mixed-radix configuration. The search
budget counts complete representatives examined, and the outcome cap counts distinct guard
vectors. Both exits are explicit and never return a truncated list.
-/

namespace Silmaril.Wasm.Wax.Full.Conditions

inductive Partial where
  | unknown
  | known (value : Bool)
  deriving DecidableEq, Repr, Inhabited

def Partial.isKnown : Partial → Bool
  | .unknown => false
  | .known _ => true

def Partial.value! : Partial → Bool
  | .known b => b
  | .unknown => false

def andPartial : List Partial → Partial
  | [] => .known true
  | .known false :: _ => .known false
  | .unknown :: xs =>
    match andPartial xs with
    | .known false => .known false
    | .known true => .unknown
    | .unknown => .unknown
  | .known true :: xs => andPartial xs

def orPartial : List Partial → Partial
  | [] => .known false
  | .known true :: _ => .known true
  | .unknown :: xs =>
    match orPartial xs with
    | .known true => .known true
    | .known false => .unknown
    | .unknown => .unknown
  | .known false :: xs => orPartial xs

private theorem andPartial_false_mem (xs : List Partial) (h : .known false ∈ xs) :
    andPartial xs = .known false := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    cases x with
    | unknown =>
      rcases h with h | h
      · cases h
      · simp [andPartial, ih h]
    | known b =>
      cases b with
      | false => simp [andPartial]
      | true =>
        rcases h with h | h
        · cases h
        · exact ih h

private theorem orPartial_true_mem (xs : List Partial) (h : .known true ∈ xs) :
    orPartial xs = .known true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    cases x with
    | unknown =>
      rcases h with h | h
      · cases h
      · simp [orPartial, ih h]
    | known b =>
      cases b with
      | false =>
        rcases h with h | h
        · cases h
        · exact ih h
      | true => simp [orPartial]

mutual

/-- A condition's value when `ρ` fixes it, `.unknown` otherwise. Structural over the
condition (`evalPartialList` is `cs.map (evalPartial ρ)`); `Conditions.Thms` proves it
sound against every lookup-preserving extension of `ρ`. -/
def evalPartial (ρ : Config) : Cond → Partial
  | .var v => match ρ.lookup v.desc with
    | some (.bool b) => .known b
    | _ => .unknown
  | .and cs => andPartial (evalPartialList ρ cs)
  | .or cs => orPartial (evalPartialList ρ cs)
  | .not c => match evalPartial ρ c with
    | .known b => .known (!b)
    | .unknown => .unknown
  | .string _ | .version .. => .unknown
  | .cmp op a b =>
    let ver (v : Located String) (o : CmpOp) (x : Int × Int × Int) : Partial :=
      match ρ.lookup v.desc with
      | some (.version r) => .known (o.applyOrder (compareRegion r x))
      | _ => .unknown
    let str (v : Located String) (o : CmpOp) (s : List UInt8) : Partial :=
      match ρ.lookup v.desc with
      | some (.string r) => .known (if o == .eq then r == some s else r != some s)
      | _ => .unknown
    match a, b with
    | .var v, .version x y z => ver v op (x, y, z)
    | .version x y z, .var v => ver v op.swap (x, y, z)
    | .var v, .string s => str v op s.desc
    | .string s, .var v => str v op.swap s.desc
    | .version x1 y1 z1, .version x2 y2 z2 =>
      .known (op.applyOrder (compareVersion (x1, y1, z1) (x2, y2, z2)))
    | .string s1, .string s2 =>
      .known (if op == .eq then s1.desc == s2.desc else s1.desc != s2.desc)
    | _, _ =>
      match evalPartial ρ a, evalPartial ρ b with
      | .known x, .known y => .known (cmpBool op x y)
      | _, _ => .unknown

/-- `cs.map (evalPartial ρ)`. -/
def evalPartialList (ρ : Config) : List Cond → List Partial
  | [] => []
  | c :: cs => evalPartial ρ c :: evalPartialList ρ cs

end

def firstRegion (i : VarInfo) : Region := (regions i).head!

def fillFirst (vars : List (String × VarInfo)) (ρ : Config) : Config :=
  vars.foldl (fun acc (x, i) => (x, firstRegion i) :: acc) ρ

structure SearchState where
  seen : Std.HashSet (List Bool)
  out : Array Config
  leaves : Nat

def hasDuplicateNames : Vars → Bool
  | [] => false
  | (x, _) :: rest => rest.any (·.1 == x) || hasDuplicateNames rest

def fixedOutcomes (conds : List Cond) (ρ : Config) : Option (List Bool) :=
  let values := conds.map (evalPartial ρ)
  if values.all Partial.isKnown then some (values.map Partial.value!) else none

def remember (vs : Vars) (conds : List Cond) (cap : Nat) (ρ : Config) (st : SearchState) : Except Exit SearchState :=
  let v := conds.map (eval vs ρ)
  if st.seen.contains v then .ok st
  else
    let seen := st.seen.insert v
    let out := st.out.push ρ
    if out.size > cap then .error (.cap out.size) else .ok { st with seen, out }

def visit (vs : Vars) (conds : List Cond) (cap budget : Nat)
    (vars : List (String × VarInfo)) (ρ : Config) (st : SearchState) : Except Exit SearchState :=
  match fixedOutcomes conds ρ with
  | some _ =>
    let ρ := fillFirst vars ρ
    let leaves := st.leaves + 1
    if leaves > budget then .error (.budget leaves)
    else remember vs conds cap ρ { st with leaves }
  | none =>
    match vars with
    | [] =>
      let leaves := st.leaves + 1
      if leaves > budget then .error (.budget leaves)
      else remember vs conds cap ρ { st with leaves }
    | (x, i) :: rest => visitRegions vs conds cap budget x rest (regions i) ρ st
termination_by (vars.length, 0, 0)
where
  visitRegions (vs : Vars) (conds : List Cond) (cap budget : Nat)
      (x : String) (rest : List (String × VarInfo)) (rs : List Region)
      (ρ : Config) (st : SearchState) : Except Exit SearchState :=
    match rs with
    | [] => .ok st
    | r :: rs =>
      match visit vs conds cap budget rest ((x, r) :: ρ) st with
      | .error e => .error e
      | .ok st => visitRegions vs conds cap budget x rest rs ρ st
  termination_by (rest.length, 1, rs.length)
  decreasing_by
    · exact Prod.Lex.right rest.length
        (Prod.Lex.left 0 (rs.length + 1) (Nat.zero_lt_succ 0))
    · exact Prod.Lex.right rest.length
        (Prod.Lex.right 1 (Nat.lt_succ_self _))


/-- Exact configuration representatives with short-circuit pruning.

The first representative for each outcome vector is the same earliest mixed-radix
configuration selected by `configurations`. The search may avoid visiting the rest of a
subtree once all outcomes are fixed. `budget` bounds representatives examined, while `cap`
bounds distinct outcome vectors. Vars with duplicate names use the existing enumerator because
the evaluator's lookup semantics would otherwise differ from the assignment traversal.
-/
def prunedConfigurations (vs : Vars) (conds : List Cond) (cap : Nat := 4096)
    (budget : Nat := 262144) : Except Exit (List Config) := Id.run do
  let n := vs.foldl (fun acc (_, i) => acc * (regions i).length) 1
  if hasDuplicateNames vs then
    return configurations vs conds cap budget
  match visit vs conds cap budget vs.reverse [] { seen := {}, out := #[], leaves := 0 } with
  | .ok st => return .ok st.out.toList
  | .error (.budget _) => return .error (.budget n)
  | .error e => return .error e

/-- Exact configuration representatives with short-circuit pruning.

For products within `budget`, this retains the existing exhaustive implementation. For a
larger product it searches mixed-radix subtrees and prunes only when every guard outcome is
fixed by the assigned prefix. The first representative for each outcome vector is therefore
the same earliest configuration selected by `configurations`.
-/
def boundedConfigurations (vs : Vars) (conds : List Cond) (cap : Nat := 4096)
    (budget : Nat := 262144) : Except Exit (List Config) :=
  let n := vs.foldl (fun acc (_, i) => acc * (regions i).length) 1
  if n ≤ budget then configurations vs conds cap budget else prunedConfigurations vs conds cap budget

end Silmaril.Wasm.Wax.Full.Conditions
