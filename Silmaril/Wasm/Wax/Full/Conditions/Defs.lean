module

public import Silmaril.Wasm.Wax.Full.Preprocess.Defs
public import Std.Data.HashSet
public import Silmaril.Wasm.Wax.Full.Conditions.Children
import Silmaril.Wasm.Wax.Full.Conditions.InstrChildrenSize
import Silmaril.Wasm.Wax.Full.Conditions.InstrItemsSize

@[expose] public section

/-! # Configurations of open conditionals

The configuration model behind `Pipeline.checkConfigurations`, following upstream
`Cond_solver` (`src/lib-wasm/cond_solver.ml`, `wax` v0.3.0, commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) and the exhaustive `Cond_plan`.

Upstream decides which configurations exist with a theory BDD whose atoms are:
* a boolean variable;
* a string variable compared with a constant by `=`/`!=` (the `Eq` theory: a value
  equals at most one constant, and may equal none);
* a version variable compared with a constant by `=`, `!=`, `<`, `<=`, `>`, `>=` (the
  `Leq` theory: a linear order that knows only the order of the constants, so it is
  **dense**: `v > (1, 0, 0) && v < (1, 0, 1)` is satisfiable, as is `v < (0, 0, 0)`).

Constant comparisons fold. `=`/`!=` between two non-literal sub-conditions is `iff`/`xor`.
Everything else is ill-formed, an error (`report_ill_formed`), as is a variable used at
two kinds.

A configuration here is a **region** per variable: a truth value; for a string, one of
its constants or "other"; for a version, one of the `2n + 1` regions of the dense order
its `n` distinct constants cut (each constant, the gap just below each, above them all).

What is checked (`Conditions.Thms`): at the level of atoms, every value of a variable
lies in one of its regions, which compares with every constant as the value does; for
whole conditions, every full `-D` assignment of the scanned variables agrees with some
region combination (and, after a successful exploration, with a kept one) on every
scanned condition, as `Preprocess`'s evaluator computes it. A gap with no integer inside
is covered without a `-D` value for it.

What is argued, not checked: that every combination is also consistent for upstream's
solver (its theories are per variable, and `Leq` is dense), so no combination
explores a world upstream would not.

Combinations are not runs. Upstream's exhaustive `Cond_plan` makes one run per
reachable side of each conditional it meets, deduplicated by seed; many combinations
give the same guard outcomes. `configurations` keeps one combination per distinct vector
of guard outcomes (over every open condition, reachable or not), which is what decides
the specialization: equal outcome vectors give the same applied module, and a successful
exploration keeps a representative of every combination (`Conditions.Thms`). That count
is not shown to equal upstream's run count.

A configuration is applied by rewriting every open condition to a constant (`.and []`
or `.or []`) and specializing. There are two resource exits, reported as unsupported,
never a truncated check:
- more than 262144 region combinations to enumerate;
- more than 4096 distinct guard outcomes.

Upstream instead stops Phase A of its plan after 4096 runs and warns (Phase B's
forced runs are not counted against that limit). Neither exit claims to be at the same
point as upstream's truncation: a module with many guard outcomes but few reachable
runs is accepted there and reported here.
-/

namespace Silmaril.Wasm.Wax.Full.Conditions

/-! ## Kinds, constants and ill-formed conditions -/

inductive Kind where
  | bool | string | version
  deriving DecidableEq, Repr, Inhabited

def Kind.name : Kind → String
  | .bool => "boolean" | .string => "string" | .version => "version"

/-- What the conditions say about one variable: its kind and the constants it is
compared with. -/
structure VarInfo where
  kind : Kind
  strings : List (List UInt8) := []
  versions : List (Int × Int × Int) := []
  deriving Repr, Inhabited

abbrev Vars := List (String × VarInfo)

/-- Record a use of `x` at `k` (with a constant), or upstream's error. -/
def use (vs : Vars) (x : String) (k : Kind) (s : Option (List UInt8) := none)
    (v : Option (Int × Int × Int) := none) : Except String Vars :=
  match vs.lookup x with
  | some i =>
    if i.kind != k then .error s!"Variable ${x} is used with inconsistent types."
    else .ok (vs.map fun (y, j) => if y == x then
      (y, { j with strings := j.strings ++ s.toList, versions := j.versions ++ v.toList }) else (y, j))
  | none => .ok (vs ++ [(x, { kind := k, strings := s.toList, versions := v.toList })])

def isLiteral : Cond → Bool
  | .version .. | .string _ => true
  | _ => false

mutual

/-- `to_bdd` as a well-formedness pass: the variables, their kinds and constants. -/
def scan (vs : Vars) : Cond → Except String Vars
  | .var v => use vs v.desc .bool
  | .and l => scanList vs l
  | .or l => scanList vs l
  | .not c => scan vs c
  | .string _ | .version .. => .error "This condition should be a boolean."
  | .cmp op a b =>
    match a, b with
    | .var v, .version x y z | .version x y z, .var v => use vs v.desc .version (v := some (x, y, z))
    | .var v, .string s | .string s, .var v =>
      if op == .eq || op == .ne then use vs v.desc .string (s := some s.desc)
      else .error "Strings can only be compared with = or <> in a condition."
    | .version .., .version .. => .ok vs
    | .string _, .string _ =>
      if op == .eq || op == .ne then .ok vs
      else .error "Strings can only be compared with = or <> in a condition."
    | _, _ =>
      if (op == .eq || op == .ne) && !isLiteral a && !isLiteral b then do scan (← scan vs a) b
      else .error "This comparison in a condition is not supported."

/-- `scan` over a list, left to right (`List.foldlM scan`). -/
def scanList (vs : Vars) : List Cond → Except String Vars
  | [] => .ok vs
  | c :: cs => do scanList (← scan vs c) cs

end

/-! ## Regions -/

/-- A version variable's region among its constants, in the dense order upstream's
`Leq` theory decides: a constant itself, the gap just below a constant (above the next
smaller one), or above them all. -/
inductive VRegion where
  | below (c : Int × Int × Int)
  | at (c : Int × Int × Int)
  | above
  deriving DecidableEq, Repr, Inhabited

/-- A variable's region in a configuration. -/
inductive Region where
  | bool (b : Bool)
  | string (s : Option (List UInt8))
  | version (r : VRegion)
  deriving DecidableEq, Repr, Inhabited

/-- The regions of a version variable with constants `cs`. -/
def versionRegions (cs : List (Int × Int × Int)) : List VRegion :=
  let cs := cs.eraseDups
  cs.map .below ++ cs.map .at ++ [.above]

/-- The regions of a string variable with constants `cs`. -/
def stringRegions (cs : List (List UInt8)) : List (Option (List UInt8)) :=
  cs.eraseDups.map some ++ [none]

/-- The regions of a variable. -/
def regions (i : VarInfo) : List Region :=
  match i.kind with
  | .bool => [.bool false, .bool true]
  | .string => (stringRegions i.strings).map .string
  | .version => (versionRegions i.versions).map .version

/-- How every value of a version region compares with constant `c` (`Conditions.Thms`):
the gap below `c₀` lies under every constant `≥ c₀` and over every constant `< c₀`. -/
def compareRegion (r : VRegion) (c : Int × Int × Int) : Ordering :=
  match r with
  | .below c₀ => if compareVersion c₀ c == .gt then .gt else .lt
  | .at c₀ => compareVersion c₀ c
  | .above => .gt

/-! ## Evaluating a condition in a configuration -/

abbrev Config := List (String × Region)

def cmpBool (op : CmpOp) (a b : Bool) : Bool := if op == .eq then a == b else a != b

mutual

/-- A condition's value in a configuration (well-formed conditions; `scan` first). -/
def eval (vs : Vars) (ρ : Config) : Cond → Bool
  | .var v => match ρ.lookup v.desc with | some (.bool b) => b | _ => false
  | .and l => evalAll vs ρ l
  | .or l => evalAny vs ρ l
  | .not c => !eval vs ρ c
  | .string _ | .version .. => false
  | .cmp op a b =>
    let ver (v : Located String) (o : CmpOp) (x : Int × Int × Int) : Bool :=
      match ρ.lookup v.desc with
      | some (.version r) => o.applyOrder (compareRegion r x)
      | _ => false
    let str (v : Located String) (o : CmpOp) (s : List UInt8) : Bool :=
      match ρ.lookup v.desc with
      | some (.string r) => if o == .eq then r == some s else r != some s
      | _ => false
    match a, b with
    | .var v, .version x y z => ver v op (x, y, z)
    | .version x y z, .var v => ver v op.swap (x, y, z)
    | .var v, .string s => str v op s.desc
    | .string s, .var v => str v op.swap s.desc
    | .version x1 y1 z1, .version x2 y2 z2 => op.applyOrder (compareVersion (x1, y1, z1) (x2, y2, z2))
    | .string s1, .string s2 => if op == .eq then s1.desc == s2.desc else s1.desc != s2.desc
    | _, _ => cmpBool op (eval vs ρ a) (eval vs ρ b)

/-- `l.all (eval vs ρ)`. -/
def evalAll (vs : Vars) (ρ : Config) : List Cond → Bool
  | [] => true
  | c :: cs => eval vs ρ c && evalAll vs ρ cs

/-- `l.any (eval vs ρ)`. -/
def evalAny (vs : Vars) (ρ : Config) : List Cond → Bool
  | [] => false
  | c :: cs => eval vs ρ c || evalAny vs ρ cs

end

mutual

/-- The variables a condition reads, in order (with repetitions). -/
def condVars : Cond → List String
  | .var v => [v.desc]
  | .and l => condVarsList l
  | .or l => condVarsList l
  | .not c => condVars c
  | .string _ | .version .. => []
  | .cmp _ a b => condVars a ++ condVars b

def condVarsList : List Cond → List String
  | [] => []
  | c :: cs => condVars c ++ condVarsList cs

end

/-! ## Well-formed conditions and full assignments

`WellFormed vs c` says what `scan` checks of `c`, against the variables `vs` it
collected: every variable has the kind it is used at, and every constant it is compared
with is among the constants recorded for it. `Assigns vs env` says a `-D` environment
gives every variable of `vs` a value of its kind. These are the hypotheses of the
whole-condition completeness theorems (`Conditions.Thms`). -/

/-- `ρ'` extends `ρ`: every variable `ρ` binds (first binding, as `lookup` reads it) has
the same region in `ρ'`. -/
def Config.Extends (ρ ρ' : Config) : Prop := ∀ x r, ρ.lookup x = some r → ρ'.lookup x = some r

/-- A conditional-compilation value's kind. -/
def kindOf : CondValue → Kind
  | .bool _ => .bool
  | .string _ => .string
  | .version .. => .version

inductive WellFormed (vs : Vars) : Cond → Prop where
  | var {v : Located String} {i : VarInfo} :
      vs.lookup v.desc = some i → i.kind = .bool → WellFormed vs (.var v)
  | and {l : List Cond} : (∀ c ∈ l, WellFormed vs c) → WellFormed vs (.and l)
  | or {l : List Cond} : (∀ c ∈ l, WellFormed vs c) → WellFormed vs (.or l)
  | not {c : Cond} : WellFormed vs c → WellFormed vs (.not c)
  | verL {op : CmpOp} {v : Located String} {x y z : Int} {i : VarInfo} :
      vs.lookup v.desc = some i → i.kind = .version → (x, y, z) ∈ i.versions →
      WellFormed vs (.cmp op (.var v) (.version x y z))
  | verR {op : CmpOp} {v : Located String} {x y z : Int} {i : VarInfo} :
      vs.lookup v.desc = some i → i.kind = .version → (x, y, z) ∈ i.versions →
      WellFormed vs (.cmp op (.version x y z) (.var v))
  | strL {op : CmpOp} {v : Located String} {s : Located (List UInt8)} {i : VarInfo} :
      (op = .eq ∨ op = .ne) → vs.lookup v.desc = some i → i.kind = .string →
      s.desc ∈ i.strings → WellFormed vs (.cmp op (.var v) (.string s))
  | strR {op : CmpOp} {v : Located String} {s : Located (List UInt8)} {i : VarInfo} :
      (op = .eq ∨ op = .ne) → vs.lookup v.desc = some i → i.kind = .string →
      s.desc ∈ i.strings → WellFormed vs (.cmp op (.string s) (.var v))
  | verVer {op : CmpOp} {x1 y1 z1 x2 y2 z2 : Int} :
      WellFormed vs (.cmp op (.version x1 y1 z1) (.version x2 y2 z2))
  | strStr {op : CmpOp} {s1 s2 : Located (List UInt8)} :
      (op = .eq ∨ op = .ne) → WellFormed vs (.cmp op (.string s1) (.string s2))
  | bool {op : CmpOp} {a b : Cond} :
      (op = .eq ∨ op = .ne) → isLiteral a = false → isLiteral b = false →
      WellFormed vs a → WellFormed vs b → WellFormed vs (.cmp op a b)

/-- A `-D` environment gives every variable of `vs` a value of its kind. -/
def Assigns (vs : Vars) (env : List (String × CondValue)) : Prop :=
  ∀ x i, vs.lookup x = some i → ∃ v, lookupDefine env x = some v ∧ kindOf v = i.kind

/-- Why the exploration stopped. -/
inductive Exit where
  /-- More region combinations than `budget` to enumerate. -/
  | budget (combinations : Nat)
  /-- More distinct guard outcomes than `cap`. -/
  | cap (outcomes : Nat)
  deriving Repr, Inhabited

/-- The region combination numbered `k` (mixed radix over the variables' regions). -/
def decode (vs : Vars) (k : Nat) : Config :=
  (vs.foldl (fun (acc, k) (x, i) =>
    let rs := regions i
    (acc ++ [(x, rs[k % rs.length]!)], k / rs.length)) ([], k)).1

/-- The number of region combinations: the product of the variables' region counts. -/
def combinations (vs : Vars) : Nat := vs.foldl (fun acc (_, i) => acc * (regions i).length) 1

/-- The guard outcomes of a configuration: `conds` evaluated in order. -/
def outcomes (vs : Vars) (conds : List Cond) (ρ : Config) : List Bool := conds.map (eval vs ρ)

/-- The exploration loop of `configurations` over the combination numbers `ks`: keep a
combination when its outcome vector is new (`seen` holds the vectors kept so far), stop
with `.cap` as soon as more than `cap` are kept. -/
def explore (vs : Vars) (conds : List Cond) (cap : Nat) :
    List Nat → Std.HashSet (List Bool) → Array Config → Except Exit (List Config)
  | [], _, out => .ok out.toList
  | k :: ks, seen, out =>
    let ρ := decode vs k
    let v := outcomes vs conds ρ
    if seen.contains v then explore vs conds cap ks seen out
    else
      let out := out.push ρ
      if out.size > cap then .error (.cap out.size)
      else explore vs conds cap ks (seen.insert v) out

/-- The configurations to type: one region combination per distinct vector of guard
outcomes (`conds` evaluated in order), the first in enumeration order. Region
combinations giving the same outcomes give the same specialization (`Conditions.Thms`,
`apply_eq_of_outcomes`), so one stands for all. At most `budget` combinations are
enumerated and at most `cap` distinct outcome vectors kept; past either, a resource
exit. -/
def configurations (vs : Vars) (conds : List Cond) (cap : Nat := 4096) (budget : Nat := 262144) :
    Except Exit (List Config) :=
  let n := combinations vs
  if n > budget then .error (.budget n)
  else explore vs conds cap (List.range n) {} #[]

/-! ## The module's open conditions: one traversal

`mapModuleM` visits every condition of a module, in source order: conditional fields at
any depth, attribute guards (and attribute values), and statement-level conditionals in
function bodies, global initializers, segment offsets and initializers, and table
initializers. The pipeline collects the open conditions with it (`collect`) and applies a
configuration with it (`apply`), so the two cannot disagree on which conditions there
are. The traversal is total (structural over the syntax), so `collect` and `apply` are
the functions the theorems of `Conditions.Thms` are about. -/

section
variable {M : Type → Type} [Monad M] (g : Cond → M Cond)

/- One structural mutual recursion over the instruction syntax (the auxiliary functions
follow its nested types, as `Relocate` does), so the traversal is total and its equations
hold by definition. -/
mutual

/-- Visit (and rewrite) every condition of an instruction, in source order. -/
def mapInstrM : Instr Loc → M (Instr Loc)
  | .mk d info hints => do return .mk (← mapDescM d) info hints

def mapDescM : InstrDesc Loc → M (InstrDesc Loc)
  | .block x0 x1 x2 => return .block x0 x1 (← mapBlockM x2)
  | .loop x0 x1 x2 => return .loop x0 x1 (← mapBlockM x2)
  | .while_ x0 x1 x2 x3 => return .while_ x0 (← mapInstrM x1) (← mapOptInstrM x2) (← mapBlockM x3)
  | .if_ x0 x1 x2 x3 x4 => return .if_ x0 x1 (← mapInstrM x2) (← mapBlockM x3) (← mapOptBlockM x4)
  | .tryTable x0 x1 x2 x3 => return .tryTable x0 x1 x2 (← mapBlockM x3)
  | .try_ x0 x1 x2 x3 x4 => return .try_ x0 x1 (← mapBlockM x2) (← mapNamedBlocksM x3) (← mapOptBlockM x4)
  | .tryCatch x0 x1 x2 x3 => return .tryCatch x0 x1 (← mapBlockM x2) (← mapArmsM x3)
  | .unreachable => return .unreachable
  | .nop => return .nop
  | .hole => return .hole
  | .null => return .null
  | .get x0 => return .get x0
  | .path x0 x1 => return .path x0 x1
  | .set x0 x1 x2 => return .set x0 x1 (← mapInstrM x2)
  | .tee x0 x1 => return .tee x0 (← mapInstrM x1)
  | .call x0 x1 => return .call (← mapInstrM x0) (← mapInstrsM x1)
  | .tailCall x0 x1 => return .tailCall (← mapInstrM x0) (← mapInstrsM x1)
  | .labelled x0 x1 => return .labelled x0 (← mapInstrM x1)
  | .char x0 => return .char x0
  | .string x0 x1 => return .string x0 x1
  | .int x0 => return .int x0
  | .float x0 => return .float x0
  | .cast x0 x1 => return .cast (← mapInstrM x0) x1
  | .castDesc x0 x1 x2 => return .castDesc (← mapInstrM x0) x1 (← mapInstrM x2)
  | .test x0 x1 => return .test (← mapInstrM x0) x1
  | .nonNull x0 => return .nonNull (← mapInstrM x0)
  | .struct x0 x1 => return .struct x0 (← mapInitsM x1)
  | .structDefault x0 => return .structDefault x0
  | .structDesc x0 x1 => return .structDesc (← mapInstrM x0) (← mapInitsM x1)
  | .structDefaultDesc x0 => return .structDefaultDesc (← mapInstrM x0)
  | .structGet x0 x1 => return .structGet (← mapInstrM x0) x1
  | .getDescriptor x0 => return .getDescriptor (← mapInstrM x0)
  | .structSet x0 x1 x2 => return .structSet (← mapInstrM x0) x1 (← mapInstrM x2)
  | .array x0 x1 x2 => return .array x0 (← mapInstrM x1) (← mapInstrM x2)
  | .arrayDefault x0 x1 => return .arrayDefault x0 (← mapInstrM x1)
  | .arrayFixed x0 x1 => return .arrayFixed x0 (← mapInstrsM x1)
  | .arraySegment x0 x1 x2 x3 => return .arraySegment x0 x1 (← mapInstrM x2) (← mapInstrM x3)
  | .arrayGet x0 x1 => return .arrayGet (← mapInstrM x0) (← mapInstrM x1)
  | .arraySet x0 x1 x2 => return .arraySet (← mapInstrM x0) (← mapInstrM x1) (← mapInstrM x2)
  | .binOp x0 x1 x2 => return .binOp x0 (← mapInstrM x1) (← mapInstrM x2)
  | .unOp x0 x1 => return .unOp x0 (← mapInstrM x1)
  | .let_ x0 x1 => return .let_ x0 (← mapOptInstrM x1)
  | .br x0 x1 => return .br x0 (← mapOptInstrM x1)
  | .brIf x0 x1 => return .brIf x0 (← mapInstrM x1)
  | .brTable x0 x1 => return .brTable x0 (← mapInstrM x1)
  | .dispatch x0 x1 x2 x3 => return .dispatch (← mapInstrM x0) x1 x2 (← mapNamedBlocksM x3)
  | .match_ x0 x1 x2 => return .match_ (← mapInstrM x0) (← mapMatchArmsM x1) (← mapBlockM x2)
  | .brOnNull x0 x1 => return .brOnNull x0 (← mapInstrM x1)
  | .brOnNonNull x0 x1 => return .brOnNonNull x0 (← mapInstrM x1)
  | .brOnCast x0 x1 x2 => return .brOnCast x0 x1 (← mapInstrM x2)
  | .brOnCastFail x0 x1 x2 => return .brOnCastFail x0 x1 (← mapInstrM x2)
  | .brOnCastDescEq x0 x1 x2 x3 => return .brOnCastDescEq x0 x1 (← mapInstrM x2) (← mapInstrM x3)
  | .brOnCastDescEqFail x0 x1 x2 x3 => return .brOnCastDescEqFail x0 x1 (← mapInstrM x2) (← mapInstrM x3)
  | .throw x0 x1 => return .throw x0 (← mapInstrsM x1)
  | .throwRef x0 => return .throwRef (← mapInstrM x0)
  | .contNew x0 x1 => return .contNew x0 (← mapInstrM x1)
  | .contBind x0 x1 x2 => return .contBind x0 x1 (← mapInstrsM x2)
  | .suspend x0 x1 => return .suspend x0 (← mapInstrsM x1)
  | .resume x0 x1 x2 => return .resume x0 x1 (← mapInstrsM x2)
  | .resumeThrow x0 x1 x2 x3 => return .resumeThrow x0 x1 x2 (← mapInstrsM x3)
  | .resumeThrowRef x0 x1 x2 => return .resumeThrowRef x0 x1 (← mapInstrsM x2)
  | .switch x0 x1 x2 => return .switch x0 x1 (← mapInstrsM x2)
  | .on x0 x1 => return .on (← mapInstrM x0) x1
  | .return_ x0 => return .return_ (← mapOptInstrM x0)
  | .sequence x0 => return .sequence (← mapInstrsM x0)
  | .select x0 x1 x2 => return .select (← mapInstrM x0) (← mapInstrM x1) (← mapInstrM x2)
  | .ifAnnotation x0 x1 x2 => return .ifAnnotation (← g x0) (← mapBlockM x1) (← mapOptBlockM x2)

def mapArmM : TryCatchArm Loc → M (TryCatchArm Loc)
  | .mk t r ts b => do return .mk t r ts (← mapBlockM b)

def mapBlockM : Located (List (Instr Loc)) → M (Located (List (Instr Loc)))
  | ⟨is, l⟩ => do return ⟨← mapInstrsM is, l⟩

def mapOptInstrM : Option (Instr Loc) → M (Option (Instr Loc))
  | none => pure none
  | some i => do return some (← mapInstrM i)

def mapOptBlockM : Option (Located (List (Instr Loc))) → M (Option (Located (List (Instr Loc))))
  | none => pure none
  | some b => do return some (← mapBlockM b)

def mapNamedBlocksM :
    List (Ident × Located (List (Instr Loc))) → M (List (Ident × Located (List (Instr Loc))))
  | [] => pure []
  | (x, b) :: bs => do
    let b ← mapBlockM b
    return (x, b) :: (← mapNamedBlocksM bs)

def mapArmsM : List (TryCatchArm Loc) → M (List (TryCatchArm Loc))
  | [] => pure []
  | a :: as => do
    let a ← mapArmM a
    return a :: (← mapArmsM as)

def mapInstrsM : List (Instr Loc) → M (List (Instr Loc))
  | [] => pure []
  | i :: is => do
    let i ← mapInstrM i
    return i :: (← mapInstrsM is)

def mapInitsM : List (Ident × Option (Instr Loc)) → M (List (Ident × Option (Instr Loc)))
  | [] => pure []
  | (x, e) :: fs => do
    let e ← mapOptInstrM e
    return (x, e) :: (← mapInitsM fs)

def mapMatchArmsM :
    List (MatchPattern × Located (List (Instr Loc))) →
      M (List (MatchPattern × Located (List (Instr Loc))))
  | [] => pure []
  | (p, b) :: as => do
    let b ← mapBlockM b
    return (p, b) :: (← mapMatchArmsM as)

end

def mapAttrM (a : Attribute) : M Attribute := do
  return { a with value := ← mapOptInstrM g a.value
                  guard := ← a.guard.mapM fun c => do return ⟨← g c.desc, c.loc⟩ }

def mapAttrsM : List Attribute → M (List Attribute)
  | [] => pure []
  | a :: as => do
    let a ← mapAttrM g a
    return a :: (← mapAttrsM as)

def mapDeclM (d : Located ImportDecl) : M (Located ImportDecl) := do
  return ⟨{ d.desc with attributes := ← mapAttrsM g d.desc.attributes }, d.loc⟩

def mapDeclsM : List (Located ImportDecl) → M (List (Located ImportDecl))
  | [] => pure []
  | d :: ds => do
    let d ← mapDeclM g d
    return d :: (← mapDeclsM ds)

def mapMemDataM : List (MemData Loc) → M (List (MemData Loc))
  | [] => pure []
  | x :: xs => do
    let o ← mapInstrM g x.offset
    return { x with offset := o } :: (← mapMemDataM xs)

def mapDataModeM : DataMode Loc → M (DataMode Loc)
  | .passive => pure .passive
  | .active x o => do return .active x (← mapInstrM g o)

def mapElemModeM : ElemMode Loc → M (ElemMode Loc)
  | .passive => pure .passive
  | .active x o => do return .active x (← mapInstrM g o)

mutual

/-- Visit (and rewrite) every condition of a module field, in source order. A type
definition, a type alias and a module annotation `#![…]` hold none that is visited: the
guards of a module annotation's attributes are not (see `collect`). -/
def mapFieldM : ModuleField Loc → M (ModuleField Loc)
  | .func n t s (l, b) a => do
    let b ← mapInstrsM g b
    return .func n t s (l, b) (← mapAttrsM g a)
  | .global n mu t i a => do
    let i ← mapInstrM g i
    return .global n mu t i (← mapAttrsM g a)
  | .tag n t s a => do return .tag n t s (← mapAttrsM g a)
  | .memory n at_ l p sh d a => do
    let d ← mapMemDataM g d
    return .memory n at_ l p sh d (← mapAttrsM g a)
  | .data n md i a => do
    let md ← mapDataModeM g md
    return .data n md i (← mapAttrsM g a)
  | .table n at_ r l i a => do
    let i ← mapOptInstrM g i
    return .table n at_ r l i (← mapAttrsM g a)
  | .elem n r md i a => do
    let md ← mapElemModeM g md
    let i ← mapInstrsM g i
    return .elem n r md i (← mapAttrsM g a)
  | .import_ md d => do return .import_ md (← mapDeclM g d)
  | .importGroup md ds => do return .importGroup md (← mapDeclsM g ds)
  | .conditional c th el => do
    let c' ← g c
    let th ← mapFieldBlockM th
    return .conditional c' th (← mapOptFieldBlockM el)
  | .type_ r => pure (.type_ r)
  | .typeAlias n t => pure (.typeAlias n t)
  | .moduleAnnotation a => pure (.moduleAnnotation a)

def mapLocatedFieldM : Located (ModuleField Loc) → M (Located (ModuleField Loc))
  | ⟨f, l⟩ => do return ⟨← mapFieldM f, l⟩

def mapLocatedFieldsM : List (Located (ModuleField Loc)) → M (List (Located (ModuleField Loc)))
  | [] => pure []
  | f :: fs => do
    let f ← mapLocatedFieldM f
    return f :: (← mapLocatedFieldsM fs)

def mapFieldBlockM :
    Located (List (Located (ModuleField Loc))) → M (Located (List (Located (ModuleField Loc))))
  | ⟨fs, l⟩ => do return ⟨← mapLocatedFieldsM fs, l⟩

def mapOptFieldBlockM :
    Option (Located (List (Located (ModuleField Loc)))) →
      M (Option (Located (List (Located (ModuleField Loc)))))
  | none => pure none
  | some b => do return some (← mapFieldBlockM b)

end

/-- Visit (and rewrite) every condition of a module, in source order. -/
def mapModuleM (m : Module Loc) : M (Module Loc) := mapLocatedFieldsM g m

end

/-- Every condition of a module, in source order (`mapModuleM`). -/
def collect (m : Module Loc) : List Cond :=
  ((mapModuleM (M := StateM (List Cond)) (fun c => do modify (c :: ·); pure c) m).run []).2.reverse

/-- Rewrite every condition of a module (`mapModuleM`). -/
def mapModule (g : Cond → Cond) (m : Module Loc) : Module Loc :=
  Id.run (mapModuleM (M := Id) (fun c => pure (g c)) m)

/-- The constant form of a condition's value: `.and []` is true, `.or []` false. -/
def constCond (b : Bool) : Cond := if b then .and [] else .or []

/-- `m` with every open condition replaced by its value in configuration `ρ`. -/
def apply (vs : Vars) (ρ : Config) (m : Module Loc) : Module Loc :=
  mapModule (fun c => constCond (eval vs ρ c)) m

/-! ## The occurrences: a total specification of `collect`

`collect m` lists the conditions `mapModuleM` visits (`Conditions.Thms`,
`collect_eq_occModule`): the conditions below, in this order. This is the exact
occurrence domain of the configuration model. It holds every field-level conditional's
condition (at any depth of conditional fields), every statement-level `#[if]` guard in
function bodies, global initializers, memory data offsets, data and element segment
offsets, element initializers and table initializers (at any depth of instructions,
including inside other `#[if]` branches), and the guards of the attributes of functions,
globals, tags, memories, data and element segments, tables and imports, with the
statement-level guards inside those attributes' values. It does not hold the guards of a
module annotation `#![…]`'s attributes. No parsed module has one: the inner-attribute
grammar has no guard (upstream `parser.mly` 877–883 sets `attr_guard = None`, and so does
`Parse`), so the exclusion matters only for a synthesized AST. A guard on an instruction
hint (`#[likely, if(c)]`) is dropped by the parser, as upstream's `hint_of_attr` drops
it, and is not in the AST at all. -/

mutual

def occInstr : Instr Loc → List Cond
  | .mk d _ _ => occDesc d

def occDesc : InstrDesc Loc → List Cond
  | .block _ _ x2 => occBlock x2
  | .loop _ _ x2 => occBlock x2
  | .while_ _ x1 x2 x3 => occInstr x1 ++ occOptInstr x2 ++ occBlock x3
  | .if_ _ _ x2 x3 x4 => occInstr x2 ++ occBlock x3 ++ occOptBlock x4
  | .tryTable _ _ _ x3 => occBlock x3
  | .try_ _ _ x2 x3 x4 => occBlock x2 ++ occNamedBlocks x3 ++ occOptBlock x4
  | .tryCatch _ _ x2 x3 => occBlock x2 ++ occArms x3
  | .unreachable => []
  | .nop => []
  | .hole => []
  | .null => []
  | .get _ => []
  | .path _ _ => []
  | .set _ _ x2 => occInstr x2
  | .tee _ x1 => occInstr x1
  | .call x0 x1 => occInstr x0 ++ occInstrs x1
  | .tailCall x0 x1 => occInstr x0 ++ occInstrs x1
  | .labelled _ x1 => occInstr x1
  | .char _ => []
  | .string _ _ => []
  | .int _ => []
  | .float _ => []
  | .cast x0 _ => occInstr x0
  | .castDesc x0 _ x2 => occInstr x0 ++ occInstr x2
  | .test x0 _ => occInstr x0
  | .nonNull x0 => occInstr x0
  | .struct _ x1 => occInits x1
  | .structDefault _ => []
  | .structDesc x0 x1 => occInstr x0 ++ occInits x1
  | .structDefaultDesc x0 => occInstr x0
  | .structGet x0 _ => occInstr x0
  | .getDescriptor x0 => occInstr x0
  | .structSet x0 _ x2 => occInstr x0 ++ occInstr x2
  | .array _ x1 x2 => occInstr x1 ++ occInstr x2
  | .arrayDefault _ x1 => occInstr x1
  | .arrayFixed _ x1 => occInstrs x1
  | .arraySegment _ _ x2 x3 => occInstr x2 ++ occInstr x3
  | .arrayGet x0 x1 => occInstr x0 ++ occInstr x1
  | .arraySet x0 x1 x2 => occInstr x0 ++ occInstr x1 ++ occInstr x2
  | .binOp _ x1 x2 => occInstr x1 ++ occInstr x2
  | .unOp _ x1 => occInstr x1
  | .let_ _ x1 => occOptInstr x1
  | .br _ x1 => occOptInstr x1
  | .brIf _ x1 => occInstr x1
  | .brTable _ x1 => occInstr x1
  | .dispatch x0 _ _ x3 => occInstr x0 ++ occNamedBlocks x3
  | .match_ x0 x1 x2 => occInstr x0 ++ occMatchArms x1 ++ occBlock x2
  | .brOnNull _ x1 => occInstr x1
  | .brOnNonNull _ x1 => occInstr x1
  | .brOnCast _ _ x2 => occInstr x2
  | .brOnCastFail _ _ x2 => occInstr x2
  | .brOnCastDescEq _ _ x2 x3 => occInstr x2 ++ occInstr x3
  | .brOnCastDescEqFail _ _ x2 x3 => occInstr x2 ++ occInstr x3
  | .throw _ x1 => occInstrs x1
  | .throwRef x0 => occInstr x0
  | .contNew _ x1 => occInstr x1
  | .contBind _ _ x2 => occInstrs x2
  | .suspend _ x1 => occInstrs x1
  | .resume _ _ x2 => occInstrs x2
  | .resumeThrow _ _ _ x3 => occInstrs x3
  | .resumeThrowRef _ _ x2 => occInstrs x2
  | .switch _ _ x2 => occInstrs x2
  | .on x0 _ => occInstr x0
  | .return_ x0 => occOptInstr x0
  | .sequence x0 => occInstrs x0
  | .select x0 x1 x2 => occInstr x0 ++ occInstr x1 ++ occInstr x2
  | .ifAnnotation x0 x1 x2 => [x0] ++ occBlock x1 ++ occOptBlock x2

def occArm : TryCatchArm Loc → List Cond
  | .mk _ _ _ b => occBlock b

def occBlock : Located (List (Instr Loc)) → List Cond
  | ⟨is, _⟩ => occInstrs is

def occOptInstr : Option (Instr Loc) → List Cond
  | none => []
  | some i => occInstr i

def occOptBlock : Option (Located (List (Instr Loc))) → List Cond
  | none => []
  | some b => occBlock b

def occNamedBlocks : List (Ident × Located (List (Instr Loc))) → List Cond
  | [] => []
  | (_, b) :: bs => occBlock b ++ occNamedBlocks bs

def occArms : List (TryCatchArm Loc) → List Cond
  | [] => []
  | a :: as => occArm a ++ occArms as

def occInstrs : List (Instr Loc) → List Cond
  | [] => []
  | i :: is => occInstr i ++ occInstrs is

def occInits : List (Ident × Option (Instr Loc)) → List Cond
  | [] => []
  | (_, e) :: fs => occOptInstr e ++ occInits fs

def occMatchArms : List (MatchPattern × Located (List (Instr Loc))) → List Cond
  | [] => []
  | (_, b) :: as => occBlock b ++ occMatchArms as

end

/-- An attribute's occurrences: those of its value, then its guard. -/
def occAttr (a : Attribute) : List Cond :=
  occOptInstr a.value ++ (a.guard.map (·.desc)).toList

def occAttrs (as : List Attribute) : List Cond := as.flatMap occAttr

def occDecl (d : Located ImportDecl) : List Cond := occAttrs d.desc.attributes

def occDecls (ds : List (Located ImportDecl)) : List Cond := ds.flatMap occDecl

def occMemData (ds : List (MemData Loc)) : List Cond := ds.flatMap (occInstr ·.offset)

def occDataMode : DataMode Loc → List Cond
  | .passive => []
  | .active _ o => occInstr o

def occElemMode : ElemMode Loc → List Cond
  | .passive => []
  | .active _ o => occInstr o

mutual

def occField : ModuleField Loc → List Cond
  | .func _ _ _ (_, b) a => occInstrs b ++ occAttrs a
  | .global _ _ _ i a => occInstr i ++ occAttrs a
  | .tag _ _ _ a => occAttrs a
  | .memory _ _ _ _ _ d a => occMemData d ++ occAttrs a
  | .data _ md _ a => occDataMode md ++ occAttrs a
  | .table _ _ _ _ i a => occOptInstr i ++ occAttrs a
  | .elem _ _ md i a => occElemMode md ++ occInstrs i ++ occAttrs a
  | .import_ _ d => occDecl d
  | .importGroup _ ds => occDecls ds
  | .conditional c th el => c :: occFieldBlock th ++ occOptFieldBlock el
  | .type_ _ => []
  | .typeAlias _ _ => []
  | .moduleAnnotation _ => []

def occLocatedField : Located (ModuleField Loc) → List Cond
  | ⟨f, _⟩ => occField f

def occLocatedFields : List (Located (ModuleField Loc)) → List Cond
  | [] => []
  | f :: fs => occLocatedField f ++ occLocatedFields fs

def occFieldBlock : Located (List (Located (ModuleField Loc))) → List Cond
  | ⟨fs, _⟩ => occLocatedFields fs

def occOptFieldBlock : Option (Located (List (Located (ModuleField Loc)))) → List Cond
  | none => []
  | some b => occFieldBlock b

end

/-- The occurrences of a module's conditions, in source order. -/
def occModule (m : Module Loc) : List Cond := occLocatedFields m

/-! ## Where `collect` and `-D` specialization walk differently

`Preprocess.specialize` (upstream's `Cond_specialize`) does not walk attribute values, data
and element segments (offsets, initializers, attributes), memory data offsets or table
initializers, all of which `mapModuleM` visits; and it walks the guards of a module
annotation's attributes, which `mapModuleM` does not. `occUnwalkedModule m` lists the
conditions in those positions. The bridge between `apply` and `-D` (`Conditions.Thms`)
holds where it is empty. Outside that domain the two ASTs differ
(`Conditions.Bridge.Tests`). In the cases found, `wax` v0.3.0 rejects the module for
another reason (attributes on data and element segments are not allowed; offsets and
initializers must be constant, which a block holding a statement `#[if]` is not; an
annotation's value must be a literal; a module annotation has no guard). The full
compiler rejects the same statement-`#[if]` cases but accepts the segment attributes
(#8272). That is observed on examples, not proved. -/

/-- The conditions in an attribute list's values. -/
def occAttrValues (as : List Attribute) : List Cond := as.flatMap (occOptInstr ·.value)

/-- The guards of a module annotation's attributes. -/
def occAttrGuards (as : List Attribute) : List Cond := as.flatMap fun a => (a.guard.map (·.desc)).toList

mutual

def occUnwalkedField : ModuleField Loc → List Cond
  | .func _ _ _ _ a => occAttrValues a
  | .global _ _ _ _ a => occAttrValues a
  | .tag _ _ _ a => occAttrValues a
  | .memory _ _ _ _ _ d a => occMemData d ++ occAttrValues a
  | .data _ md _ a => occDataMode md ++ occAttrs a
  | .table _ _ _ _ i a => occOptInstr i ++ occAttrValues a
  | .elem _ _ md i a => occElemMode md ++ occInstrs i ++ occAttrs a
  | .import_ _ d => occAttrValues d.desc.attributes
  | .importGroup _ ds => ds.flatMap (occAttrValues ·.desc.attributes)
  | .moduleAnnotation a => occAttrGuards a
  | .conditional _ th el => occUnwalkedFieldBlock th ++ occUnwalkedOptFieldBlock el
  | .type_ _ => []
  | .typeAlias _ _ => []

def occUnwalkedLocatedFields : List (Located (ModuleField Loc)) → List Cond
  | [] => []
  | ⟨f, _⟩ :: fs => occUnwalkedField f ++ occUnwalkedLocatedFields fs

def occUnwalkedFieldBlock : Located (List (Located (ModuleField Loc))) → List Cond
  | ⟨fs, _⟩ => occUnwalkedLocatedFields fs

def occUnwalkedOptFieldBlock : Option (Located (List (Located (ModuleField Loc)))) → List Cond
  | none => []
  | some b => occUnwalkedFieldBlock b

end

/-- The conditions where `collect` and `-D` specialization walk differently. -/
def occUnwalkedModule (m : Module Loc) : List Cond := occUnwalkedLocatedFields m

/-! ## Statement and operand positions

`Preprocess.specialize` walks statement lists with `specInstrs`, which splices the
statements of a selected `#[if]` branch into the enclosing list, and operand positions
with `specOne`, where an `#[if]` is an internal error (in the examples checked the parser
rejects one there; that is not proved for all parsed input).
`OkStmt`/`OkOperand` say every `#[if]` of an instruction sits in a statement position, by
the positions `specDesc` itself walks. -/

mutual

/-- An instruction in a statement position. -/
def OkStmt : Instr Loc → Prop
  | .mk (.ifAnnotation _ t e) _ _ => OkBlock t ∧ OkOptBlock e
  | .mk d _ _ => OkDesc d

/-- An instruction in an operand position: not an `#[if]`. -/
def OkOperand : Instr Loc → Prop
  | .mk (.ifAnnotation ..) _ _ => False
  | .mk d _ _ => OkDesc d

def OkDesc : InstrDesc Loc → Prop
  | .block _ _ block => OkBlock block
  | .loop _ _ block => OkBlock block
  | .while_ _ cond step block => OkOperand cond ∧ OkOptOperand step ∧ OkBlock block
  | .if_ _ _ cond ifBlock elseBlock => OkOperand cond ∧ OkBlock ifBlock ∧ OkOptBlock elseBlock
  | .tryTable _ _ _ block => OkBlock block
  | .try_ _ _ block catches catchAll => OkBlock block ∧ OkNamed catches ∧ OkOptBlock catchAll
  | .tryCatch _ _ block arms => OkBlock block ∧ OkArms arms
  | .set _ _ v => OkOperand v
  | .tee _ v => OkOperand v
  | .labelled _ v => OkOperand v
  | .call t args => OkOperand t ∧ OkOperands args
  | .tailCall t args => OkOperand t ∧ OkOperands args
  | .cast v _ => OkOperand v
  | .castDesc v _ d => OkOperand v ∧ OkOperand d
  | .test v _ => OkOperand v
  | .nonNull v => OkOperand v
  | .struct _ fields => OkInits fields
  | .structDesc d fields => OkOperand d ∧ OkInits fields
  | .structDefaultDesc d => OkOperand d
  | .structGet v _ => OkOperand v
  | .getDescriptor v => OkOperand v
  | .structSet v _ w => OkOperand v ∧ OkOperand w
  | .array _ a b => OkOperand a ∧ OkOperand b
  | .arrayDefault _ v => OkOperand v
  | .arrayFixed _ l => OkOperands l
  | .arraySegment _ _ a b => OkOperand a ∧ OkOperand b
  | .arrayGet a b => OkOperand a ∧ OkOperand b
  | .arraySet a b c => OkOperand a ∧ OkOperand b ∧ OkOperand c
  | .binOp _ a b => OkOperand a ∧ OkOperand b
  | .unOp _ v => OkOperand v
  | .let_ _ body => OkOptOperand body
  | .br _ v => OkOptOperand v
  | .brIf _ v => OkOperand v
  | .brTable _ v => OkOperand v
  | .dispatch index _ _ arms => OkOperand index ∧ OkNamed arms
  | .match_ scrutinee arms default => OkOperand scrutinee ∧ OkMatchArms arms ∧ OkBlock default
  | .brOnNull _ v => OkOperand v
  | .brOnNonNull _ v => OkOperand v
  | .brOnCast _ _ v => OkOperand v
  | .brOnCastFail _ _ v => OkOperand v
  | .brOnCastDescEq _ _ v d => OkOperand v ∧ OkOperand d
  | .brOnCastDescEqFail _ _ v d => OkOperand v ∧ OkOperand d
  | .throw _ args => OkOperands args
  | .throwRef v => OkOperand v
  | .contNew _ v => OkOperand v
  | .contBind _ _ l => OkOperands l
  | .suspend _ l => OkOperands l
  | .resume _ _ l => OkOperands l
  | .resumeThrow _ _ _ l => OkOperands l
  | .resumeThrowRef _ _ l => OkOperands l
  | .switch _ _ l => OkOperands l
  | .on e _ => OkOperand e
  | .return_ v => OkOptOperand v
  | .sequence l => OkStmts l
  | .select c t e => OkOperand c ∧ OkOperand t ∧ OkOperand e
  | .ifAnnotation .. => False
  | .unreachable => True
  | .nop => True
  | .hole => True
  | .null => True
  | .get _ => True
  | .path _ _ => True
  | .char _ => True
  | .string _ _ => True
  | .int _ => True
  | .float _ => True
  | .structDefault _ => True

def OkBlock : Located (List (Instr Loc)) → Prop
  | ⟨is, _⟩ => OkStmts is

def OkOptBlock : Option (Located (List (Instr Loc))) → Prop
  | none => True
  | some b => OkBlock b

def OkOptOperand : Option (Instr Loc) → Prop
  | none => True
  | some i => OkOperand i

def OkStmts : List (Instr Loc) → Prop
  | [] => True
  | i :: is => OkStmt i ∧ OkStmts is

def OkOperands : List (Instr Loc) → Prop
  | [] => True
  | i :: is => OkOperand i ∧ OkOperands is

def OkNamed : List (Ident × Located (List (Instr Loc))) → Prop
  | [] => True
  | (_, b) :: bs => OkBlock b ∧ OkNamed bs

def OkMatchArms : List (MatchPattern × Located (List (Instr Loc))) → Prop
  | [] => True
  | (_, b) :: bs => OkBlock b ∧ OkMatchArms bs

def OkInits : List (Ident × Option (Instr Loc)) → Prop
  | [] => True
  | (_, v) :: fs => OkOptOperand v ∧ OkInits fs

def OkArms : List (TryCatchArm Loc) → Prop
  | [] => True
  | .mk _ _ _ b :: as => OkBlock b ∧ OkArms as

end

/-- Modules whose only conditions are the guards of conditional fields (at any nesting):
every other field holds no condition, and a module annotation has no guarded attribute.
Each guard is `WellFormed`. The domain of the two-step specialization law
(`Conditions.Thms.specialize_compose_fields`). -/
inductive FieldGuards (vs : Vars) : List (Located (ModuleField Loc)) → Prop where
  | nil : FieldGuards vs []
  | plain {f : ModuleField Loc} {loc : Loc} {rest : List (Located (ModuleField Loc))} :
      (∀ c th el, f ≠ .conditional c th el) → occField f = [] → occUnwalkedField f = [] →
      FieldGuards vs rest → FieldGuards vs (⟨f, loc⟩ :: rest)
  | cond {c : Cond} {th : Located (List (Located (ModuleField Loc)))}
      {el : Option (Located (List (Located (ModuleField Loc))))} {loc : Loc}
      {rest : List (Located (ModuleField Loc))} :
      WellFormed vs c → FieldGuards vs th.desc → (∀ b ∈ el, FieldGuards vs b.desc) →
      FieldGuards vs rest → FieldGuards vs (⟨.conditional c th el, loc⟩ :: rest)



/-! ## The owner plan

Upstream's `Cond_plan` (`src/lib-wasm/cond_plan.ml`), over a module's field-level
conditionals, each identified by its field's source span. A **run** walks the
conditionals in stream order, deciding each one it reaches. A branch is **owned** by the
first run that selects it, and each conditional sits directly in a branch owned by some
run (`nodeOwner`, run 0 for a top-level one).

- **Phase A**, the worlds that exist. Run 0, the primary run, starts from `true`. At
  each conditional a run takes the then-branch when its assumption and the condition are
  satisfiable. It queues a run seeded with the other side when that side is a branch (or
  the then-side), no run owns it or has it queued, and the seed is satisfiable. Seeds
  are deduplicated by the configurations they hold.
- **Phase B**, the branches no world reaches, outermost first. A forced run replays the
  decisions of the run owning the enclosing branch, selects the dead branch, and takes
  `else` at every other conditional the owner did not decide.

Satisfiability is decided over `configurations`, which keep one region combination per
distinct outcome vector of the module's conditions. That is exact for the conjunctions
of those conditions that runs build. Upstream deduplicates seeds by BDD identity;
seeds are deduplicated here by the configurations they hold. The two agree when the
BDDs are canonical, which holds for boolean variables. So `Pipeline` uses the plan only
when every variable is boolean, and only for modules without statement-level
conditionals (upstream's `Body` items), which this plan does not model. Upstream's
4096-run limit applies to Phase A only: past it Phase A stops (`truncated`), and Phase
B's forced runs are not counted. The plan does the same. -/

/-- A field-level conditional and the conditionals directly in its branches. -/
inductive Item where
  | cond (key : Loc) (c : Cond) (then_ : List Item) (else_ : Option (List Item))
  /-- A body holding statement-level conditionals (upstream's `Body`): rank 0 for an
  initializer, 1 for a function body. -/
  | body (rank : Nat) (items : List Item)
  deriving Inhabited

/-- The statement-level conditionals in an instruction, in source order
(`instrChildren`), each keyed by its `#[if]` instruction's span. -/
def instrItems (i : Instr Loc) : List Item :=
  match i with
  | .mk (.ifAnnotation c th el) loc _ =>
    [.cond loc c (th.desc.flatMap instrItems) (el.map (·.desc.flatMap instrItems))]
  | .mk d _ _ => (instrChildren d).attach.flatMap fun ⟨c, _⟩ => instrItems c
termination_by sizeOf i
decreasing_by
  · exact Nat.lt_trans (located_list_mem_sizeOf_lt _ ‹_›)
      (instr_ifAnnotation_then_payload_sizeOf_lt _ _ _ _ _)
  · exact Nat.lt_trans (located_list_mem_sizeOf_lt _ ‹_›)
      (instr_ifAnnotation_else_payload_sizeOf_lt _ _ _ _ _ _ ‹_›)
  · exact instrChildren_sizeOf_lt ‹_›

/-- The shape of a module's conditionals, in order (`Typing.plan_shape`): field-level
conditionals with their nested ones, and the bodies holding statement-level ones, a
global's initializer at rank 0 and a function body at rank 1. Other initializers
(tables, segments) are not included; `Pipeline` uses the plan only where they hold no
conditional. -/
partial def items (m : Module Loc) : List Item :=
  m.flatMap fun f => match f.desc with
    | .conditional c th el => [.cond f.loc c (items th.desc) (el.map (items ·.desc))]
    | .func _ _ _ (_, body) _ =>
      match body.flatMap instrItems with | [] => [] | is => [.body 1 is]
    | .global _ _ _ init _ =>
      match instrItems init with | [] => [] | is => [.body 0 is]
    | _ => []

/-- The conditionals directly in a list of items, through the bodies it holds. -/
partial def direct (is : List Item) : List Loc :=
  is.flatMap fun | .cond k .. => [k] | .body _ b => direct b

/-- Every branch, outermost first (`branches`). -/
partial def branches (is : List Item) : List (Loc × Bool) :=
  is.flatMap fun
    | .cond k _ th el => ((k, true) :: branches th) ++ ((el.map fun e => (k, false) :: branches e).getD [])
    | .body _ b => branches b

/-- A run's assumption: the decisions it made, as literals. -/
abbrev Literals := List (Cond × Bool)

structure PlanState where
  decisions : List ((Nat × Loc) × Bool) := []
  owners : List ((Loc × Bool) × Nat) := []
  nodeOwner : List (Loc × Nat) := []
  queue : List Literals := []
  pending : List (Loc × Bool) := []
  deriving Inhabited

/-- The plan: every run's decisions, the owner of each branch, and whether Phase A
reached upstream's 4096-run limit (Phase B's forced runs are not counted). -/
structure Plan where
  runs : Nat
  /-- Phase A's runs, `0` to `seeded - 1`; the runs from `seeded` on are Phase B's forced
  runs. -/
  seeded : Nat
  decisions : List ((Nat × Loc) × Bool)
  owners : List ((Loc × Bool) × Nat)
  truncated : Bool
  deriving Inhabited

/-- Whether some configuration satisfies every literal. -/
def satisfiable (vs : Vars) (configs : List Config) (lits : Literals) : Bool :=
  configs.any fun ρ => lits.all fun (c, b) => eval vs ρ c == b

/-- A seed's key: which configurations satisfy every literal, in order. `plan` skips a
queued seed whose key an earlier run's seed had. -/
def seedKey (vs : Vars) (configs : List Config) (lits : Literals) : List Bool :=
  configs.map fun ρ => lits.all fun (c, b) => eval vs ρ c == b

abbrev PlanM := StateM PlanState

def claim (r : Nat) (k : Loc) (side : Bool) (inside : List Item) : PlanM Unit :=
  modify fun st =>
    if st.owners.any (·.1 == (k, side)) then st
    else { st with owners := st.owners ++ [((k, side), r)]
                   nodeOwner := (direct inside).map (·, r) ++ st.nodeOwner }

/-- The conditionals of `is` a run reaches, in stream order: each decided by
`decide k asm c hasElse`, its selected branch entered; the bodies met are collected,
not entered (`conds`). -/
partial def conds (r : Nat) (decide : Loc → Literals → Cond → Bool → PlanM Bool)
    (asm : Literals) (bodies : List (Nat × List Item)) (is : List Item) :
    PlanM (Literals × List (Nat × List Item)) := do
  let mut asm := asm
  let mut bodies := bodies
  for it in is do
    match it with
    | .cond k c th el =>
      let d ← decide k asm c el.isSome
      modify fun st => { st with decisions := ((r, k), d) :: st.decisions }
      asm := asm ++ [(c, d)]
      let inside := if d then some th else el
      if let some ins := inside then
        claim r k d ins
        (asm, bodies) ← conds r decide asm bodies ins
    | .body rank b => bodies := bodies ++ [(rank, b)]
  return (asm, bodies)

/-- One run (`walk`): the conditionals it reaches, then the bodies it collected, by
rank (stable), with the same assumption. -/
partial def walk (r : Nat) (decide : Loc → Literals → Cond → Bool → PlanM Bool)
    (asm : Literals) (is : List Item) : PlanM Literals := do
  let (asm, bodies) ← conds r decide asm [] is
  let sorted := (bodies.filter (·.1 == 0)) ++ (bodies.filter (·.1 != 0))
  let mut asm := asm
  for (_, b) in sorted do
    asm := (← conds r decide asm [] b).1
  return asm

/-- `Cond_plan.make` (a covering plan) over `is`. -/
def plan (vs : Vars) (configs : List Config) (is : List Item) (maxRuns : Nat := 4096) : Plan := Id.run do
  let sat := satisfiable vs configs
  let key := seedKey vs configs
  let mut st : PlanState := { nodeOwner := (direct is).map (·, 0), queue := [[]] }
  let mut seen : List (List Bool) := []
  let mut runs := 0
  let mut truncated := false
  -- Phase A. Every queued seed is a distinct (branch, side), so the queue is finite.
  for _ in [0:2 * (branches is).length + 2] do
    match st.queue with
    | [] => break
    | seed :: rest =>
      st := { st with queue := rest }
      if seen.contains (key seed) then continue
      if runs ≥ maxRuns then truncated := true; break
      seen := key seed :: seen
      let r := runs
      runs := runs + 1
      let decide (k : Loc) (asm : Literals) (c : Cond) (hasElse : Bool) : PlanM Bool := do
        let d := sat (asm ++ [(c, true)])
        let other := !d
        let s ← get
        if (other || hasElse) && !(s.owners.any (·.1 == (k, other))) && !(s.pending.contains (k, other)) then
          let seed' := asm ++ [(c, other)]
          if sat seed' then
            set { s with pending := (k, other) :: s.pending, queue := s.queue ++ [seed'] }
        return d
      st := ((walk r decide seed is).run st).2
  -- Phase B, outermost first, until every branch with a known parent is owned.
  let seeded := runs
  let all := branches is
  for _ in [0:all.length + 1] do
    let mut progress := false
    for (k, side) in all do
      if st.owners.any (·.1 == (k, side)) then continue
      match st.nodeOwner.lookup k with
      | none => pure ()
      | some parent =>
        progress := true
        let r := runs
        runs := runs + 1
        let dec := st.decisions
        let decide (k' : Loc) (_ : Literals) (_ : Cond) (_ : Bool) : PlanM Bool :=
          pure (if k' == k then side else (dec.lookup (parent, k')).getD false)
        st := ((walk r decide [] is).run st).2
    if !progress then break
  return { runs, seeded, decisions := st.decisions, owners := st.owners, truncated }

/-- A run's selection: its decision at each conditional it reached. -/
def Plan.selection (p : Plan) (r : Nat) (k : Loc) : Option Bool := p.decisions.lookup (r, k)

/-- Whether run `r` is one of Phase B's forced runs: from `seeded` up to, not including,
`runs`. A number past the plan's runs is no run, so it is not forced. -/
def Plan.forced (p : Plan) (r : Nat) : Bool := decide (p.seeded ≤ r ∧ r < p.runs)

/-- The run owning a branch. -/
def Plan.owner (p : Plan) (k : Loc) (side : Bool) : Option Nat := p.owners.lookup (k, side)

/-- Modules whose conditions are guards of conditional fields and statement-level `#[if]`
guards in function bodies and global initializers, each `WellFormed`, with every `#[if]`
in a statement position (`OkStmt`): no attribute is guarded, and other fields hold no
condition. The domain of `Conditions.Thms.specialize_compose_stmts_ok`. -/
inductive StmtGuards (vs : Vars) : List (Located (ModuleField Loc)) → Prop where
  | nil : StmtGuards vs []
  | plain {f : ModuleField Loc} {loc : Loc} {rest : List (Located (ModuleField Loc))} :
      (∀ c th el, f ≠ .conditional c th el) → occField f = [] → occUnwalkedField f = [] →
      StmtGuards vs rest → StmtGuards vs (⟨f, loc⟩ :: rest)
  | func {n : Ident} {t : Option Ident} {sg : Option FuncType} {l : Option Label}
      {body : List (Instr Loc)} {a : List Attribute} {loc : Loc}
      {rest : List (Located (ModuleField Loc))} :
      (∀ c ∈ occInstrs body, WellFormed vs c) → OkStmts body → occAttrs a = [] →
      StmtGuards vs rest → StmtGuards vs (⟨.func n t sg (l, body) a, loc⟩ :: rest)
  | global {n : Ident} {mu : Bool} {t : Option ValType} {init : Instr Loc} {a : List Attribute}
      {loc : Loc} {rest : List (Located (ModuleField Loc))} :
      (∀ c ∈ occInstr init, WellFormed vs c) → OkOperand init → occAttrs a = [] →
      StmtGuards vs rest → StmtGuards vs (⟨.global n mu t init a, loc⟩ :: rest)
  | cond {c : Cond} {th : Located (List (Located (ModuleField Loc)))}
      {el : Option (Located (List (Located (ModuleField Loc))))} {loc : Loc}
      {rest : List (Located (ModuleField Loc))} :
      WellFormed vs c → StmtGuards vs th.desc → (∀ b ∈ el, StmtGuards vs b.desc) →
      StmtGuards vs rest → StmtGuards vs (⟨.conditional c th el, loc⟩ :: rest)

/-- Every attribute guard the walk evaluates is well-formed. -/
def GuardsWF (vs : Vars) (as : List Attribute) : Prop := ∀ c ∈ occAttrGuards as, WellFormed vs c

/-- What a field that is not a conditional needs, by `Preprocess.specField`'s equations:
well-formed guards wherever the walk evaluates one (statement `#[if]` guards in a
function body or global initializer, in statement positions; the guards of the attributes
of functions, globals, tags, memories, tables, imports and module annotations). Data and
element segments, type definitions and aliases, memory data and table initializers, and
attribute values are outside the walk: `specField` returns them as they are, so nothing is
asked of them (and nothing is claimed about their meaning). -/
def FieldWalkOk (vs : Vars) : ModuleField Loc → Prop
  | .func _ _ _ (_, body) a => (∀ c ∈ occInstrs body, WellFormed vs c) ∧ OkStmts body ∧ GuardsWF vs a
  | .global _ _ _ init a => (∀ c ∈ occInstr init, WellFormed vs c) ∧ OkOperand init ∧ GuardsWF vs a
  | .tag _ _ _ a => GuardsWF vs a
  | .memory _ _ _ _ _ _ a => GuardsWF vs a
  | .table _ _ _ _ _ a => GuardsWF vs a
  | .data .. => True
  | .elem .. => True
  | .import_ _ d => GuardsWF vs d.desc.attributes
  | .importGroup _ ds => ∀ d ∈ ds, GuardsWF vs d.desc.attributes
  | .moduleAnnotation a => GuardsWF vs a
  | .type_ _ => True
  | .typeAlias _ _ => True
  | .conditional .. => False

/-- A module profile allowing guarded attributes: conditional fields, and fields meeting
`FieldWalkOk`. The domain of `Conditions.Thms.specialize_compose_attrs_ok`. -/
inductive AttrGuards (vs : Vars) : List (Located (ModuleField Loc)) → Prop where
  | nil : AttrGuards vs []
  | field {f : ModuleField Loc} {loc : Loc} {rest : List (Located (ModuleField Loc))} :
      FieldWalkOk vs f → AttrGuards vs rest → AttrGuards vs (⟨f, loc⟩ :: rest)
  | cond {c : Cond} {th : Located (List (Located (ModuleField Loc)))}
      {el : Option (Located (List (Located (ModuleField Loc))))} {loc : Loc}
      {rest : List (Located (ModuleField Loc))} :
      WellFormed vs c → AttrGuards vs th.desc → (∀ b ∈ el, AttrGuards vs b.desc) →
      AttrGuards vs rest → AttrGuards vs (⟨.conditional c th el, loc⟩ :: rest)

/-- An example member of `FieldGuards`: `#[if(a)] { #[if(b)] { fn f() {} } #[else]
{ fn g() {} } }`, with source locations (`Conditions.Thms.exModule_fieldGuards`). -/
def exModule : Module Loc :=
  let plain (n : String) (l : Loc) : Located (ModuleField Loc) :=
    ⟨.func ⟨n, l⟩ none none (none, []) [], l⟩
  [⟨.conditional (.var ⟨"a", ⟨5, 6⟩⟩)
      ⟨[⟨.conditional (.var ⟨"b", ⟨16, 17⟩⟩) ⟨[plain "f" ⟨21, 31⟩], ⟨19, 33⟩⟩
          (some ⟨[plain "g" ⟨44, 54⟩], ⟨42, 56⟩⟩), ⟨11, 56⟩⟩], ⟨9, 58⟩⟩ none, ⟨0, 58⟩⟩]

/-- The variables of `exModule`. -/
def exVars : Vars := [("a", { kind := .bool }), ("b", { kind := .bool })]

/-- An example member of `StmtGuards`: `fn k() { #[if(a)] { #[if(b)] { nop; } #[else]
{ unreachable; } } }`, with source locations (`Conditions.Thms.exStmtModule_guards`). -/
def exStmtModule : Module Loc :=
  let inner : Instr Loc := .mk (.ifAnnotation (.var ⟨"b", ⟨25, 26⟩⟩)
    ⟨[.mk .nop ⟨30, 33⟩ {}], ⟨28, 36⟩⟩ (some ⟨[.mk .unreachable ⟨46, 57⟩ {}], ⟨44, 60⟩⟩)) ⟨19, 60⟩ {}
  let outer : Instr Loc := .mk (.ifAnnotation (.var ⟨"a", ⟨14, 15⟩⟩) ⟨[inner], ⟨17, 62⟩⟩ none) ⟨9, 62⟩ {}
  [⟨.func ⟨"k", ⟨3, 4⟩⟩ none none (none, [outer]) [], ⟨0, 64⟩⟩]

/-- An example member of `AttrGuards`, with source locations:
`#[export = "f", if(all(a, b))] fn f() { #[if(b)] { nop; } }` and
`#[export = "g", if(not(b))] const g = 1;` (`Conditions.Thms.exAttrModule_guards`). -/
def exAttrModule : Module Loc :=
  let lit (s : String) (l : Loc) : Instr Loc := .mk (.string none s.toUTF8.toList) l {}
  let attr (v : Instr Loc) (g : Cond) (gl sp : Loc) : Attribute :=
    { name := "export", value := some v, guard := some ⟨g, gl⟩, span := sp }
  [⟨.func ⟨"f", ⟨34, 35⟩⟩ none none
      (none, [.mk (.ifAnnotation (.var ⟨"b", ⟨45, 46⟩⟩) ⟨[.mk .nop ⟨50, 53⟩ {}], ⟨48, 56⟩⟩ none) ⟨40, 56⟩ {}])
      [attr (lit "f" ⟨11, 14⟩) (.and [.var ⟨"a", ⟨23, 24⟩⟩, .var ⟨"b", ⟨26, 27⟩⟩]) ⟨16, 28⟩ ⟨0, 29⟩],
    ⟨0, 58⟩⟩,
   ⟨.global ⟨"g", ⟨93, 94⟩⟩ false none (.mk (.int "1") ⟨97, 98⟩ {})
      [attr (lit "g" ⟨70, 73⟩) (.not (.var ⟨"b", ⟨83, 84⟩⟩)) ⟨75, 86⟩ ⟨59, 87⟩],
    ⟨59, 99⟩⟩]
/-- `exAttrModule` specialized under `b := true`: `f`'s `#[if(b)]` statement is decided and
its branch spliced, `f`'s `export` keeps the residual guard `a`, and `g`'s `export`
(guard `not(b)`) is dropped (`Conditions.Thms.exAttrModule_specialized`). -/
def exAttrSpecialized : Module Loc :=
  let lit (s : String) (l : Loc) : Instr Loc := .mk (.string none s.toUTF8.toList) l {}
  [⟨.func ⟨"f", ⟨34, 35⟩⟩ none none (none, [.mk .nop ⟨50, 53⟩ {}])
      [{ name := "export", value := some (lit "f" ⟨11, 14⟩),
         guard := some ⟨.var ⟨"a", ⟨23, 24⟩⟩, ⟨16, 28⟩⟩, span := ⟨0, 29⟩ }],
    ⟨0, 58⟩⟩,
   ⟨.global ⟨"g", ⟨93, 94⟩⟩ false none (.mk (.int "1") ⟨97, 98⟩ {}) [], ⟨59, 99⟩⟩]

/-- Example data for `seedKey`: the four region combinations of `exVars`, listed by hand
(not necessarily in `decode`'s enumeration order). -/
def exConfigs : List Config :=
  [[("a", .bool true), ("b", .bool true)], [("a", .bool true), ("b", .bool false)],
   [("a", .bool false), ("b", .bool true)], [("a", .bool false), ("b", .bool false)]]

/-- Two different seeds holding the same configurations: `a`, and `not(not(a))`. -/
def exSeed₁ : Literals := [(.var ⟨"a", ⟨0, 1⟩⟩, true)]
def exSeed₂ : Literals := [(.not (.not (.var ⟨"a", ⟨8, 9⟩⟩)), true)]

/-- A suffix that cuts the configurations a seed holds: `b`. -/
def exSuffix : Literals := [(.var ⟨"b", ⟨12, 13⟩⟩, true)]

/-- A suffix under which both example seeds are unsatisfiable: `not(a)`. -/
def exSuffixFalse : Literals := [(.var ⟨"a", ⟨16, 17⟩⟩, false)]

end Silmaril.Wasm.Wax.Full.Conditions
