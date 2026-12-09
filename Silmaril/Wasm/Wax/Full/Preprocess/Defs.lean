module

public import Silmaril.Wasm.Wax.Full.Options.Defs
public import Silmaril.Wasm.Wax.Full.Identifier.Defs

@[expose] public section

/-! # Wax conditional specialization (`-D`)

An executable transcription of the `-D`/`--define` preprocessing of Wax `v0.3.0` (commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`):

* `src/lib-wasm/cond_specialize.ml`: `parse_version`, `parse_define`, `of_list` and the partial
  evaluator `eval` (with `eval_and`, `eval_or`, `eval_cmp`, `combine_bool`, `cmp_version` and
  `cmp_string`);
* `src/lib-wax/cond_specialize.ml`: `module_`, the walk that splices out every determined
  `#[if(...)]`/`#[else]` group (statement level `If_annotation`, field level `Conditional`)
  and resolves the per-attribute guards `#[export = "f", if(c)]`.

The driver (`specialize_wax` in `src/bin/main.ml`) runs this right after parsing and only when
at least one `-D` binding is given; with none the module is unchanged (`specialize`).

Differences of presentation, none of which changes which programs are accepted:

* Upstream reports a kind mismatch (a variable bound to a value of the wrong kind) as an error
  diagnostic, keeps the offending sub-condition residual and continues. Any reported error
  makes the driver exit with a failure once the pass ends (`Diagnostic.run`). Here the
  diagnostics are collected and `specialize` returns `.error` with all of their messages,
  separated by newlines. Their order may differ from upstream's, which depends on OCaml's
  unspecified evaluation order of record fields.
* Upstream also returns the byte ranges of the removed branches, used only to drop their
  comments from the pretty-printer's trivia. They are not computed here.
* Upstream asserts (`sone`) that a statement-level conditional never sits in an expression
  position; the parser guarantees it. Such a hand-built tree is reported as an `.error`.
-/

namespace Silmaril.Wasm.Wax.Full

/-! ## Command-line bindings -/

/-- A digit of base at most 16. -/
def ocamlDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- OCaml's `int_of_string_opt` at the native 63-bit `int` width (`parse_intnat` in
`runtime/ints.c`): an optional `-`/`+`, an optional `0x`/`0o`/`0b`/`0u` prefix (either case;
these four are unsigned representations, which wrap modulo `2^63`), then one digit of the base
followed by digits of the base or `_`. -/
def ocamlIntOfString? (s : String) : Option Int :=
  let (neg, cs) : Bool × List Char := match s.toList with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let (base, signed, cs) : Nat × Bool × List Char := match cs with
    | '0' :: c :: r =>
      if c == 'x' || c == 'X' then (16, false, r)
      else if c == 'o' || c == 'O' then (8, false, r)
      else if c == 'b' || c == 'B' then (2, false, r)
      else if c == 'u' || c == 'U' then (10, false, r)
      else (10, true, cs)
    | r => (10, true, r)
  let inBase (c : Char) : Option Nat := (ocamlDigit? c).filter (· < base)
  let step (acc : Option Nat) (c : Char) : Option Nat :=
    acc.bind fun n => if c == '_' then some n else (inBase c).map (n * base + ·)
  match cs with
  | [] => none
  | c :: rest =>
    match (inBase c).bind fun d => rest.foldl step (some d) with
    | none => none
    | some res =>
      let half : Nat := 2 ^ 62
      if signed then
        if (!neg && res ≥ half) || (neg && res > half) then none
        else some (if neg then -(res : Int) else res)
      else if res ≥ 2 ^ 63 then none
      else
        -- Negate, then read the 63-bit pattern as a signed integer.
        let w : Nat := (if neg then 2 ^ 63 - res else res) % 2 ^ 63
        some (if w ≥ half then (w : Int) - 2 ^ 63 else w)

/-- `parse_version`: exactly three `.`-separated non-negative OCaml integers. -/
def parseVersion? (v : String) : Option (Nat × Nat × Nat) :=
  match v.splitOn "." with
  | [a, b, c] =>
    match ocamlIntOfString? a, ocamlIntOfString? b, ocamlIntOfString? c with
    | some a, some b, some c =>
      if 0 ≤ a && 0 ≤ b && 0 ≤ c then some (a.toNat, b.toNat, c.toNat) else none
    | _, _, _ => none
  | _ => none

/-- `parse_define`: one `-D` argument, `name` or `name=value` (split at the first `=`), as
bytes. A bare name, or the value `true`, binds `true`; `false` binds `false`; a version `N.N.N`
binds a version; anything else binds the value's bytes. The name must be a valid Wax identifier
(so valid UTF-8). A value that is not valid UTF-8 is never a version or a boolean, since
`int_of_string` accepts only ASCII. -/
def parseDefineBytes (arg : List UInt8) : Except String (String × CondValue) :=
  let eq : UInt8 := 0x3D
  let (nameB, value) := match arg.idxOf? eq with
    | some i => (arg.take i, some (arg.drop (i + 1)))
    | none => (arg, none)
  match String.fromUTF8? (ByteArray.mk nameB.toArray) with
  | none => .error "the variable name is not a valid Wax identifier"
  | some name =>
    if name == "" then .error "empty variable name"
    else if !Identifier.isValid name then
      .error s!"'{name}' is not a valid variable name (a Wax identifier)"
    else
      let v : CondValue := match value with
        | none => .bool true
        | some vb =>
          match String.fromUTF8? (ByteArray.mk vb.toArray) with
          | some "true" => .bool true
          | some "false" => .bool false
          | some v =>
            match parseVersion? v with
            | some (a, b, c) => .version a b c
            | none => .string vb
          | none => .string vb
      .ok (name, v)

/-- `parseDefineBytes` on the UTF-8 encoding of a Lean string. -/
def parseDefine (s : String) : Except String (String × CondValue) :=
  parseDefineBytes s.toUTF8.toList

/-- `of_list` followed by `M.find_opt`: the last binding of a name wins. -/
def lookupDefine (env : List (String × CondValue)) (x : String) : Option CondValue :=
  env.foldl (fun acc (k, v) => if k == x then some v else acc) none

/-! ## Partial evaluation of conditions -/

/-- `Cond_specialize.result`. -/
inductive CondResult where
  | true_
  | false_
  | residual (c : Cond)
  deriving BEq, Repr, Inhabited

/-- The evaluator's diagnostics: error messages in report order. -/
abbrev CondM := StateM (Array String)

/-- `report`. -/
def condReport (msg : String) : CondM Unit := modify (·.push msg)

/-- `swap_op`. -/
def CmpOp.swap : CmpOp → CmpOp
  | .le => .ge | .ge => .le | .lt => .gt | .gt => .lt | .eq => .eq | .ne => .ne

/-- `apply_order op c`, on the sign of an OCaml `compare`. -/
def CmpOp.applyOrder (op : CmpOp) (c : Ordering) : Bool :=
  match op with
  | .eq => c == .eq
  | .ne => c != .eq
  | .lt => c == .lt
  | .le => c != .gt
  | .gt => c == .gt
  | .ge => c != .lt

/-- `is_literal`. -/
def Cond.isLiteral : Cond → Bool
  | .version .. | .string _ => true
  | _ => false

/-- `bool`. -/
def CondResult.ofBool (b : Bool) : CondResult := if b then .true_ else .false_

/-- OCaml's structural `compare` on version triples (lexicographic). -/
def compareVersion (a b : Int × Int × Int) : Ordering :=
  (compare a.1 b.1).then ((compare a.2.1 b.2.1).then (compare a.2.2 b.2.2))

/-- Negate a result (`neg` in `combine_bool`). -/
def CondResult.neg : CondResult → CondResult
  | .true_ => .false_
  | .false_ => .true_
  | .residual c => .residual (.not c)

/-- `combine_bool`: `=`/`!=` between two boolean sub-conditions. -/
def combineBool (op : CmpOp) (ra rb : CondResult) : CondResult :=
  match ra, rb with
  | .true_, _ => if op == .eq then rb else rb.neg
  | .false_, _ => if op == .eq then rb.neg else rb
  | _, .true_ => if op == .eq then ra else ra.neg
  | _, .false_ => if op == .eq then ra.neg else ra
  | .residual ca, .residual cb => .residual (.cmp op ca cb)

/-- `cmp_version`. -/
def cmpVersion (env : List (String × CondValue)) (whole : Cond) (v : Located String)
    (op : CmpOp) (ver : Int × Int × Int) : CondM CondResult :=
  match lookupDefine env v.desc with
  | some (.version a b c) =>
    pure (.ofBool (op.applyOrder (compareVersion ((a : Int), (b : Int), (c : Int)) ver)))
  | some (.bool _) | some (.string _) => do
    condReport s!"Variable ${v.desc} is not set to a version but compared with one here."
    pure (.residual whole)
  | none => pure (.residual whole)

/-- `cmp_string`. String ordering is ill-formed and left residual. OCaml compares the bytes of
the `-D` value with the bytes of the literal. -/
def cmpString (env : List (String × CondValue)) (whole : Cond) (v : Located String)
    (op : CmpOp) (s : List UInt8) : CondM CondResult :=
  match lookupDefine env v.desc with
  | some (.string s') =>
    match op with
    | .eq => pure (.ofBool (s' == s))
    | .ne => pure (.ofBool (s' != s))
    | _ => pure (.residual whole)
  | some (.bool _) | some (.version ..) => do
    condReport s!"Variable ${v.desc} is not set to a string but compared with one here."
    pure (.residual whole)
  | none => pure (.residual whole)

/-- The literal cases of `eval_cmp` (a variable against a version or string, or two
literals); `none` for the remaining case, handled in `evalCondM`. -/
def evalCmpLit (env : List (String × CondValue)) (whole : Cond) (op : CmpOp) :
    Cond → Cond → Option (CondM CondResult)
  | .var v, .version x y z => some (cmpVersion env whole v op (x, y, z))
  | .version x y z, .var v => some (cmpVersion env whole v op.swap (x, y, z))
  | .var v, .string s => some (cmpString env whole v op s.desc)
  | .string s, .var v => some (cmpString env whole v op.swap s.desc)
  | .version x1 y1 z1, .version x2 y2 z2 =>
    some (pure (.ofBool (op.applyOrder (compareVersion (x1, y1, z1) (x2, y2, z2)))))
  | .string s1, .string s2 =>
    match op with
    | .eq => some (pure (.ofBool (s1.desc == s2.desc)))
    | .ne => some (pure (.ofBool (s1.desc != s2.desc)))
    | _ => some (pure (.residual whole))
  | _, _ => none

mutual

/-- `eval`: partially evaluate a condition. Unbound variables stay residual; bound ones are
substituted and the condition constant-folded. -/
def evalCondM (env : List (String × CondValue)) : Cond → CondM CondResult
  | .var v =>
    match lookupDefine env v.desc with
    | some (.bool b) => pure (.ofBool b)
    | some (.version ..) | some (.string _) => do
      condReport
        s!"Variable ${v.desc} is set to a non-boolean value but used as a boolean here."
      pure (.residual (.var v))
    | none => pure (.residual (.var v))
  | .and l => evalAnd env [] l
  | .or l => evalOr env [] l
  | .not e => do
    match ← evalCondM env e with
    | .true_ => pure .false_
    | .false_ => pure .true_
    | .residual c => pure (.residual (.not c))
  | .cmp op a b =>
    match evalCmpLit env (.cmp op a b) op a b with
    | some r => r
    | none =>
      -- `eval_cmp`'s last case: `=`/`!=` between two boolean sub-conditions. The right
      -- operand is evaluated first, as OCaml evaluates the arguments of
      -- `combine_bool op (eval a) (eval b)` right to left (this only orders diagnostics).
      if (op == .eq || op == .ne) && !a.isLiteral && !b.isLiteral then do
        let rb ← evalCondM env b
        let ra ← evalCondM env a
        pure (combineBool op ra rb)
      else pure (.residual (.cmp op a b))
  | .string s => pure (.residual (.string s))
  | .version x y z => pure (.residual (.version x y z))

/-- `eval_and`; `acc` holds the residual conjuncts so far, reversed. -/
def evalAnd (env : List (String × CondValue)) (acc : List Cond) : List Cond → CondM CondResult
  | [] =>
    match acc.reverse with
    | [] => pure .true_
    | [x] => pure (.residual x)
    | xs => pure (.residual (.and xs))
  | c :: rest => do
    match ← evalCondM env c with
    | .false_ => pure .false_
    | .true_ => evalAnd env acc rest
    | .residual c' => evalAnd env (c' :: acc) rest

/-- `eval_or`; `acc` holds the residual disjuncts so far, reversed. -/
def evalOr (env : List (String × CondValue)) (acc : List Cond) : List Cond → CondM CondResult
  | [] =>
    match acc.reverse with
    | [] => pure .false_
    | [x] => pure (.residual x)
    | xs => pure (.residual (.or xs))
  | c :: rest => do
    match ← evalCondM env c with
    | .true_ => pure .true_
    | .false_ => evalOr env acc rest
    | .residual c' => evalOr env (c' :: acc) rest

end

/-- `eval` with its diagnostics: `.error` (all messages, newline-separated) if any was
reported, since upstream then fails the compilation. -/
def evalCond (env : List (String × CondValue)) (c : Cond) : Except String CondResult :=
  let (r, diags) := (evalCondM env c).run #[]
  if diags.isEmpty then .ok r else .error ("\n".intercalate diags.toList)

/-! ## Splicing conditionals out of a module -/

/-- The walk's monad: evaluator diagnostics, and an internal failure for a conditional found
in an expression position (upstream's `assert false` in `sone`). -/
abbrev SpecM := StateT (Array String) (Except String)

/-- Run `eval` inside the walk. -/
def specEval (env : List (String × CondValue)) (c : Cond) : SpecM CondResult := do
  let (r, diags) := (evalCondM env c).run (← get)
  set diags
  pure r

mutual

/-- `sinstrs`: specialize a statement list, splicing determined conditionals in place. -/
def specInstrs (env : List (String × CondValue)) : List (Instr Loc) → SpecM (List (Instr Loc))
  | [] => pure []
  | i :: rest => do
    let x ← specInstr env i
    let xs ← specInstrs env rest
    pure (x ++ xs)

/-- `sinstr`. -/
def specInstr (env : List (String × CondValue)) : Instr Loc → SpecM (List (Instr Loc))
  | .mk (.ifAnnotation cond thenBody elseBody) info hints => do
    match ← specEval env cond with
    | .true_ => specBodyInstrs env thenBody
    | .false_ =>
      match elseBody with
      | some e => specBodyInstrs env e
      | none => pure []
    | .residual cond => do
      let t ← specBody env thenBody
      let e ← specBodyOpt env elseBody
      pure [.mk (.ifAnnotation cond t e) info hints]
  | .mk desc info hints => do
    let d ← specDesc env desc
    pure [.mk d info hints]

/-- `sone`: an expression position, where a statement-level conditional cannot appear. -/
def specOne (env : List (String × CondValue)) : Instr Loc → SpecM (Instr Loc)
  | .mk (.ifAnnotation ..) _ _ =>
    throw "internal error: a conditional annotation in an expression position"
  | .mk desc info hints => do
    let d ← specDesc env desc
    pure (.mk d info hints)

/-- `Option.map sone`. -/
def specOneOpt (env : List (String × CondValue)) :
    Option (Instr Loc) → SpecM (Option (Instr Loc))
  | none => pure none
  | some i => do pure (some (← specOne env i))

/-- `List.map sone`. -/
def specOnes (env : List (String × CondValue)) : List (Instr Loc) → SpecM (List (Instr Loc))
  | [] => pure []
  | i :: rest => do
    let x ← specOne env i
    let xs ← specOnes env rest
    pure (x :: xs)

/-- The statements of a located body, specialized (the body's location is dropped, as when
upstream splices a branch). -/
def specBodyInstrs (env : List (String × CondValue)) :
    Located (List (Instr Loc)) → SpecM (List (Instr Loc))
  | ⟨l, _⟩ => specInstrs env l

/-- A located block body. -/
def specBody (env : List (String × CondValue)) :
    Located (List (Instr Loc)) → SpecM (Located (List (Instr Loc)))
  | ⟨l, loc⟩ => do pure ⟨← specInstrs env l, loc⟩

/-- An optional located block body. -/
def specBodyOpt (env : List (String × CondValue)) :
    Option (Located (List (Instr Loc))) → SpecM (Option (Located (List (Instr Loc))))
  | none => pure none
  | some b => do pure (some (← specBody env b))

/-- Labelled bodies (`try_legacy` catches, `dispatch` arms). -/
def specLabelledBodies (env : List (String × CondValue)) :
    List (Ident × Located (List (Instr Loc))) →
      SpecM (List (Ident × Located (List (Instr Loc))))
  | [] => pure []
  | (x, b) :: rest => do
    let b ← specBody env b
    let rest ← specLabelledBodies env rest
    pure ((x, b) :: rest)

/-- `match` arms. -/
def specMatchArms (env : List (String × CondValue)) :
    List (MatchPattern × Located (List (Instr Loc))) →
      SpecM (List (MatchPattern × Located (List (Instr Loc))))
  | [] => pure []
  | (p, b) :: rest => do
    let b ← specBody env b
    let rest ← specMatchArms env rest
    pure ((p, b) :: rest)

/-- Struct field initializers (`Option.map sone`). -/
def specStructFields (env : List (String × CondValue)) :
    List (Ident × Option (Instr Loc)) → SpecM (List (Ident × Option (Instr Loc)))
  | [] => pure []
  | (x, v) :: rest => do
    let v ← specOneOpt env v
    let rest ← specStructFields env rest
    pure ((x, v) :: rest)

/-- Structured `try … catch { … }` arms. -/
def specArms (env : List (String × CondValue)) :
    List (TryCatchArm Loc) → SpecM (List (TryCatchArm Loc))
  | [] => pure []
  | .mk tag ref types body :: rest => do
    let body ← specBody env body
    let rest ← specArms env rest
    pure (.mk tag ref types body :: rest)

/-- `sdesc`: recurse into every nested instruction. -/
def specDesc (env : List (String × CondValue)) : InstrDesc Loc → SpecM (InstrDesc Loc)
  | .block label typ block => do pure (.block label typ (← specBody env block))
  | .loop label typ block => do pure (.loop label typ (← specBody env block))
  | .while_ label cond step block => do
    let cond ← specOne env cond
    let step ← specOneOpt env step
    pure (.while_ label cond step (← specBody env block))
  | .if_ label typ cond ifBlock elseBlock => do
    let cond ← specOne env cond
    let ifBlock ← specBody env ifBlock
    pure (.if_ label typ cond ifBlock (← specBodyOpt env elseBlock))
  | .tryTable label typ catches block => do
    pure (.tryTable label typ catches (← specBody env block))
  | .try_ label typ block catches catchAll => do
    let block ← specBody env block
    let catches ← specLabelledBodies env catches
    pure (.try_ label typ block catches (← specBodyOpt env catchAll))
  | .tryCatch label typ block arms => do
    let block ← specBody env block
    pure (.tryCatch label typ block (← specArms env arms))
  | .set x op v => do pure (.set x op (← specOne env v))
  | .tee x v => do pure (.tee x (← specOne env v))
  | .labelled l v => do pure (.labelled l (← specOne env v))
  | .call t args => do
    let t ← specOne env t
    pure (.call t (← specOnes env args))
  | .tailCall t args => do
    let t ← specOne env t
    pure (.tailCall t (← specOnes env args))
  | .cast v t => do pure (.cast (← specOne env v) t)
  | .castDesc v n d => do
    let v ← specOne env v
    pure (.castDesc v n (← specOne env d))
  | .test v t => do pure (.test (← specOne env v) t)
  | .nonNull v => do pure (.nonNull (← specOne env v))
  | .struct t fields => do pure (.struct t (← specStructFields env fields))
  | .structDesc d fields => do
    let d ← specOne env d
    pure (.structDesc d (← specStructFields env fields))
  | .structDefaultDesc d => do pure (.structDefaultDesc (← specOne env d))
  | .structGet v f => do pure (.structGet (← specOne env v) f)
  | .getDescriptor v => do pure (.getDescriptor (← specOne env v))
  | .structSet v f w => do
    let v ← specOne env v
    pure (.structSet v f (← specOne env w))
  | .array t a b => do
    let a ← specOne env a
    pure (.array t a (← specOne env b))
  | .arrayDefault t v => do pure (.arrayDefault t (← specOne env v))
  | .arrayFixed t l => do pure (.arrayFixed t (← specOnes env l))
  | .arraySegment t d a b => do
    let a ← specOne env a
    pure (.arraySegment t d a (← specOne env b))
  | .arrayGet a b => do
    let a ← specOne env a
    pure (.arrayGet a (← specOne env b))
  | .arraySet a b c => do
    let a ← specOne env a
    let b ← specOne env b
    pure (.arraySet a b (← specOne env c))
  | .binOp op a b => do
    let a ← specOne env a
    pure (.binOp op a (← specOne env b))
  | .unOp op v => do pure (.unOp op (← specOne env v))
  | .let_ bs body => do pure (.let_ bs (← specOneOpt env body))
  | .br l v => do pure (.br l (← specOneOpt env v))
  | .brIf l v => do pure (.brIf l (← specOne env v))
  | .brTable ls v => do pure (.brTable ls (← specOne env v))
  | .dispatch index cases default arms => do
    let index ← specOne env index
    pure (.dispatch index cases default (← specLabelledBodies env arms))
  | .match_ scrutinee arms default => do
    let scrutinee ← specOne env scrutinee
    let arms ← specMatchArms env arms
    pure (.match_ scrutinee arms (← specBody env default))
  | .brOnNull l v => do pure (.brOnNull l (← specOne env v))
  | .brOnNonNull l v => do pure (.brOnNonNull l (← specOne env v))
  | .brOnCast l t v => do pure (.brOnCast l t (← specOne env v))
  | .brOnCastFail l t v => do pure (.brOnCastFail l t (← specOne env v))
  | .brOnCastDescEq l n v d => do
    let v ← specOne env v
    pure (.brOnCastDescEq l n v (← specOne env d))
  | .brOnCastDescEqFail l n v d => do
    let v ← specOne env v
    pure (.brOnCastDescEqFail l n v (← specOne env d))
  | .throw t args => do pure (.throw t (← specOnes env args))
  | .throwRef v => do pure (.throwRef (← specOne env v))
  | .contNew ct v => do pure (.contNew ct (← specOne env v))
  | .contBind s d l => do pure (.contBind s d (← specOnes env l))
  | .suspend t l => do pure (.suspend t (← specOnes env l))
  | .resume ct h l => do pure (.resume ct h (← specOnes env l))
  | .resumeThrow ct t h l => do pure (.resumeThrow ct t h (← specOnes env l))
  | .resumeThrowRef ct h l => do pure (.resumeThrowRef ct h (← specOnes env l))
  | .switch ct t l => do pure (.switch ct t (← specOnes env l))
  | .on e h => do pure (.on (← specOne env e) h)
  | .return_ v => do pure (.return_ (← specOneOpt env v))
  | .sequence l => do pure (.sequence (← specInstrs env l))
  | .select c t e => do
    let c ← specOne env c
    let t ← specOne env t
    pure (.select c t (← specOne env e))
  | .ifAnnotation .. =>
    throw "internal error: a conditional annotation reached the expression walk"
  | .unreachable => pure .unreachable
  | .nop => pure .nop
  | .hole => pure .hole
  | .null => pure .null
  | .get x => pure (.get x)
  | .path x y => pure (.path x y)
  | .char c => pure (.char c)
  | .string t b => pure (.string t b)
  | .int t => pure (.int t)
  | .float t => pure (.float t)
  | .structDefault t => pure (.structDefault t)

end

/-- `sattrs`: resolve per-attribute guards. A true guard is dropped (the attribute stays), a
false one drops the attribute, an undetermined one is kept, simplified. -/
def specAttrs (env : List (String × CondValue)) : List Attribute → SpecM (List Attribute)
  | [] => pure []
  | a :: rest => do
    let a' : Option Attribute ← match a.guard with
      | none => pure (some a)
      | some g => do
        match ← specEval env g.desc with
        | .true_ => pure (some { a with guard := none })
        | .false_ => pure none
        | .residual c => pure (some { a with guard := some ⟨c, g.loc⟩ })
    let rest ← specAttrs env rest
    pure (a'.toList ++ rest)

/-- `sdecl`. -/
def specDecl (env : List (String × CondValue)) (d : Located ImportDecl) :
    SpecM (Located ImportDecl) := do
  pure ⟨{ d.desc with attributes := ← specAttrs env d.desc.attributes }, d.loc⟩

mutual

/-- `sfields`. -/
def specFields (env : List (String × CondValue)) :
    List (Located (ModuleField Loc)) → SpecM (List (Located (ModuleField Loc)))
  | [] => pure []
  | f :: rest => do
    let x ← specField env f
    let xs ← specFields env rest
    pure (x ++ xs)

/-- `sfield`. Data, element, type and alias fields, memory data and table initializers are not
walked, as upstream. -/
def specField (env : List (String × CondValue)) :
    Located (ModuleField Loc) → SpecM (List (Located (ModuleField Loc)))
  | ⟨.conditional cond thenFields elseFields, loc⟩ => do
    match ← specEval env cond with
    | .true_ => specFieldsBody env thenFields
    | .false_ =>
      match elseFields with
      | some e => specFieldsBody env e
      | none => pure []
    | .residual cond => do
      let t ← specFieldsLocated env thenFields
      let e ← specFieldsOpt env elseFields
      pure [⟨.conditional cond t e, loc⟩]
  | ⟨.func name typ sign (lbl, instrs) attributes, loc⟩ => do
    let instrs ← specInstrs env instrs
    pure [⟨.func name typ sign (lbl, instrs) (← specAttrs env attributes), loc⟩]
  | ⟨.global name mutable typ init attributes, loc⟩ => do
    let init ← specOne env init
    pure [⟨.global name mutable typ init (← specAttrs env attributes), loc⟩]
  | ⟨.tag name typ sign attributes, loc⟩ => do
    pure [⟨.tag name typ sign (← specAttrs env attributes), loc⟩]
  | ⟨.memory name addr lim ps sh data attributes, loc⟩ => do
    pure [⟨.memory name addr lim ps sh data (← specAttrs env attributes), loc⟩]
  | ⟨.table name addr rt lim init attributes, loc⟩ => do
    pure [⟨.table name addr rt lim init (← specAttrs env attributes), loc⟩]
  | ⟨.import_ m decl, loc⟩ => do pure [⟨.import_ m (← specDecl env decl), loc⟩]
  | ⟨.importGroup m decls, loc⟩ => do
    pure [⟨.importGroup m (← decls.mapM (specDecl env)), loc⟩]
  | ⟨.moduleAnnotation attrs, loc⟩ => do
    pure [⟨.moduleAnnotation (← specAttrs env attrs), loc⟩]
  | ⟨.type_ r, loc⟩ => pure [⟨.type_ r, loc⟩]
  | ⟨.typeAlias n t, loc⟩ => pure [⟨.typeAlias n t, loc⟩]
  | ⟨.data n mode init attributes, loc⟩ => pure [⟨.data n mode init attributes, loc⟩]
  | ⟨.elem n rt mode init attributes, loc⟩ => pure [⟨.elem n rt mode init attributes, loc⟩]

/-- The fields of a located branch, specialized and spliced. -/
def specFieldsBody (env : List (String × CondValue)) :
    Located (List (Located (ModuleField Loc))) → SpecM (List (Located (ModuleField Loc)))
  | ⟨l, _⟩ => specFields env l

/-- A located branch, specialized in place. -/
def specFieldsLocated (env : List (String × CondValue)) :
    Located (List (Located (ModuleField Loc))) →
      SpecM (Located (List (Located (ModuleField Loc))))
  | ⟨l, loc⟩ => do pure ⟨← specFields env l, loc⟩

/-- An optional `#[else]` field list. -/
def specFieldsOpt (env : List (String × CondValue)) :
    Option (Located (List (Located (ModuleField Loc)))) →
      SpecM (Option (Located (List (Located (ModuleField Loc)))))
  | none => pure none
  | some b => do pure (some (← specFieldsLocated env b))

end

/-- `Cond_specialize.module_` under the `-D` bindings `env` (command-line order, last wins), as
the driver applies it: the identity when there are no bindings. -/
def specialize (env : List (String × CondValue)) (m : Module Loc) :
    Except String (Module Loc) :=
  if env.isEmpty then .ok m
  else do
    let (m, diags) ← (specFields env m).run #[]
    if diags.isEmpty then .ok m else .error ("\n".intercalate diags.toList)

end Silmaril.Wasm.Wax.Full
