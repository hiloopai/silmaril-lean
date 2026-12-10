module

public import Silmaril.Computability.Pds.Grammar.Thms

/-!
# Work-stack machinery, and a validator for the query-root scope

[The grammar compiler](../Grammar/Defs.lean) reads the encoded query and leaves a known
configuration behind. Checking anything **semantic** about what was read needs machine-level
work the decoder never had to do: moving tallies between stacks, comparing serialized indices,
and scanning a declared list for a key. This module builds that machinery — the same
operations a saturation machine will need — and uses it in a real validator.

## The operations

Each is a statement builder over an arbitrary label type, with an exact transition count and a
**frame theorem** (what it leaves every other stack):

* `copyStmt src dst` moves the ticks of one counter onto another, one per transition;
* `dupStmt src d₁ d₂` moves them onto **two** counters at once, so a key can be compared and
  restored;
* `clearStmt d` empties a counter;
* `eqStmt a b` pops two counters in lockstep and branches on whether they had equal height —
  this is equality of serialized indices, and used twice (index and tag) it respects the
  `l`/`r` tag of `Encode.encState`;
* `restoreStmt` moves the echoed output back onto the input stack, restoring the order of the
  bits the decoder consumed — the stage a second traversal starts with;
* `tagSecondTally d` is `Grammar.tagSecond` with a tick recorded for the `r` tag, so reading a
  serialized state leaves its tag and index as tallies.

## The validator

`scopeProgram` decides, on bits, the conjunct **"the queried state is one of the declared
states"** — `Checker.valid`'s root-scope condition — for input of the shape
`Encode.encState x ++ Encode.encListWith Encode.encState ss`:

1. read `x` with the tallying state field: its index lands on `key`, its tag on `keyTag`;
2. read the list's length prefix onto counter `c0`, then for each element:
   tally it onto `item`/`itemTag`, duplicate the key onto `aux` (to compare) and `bak` (to
   restore), restore the key, compare index and tag, record a match on `flag`, clear the
   leftovers, and return to the loop;
3. accept iff the input is exhausted **and** `flag` is nonempty.

So acceptance is `scopeOk`: a complete encoding whose index is in the list. Rejection
distinguishes the two failure modes — a malformed encoding fails inside a field, a
well-formed-but-out-of-scope input fails at the flag check.

**This is validation, not solving.** It decides one conjunct of
[the encoded checker's](../Checker/Defs.lean) `valid`; it does not check the others and does
not decide reachability. See
[docs/projects/computability/pds-work-stacks.md](../../../../docs/projects/computability/pds-work-stacks.md).
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Work

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Turing

/-! ## The work-stack statements -/

section Stmts

variable {Λ : Type}

/-- Move the ticks of counter `src` onto counter `dst`, one per transition, then continue. -/
def copyStmt (src dst : Ctr) (again cont : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop (.ctr src)
    (fun _ v => match v with
      | none => .accept
      | some _ => .start)
    (TM2.Stmt.branch (fun s => s == .accept)
      (TM2.Stmt.load (fun _ => St.start) (TM2.Stmt.goto fun _ => cont))
      (TM2.Stmt.push (.ctr dst) (fun _ => ()) (TM2.Stmt.goto fun _ => again)))

/-- Move the ticks of `src` onto **both** `d₁` and `d₂`. -/
def dupStmt (src d₁ d₂ : Ctr) (again cont : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop (.ctr src)
    (fun _ v => match v with
      | none => .accept
      | some _ => .start)
    (TM2.Stmt.branch (fun s => s == .accept)
      (TM2.Stmt.load (fun _ => St.start) (TM2.Stmt.goto fun _ => cont))
      (TM2.Stmt.push (.ctr d₁) (fun _ => ())
        (TM2.Stmt.push (.ctr d₂) (fun _ => ()) (TM2.Stmt.goto fun _ => again))))

/-- Empty a counter. -/
def clearStmt (d : Ctr) (again cont : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop (.ctr d)
    (fun _ v => match v with
      | none => .accept
      | some _ => .start)
    (TM2.Stmt.branch (fun s => s == .accept)
      (TM2.Stmt.load (fun _ => St.start) (TM2.Stmt.goto fun _ => cont))
      (TM2.Stmt.goto fun _ => again))

/-- Pop `a` and `b` in lockstep: both empty goes to `eqL`, a mismatch to `neqL`, otherwise
loop. One transition per pair of ticks. -/
def eqStmt (a b : Ctr) (again eqL neqL : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop (.ctr a)
    (fun _ v => match v with
      | none => .term
      | some _ => .start)
    (TM2.Stmt.branch (fun s => s == .term)
      (TM2.Stmt.pop (.ctr b)
        (fun _ v => match v with
          | none => .accept
          | some _ => .reject)
        (TM2.Stmt.branch (fun s => s == .accept)
          (TM2.Stmt.load (fun _ => St.start) (TM2.Stmt.goto fun _ => eqL))
          (TM2.Stmt.load (fun _ => St.start) (TM2.Stmt.goto fun _ => neqL))))
      (TM2.Stmt.pop (.ctr b)
        (fun _ v => match v with
          | none => .reject
          | some _ => .start)
        (TM2.Stmt.branch (fun s => s == .reject)
          (TM2.Stmt.load (fun _ => St.start) (TM2.Stmt.goto fun _ => neqL))
          (TM2.Stmt.goto fun _ => again))))

/-- Move the echoed output back onto the input stack, restoring the order of the bits. -/
def restoreStmt (again cont : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop .out
    (fun _ v => match v with
      | none => .accept
      | some b => .got b)
    (TM2.Stmt.branch (fun s => s == .accept)
      (TM2.Stmt.load (fun _ => St.start) (TM2.Stmt.goto fun _ => cont))
      (TM2.Stmt.push .inp (fun s => match s with | .got b => b | _ => false)
        (TM2.Stmt.goto fun _ => again)))

/-- Discard whatever is left on the input stack. -/
def clearInpStmt (again cont : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop .inp
    (fun _ v => match v with
      | none => .accept
      | some _ => .start)
    (TM2.Stmt.branch (fun s => s == .accept)
      (TM2.Stmt.load (fun _ => St.start) (TM2.Stmt.goto fun _ => cont))
      (TM2.Stmt.goto fun _ => again))

/-- Move whatever is left of the input onto the output stack, so the whole encoding is
available again for a further pass. -/
def shiftStmt (again cont : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop .inp
    (fun _ v => match v with
      | none => .accept
      | some b => .got b)
    (TM2.Stmt.branch (fun s => s == .accept)
      (TM2.Stmt.load (fun _ => St.start) (TM2.Stmt.goto fun _ => cont))
      (TM2.Stmt.push .out (fun s => match s with | .got b => b | _ => false)
        (TM2.Stmt.goto fun _ => again)))

/-- `Grammar.tagSecond` with the `r` tag recorded as a tick on counter `d`. -/
def tagSecondTally (d : Ctr) (left right : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop .inp
    (fun s v => match s, v with
      | .got true, some false => .start
      | .got true, some true => .term
      | _, _ => .reject)
    (TM2.Stmt.branch (fun s => s == .start)
      (TM2.Stmt.push .out (fun _ => false) (TM2.Stmt.goto fun _ => left))
      (TM2.Stmt.branch (fun s => s == .term)
        (TM2.Stmt.push .out (fun _ => true)
          (TM2.Stmt.push (.ctr d) (fun _ => ())
            (TM2.Stmt.load (fun _ => St.start) (TM2.Stmt.goto fun _ => right))))
        TM2.Stmt.halt))

/-- Record a match: one tick on `flag`. -/
def setFlagStmt (cont : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.push (.ctr .flag) (fun _ => ()) (TM2.Stmt.goto fun _ => cont)

/-- The input must be exhausted. -/
def inputDoneStmt (cont : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop .inp
    (fun _ v => match v with
      | none => .start
      | some _ => .reject)
    (TM2.Stmt.branch (fun s => s == .reject) TM2.Stmt.halt (TM2.Stmt.goto fun _ => cont))

/-- The verdict: accept iff `flag` is nonempty. -/
def flagStmt : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop (.ctr .flag)
    (fun _ v => match v with
      | none => .reject
      | some _ => .accept)
    TM2.Stmt.halt

end Stmts

/-! ## A scan site: the labels a membership scan needs

The scan machinery below is proved for **any** machine that carries these seventeen labels
with the right statements, so the same loop serves a standalone validator and a traversal
embedded in the decoder's own machine — the field-routing interface an edge or rule scan
reuses. -/

/-- The labels of a membership scan. -/
structure ScanSite (Λ : Type) where
  /-- The counted loop over the list. -/
  sloop : Λ
  /-- An item's tag pair, first bit. -/
  it1 : Λ
  /-- An item's tag pair, second bit. -/
  it2 : Λ
  /-- An item's number, first bit. -/
  in1 : Λ
  /-- An item's number, second bit. -/
  in2 : Λ
  /-- Duplicate the key. -/
  dupK : Λ
  /-- Duplicate the key's tag. -/
  dupKT : Λ
  /-- Restore the key. -/
  rstK : Λ
  /-- Restore the key's tag. -/
  rstKT : Λ
  /-- Compare the indices. -/
  eqI : Λ
  /-- Compare the tags. -/
  eqT : Λ
  /-- Record a match. -/
  setF : Λ
  /-- Clear the item's index. -/
  clrI : Λ
  /-- Clear the key's copy. -/
  clrA : Λ
  /-- Clear the item's tag. -/
  clrIT : Λ
  /-- Clear the key's tag copy. -/
  clrAT : Λ
  /-- Where the loop goes when the list is exhausted. -/
  fin : Λ

/-- **A machine implements a scan site**: each of its labels carries the statement the scan's
theorems assume. Every hypothesis is `rfl` for a program written as the site dictates. -/
structure ScanOk {Λ : Type} (M : Λ → TM2.Stmt alph Λ St) (site : ScanSite Λ) : Prop where
  /-- The loop dispatches an item or finishes. -/
  hloop : M site.sloop = loopCtr .c0 site.it1 site.fin
  /-- The item's tag pair. -/
  hit1 : M site.it1 = pairFirst site.it2
  /-- The item's tag, tallied. -/
  hit2 : M site.it2 = tagSecondTally .itemTag site.in1 site.in1
  /-- The item's number. -/
  hin1 : M site.in1 = pairFirst site.in2
  /-- The item's number, tallied. -/
  hin2 : M site.in2 = numSecondCtr .item site.in1 site.dupK
  /-- The key is duplicated. -/
  hdupK : M site.dupK = dupStmt .key .aux .bak site.dupK site.dupKT
  /-- The key's tag is duplicated. -/
  hdupKT : M site.dupKT = dupStmt .keyTag .auxTag .bakTag site.dupKT site.rstK
  /-- The key is restored. -/
  hrstK : M site.rstK = copyStmt .bak .key site.rstK site.rstKT
  /-- The key's tag is restored. -/
  hrstKT : M site.rstKT = copyStmt .bakTag .keyTag site.rstKT site.eqI
  /-- The indices are compared. -/
  heqI : M site.eqI = eqStmt .item .aux site.eqI site.eqT site.clrI
  /-- The tags are compared. -/
  heqT : M site.eqT = eqStmt .itemTag .auxTag site.eqT site.setF site.clrI
  /-- A match is recorded. -/
  hsetF : M site.setF = setFlagStmt site.clrI
  /-- The item's index is cleared. -/
  hclrI : M site.clrI = clearStmt .item site.clrI site.clrA
  /-- The key's copy is cleared. -/
  hclrA : M site.clrA = clearStmt .aux site.clrA site.clrIT
  /-- The item's tag is cleared. -/
  hclrIT : M site.clrIT = clearStmt .itemTag site.clrIT site.clrAT
  /-- The key's tag copy is cleared, and the loop resumes. -/
  hclrAT : M site.clrAT = clearStmt .auxTag site.clrAT site.sloop

/-! ## The comparison pipeline, and the item reader

A scan's loop body is the same whatever the table holds: tally the item, duplicate and restore
the key, compare index and tag, record a match, clear. Only **reading one item** depends on
the table — a serialized state for the declared states, a bare unary number for the alphabet —
so that is the one thing the scan is parameterized by. `ScanSite` above is the instance for a
table of serialized states. -/

/-- The labels of the comparison pipeline: a scan's loop body, without the item reader. -/
structure CmpSite (Λ : Type) where
  /-- The counted loop over the table. -/
  sloop : Λ
  /-- The item reader's entry. -/
  entry : Λ
  /-- Duplicate the key. -/
  dupK : Λ
  /-- Duplicate the key's tag. -/
  dupKT : Λ
  /-- Restore the key. -/
  rstK : Λ
  /-- Restore the key's tag. -/
  rstKT : Λ
  /-- Compare the indices. -/
  eqI : Λ
  /-- Compare the tags. -/
  eqT : Λ
  /-- Record a match. -/
  setF : Λ
  /-- Clear the item's index. -/
  clrI : Λ
  /-- Clear the key's copy. -/
  clrA : Λ
  /-- Clear the item's tag. -/
  clrIT : Λ
  /-- Clear the key's tag copy. -/
  clrAT : Λ
  /-- Where the loop goes when the table is exhausted. -/
  fin : Λ

/-- **A machine implements the comparison pipeline**: every hypothesis is `rfl` for a program
written as the site dictates. -/
structure CmpOk {Λ : Type} (M : Λ → TM2.Stmt alph Λ St) (site : CmpSite Λ) : Prop where
  /-- The loop dispatches an item or finishes. -/
  hloop : M site.sloop = loopCtr .c0 site.entry site.fin
  /-- The key is duplicated. -/
  hdupK : M site.dupK = dupStmt .key .aux .bak site.dupK site.dupKT
  /-- The key's tag is duplicated. -/
  hdupKT : M site.dupKT = dupStmt .keyTag .auxTag .bakTag site.dupKT site.rstK
  /-- The key is restored. -/
  hrstK : M site.rstK = copyStmt .bak .key site.rstK site.rstKT
  /-- The key's tag is restored. -/
  hrstKT : M site.rstKT = copyStmt .bakTag .keyTag site.rstKT site.eqI
  /-- The indices are compared. -/
  heqI : M site.eqI = eqStmt .item .aux site.eqI site.eqT site.clrI
  /-- The tags are compared. -/
  heqT : M site.eqT = eqStmt .itemTag .auxTag site.eqT site.setF site.clrI
  /-- A match is recorded. -/
  hsetF : M site.setF = setFlagStmt site.clrI
  /-- The item's index is cleared. -/
  hclrI : M site.clrI = clearStmt .item site.clrI site.clrA
  /-- The key's copy is cleared. -/
  hclrA : M site.clrA = clearStmt .aux site.clrA site.clrIT
  /-- The item's tag is cleared. -/
  hclrIT : M site.clrIT = clearStmt .itemTag site.clrIT site.clrAT
  /-- The key's tag copy is cleared, and the loop resumes. -/
  hclrAT : M site.clrAT = clearStmt .auxTag site.clrAT site.sloop

/-- The comparison pipeline of a scan over serialized states. -/
def cmpOf {Λ : Type} (site : ScanSite Λ) : CmpSite Λ where
  sloop := site.sloop
  entry := site.it1
  dupK := site.dupK
  dupKT := site.dupKT
  rstK := site.rstK
  rstKT := site.rstKT
  eqI := site.eqI
  eqT := site.eqT
  setF := site.setF
  clrI := site.clrI
  clrA := site.clrA
  clrIT := site.clrIT
  clrAT := site.clrAT
  fin := site.fin

/-- **Reading one table item**: `cost x` transitions leave the item's index on `item` and its
tag on `itemTag`, the consumed bits echoed and the suffix unread. The tag is a bit and the
cost is linear in the index, which is all a scan's bound needs. -/
structure ItemOk {Λ α : Type} (M : Λ → TM2.Stmt alph Λ St) (entry cont : Λ)
    (enc : α → List Bool) (cost : α → Nat) (ix tg : α → Nat) : Prop where
  /-- The read. -/
  run : ∀ (x : α) (bs o : List Bool) (cs : Ctr → List Unit),
    RunsTo M (cost x) (cfg .start entry (enc x ++ bs) o cs)
      (cfg .start cont bs ((enc x).reverse ++ o)
        (Function.update (Function.update cs .itemTag (List.replicate (tg x) () ++ cs .itemTag))
          .item (List.replicate (ix x) () ++ cs .item)))
  /-- The cost is linear in the index. -/
  cost_le : ∀ x, cost x ≤ 2 * ix x + 4
  /-- The tag is a bit. -/
  tag_le : ∀ x, tg x ≤ 1

/-- One item's transitions, as a bound: reading it, duplicating and restoring the key twice,
comparing, and clearing. -/
def itemBoundG (kk ii : Nat) : Nat := 4 * ii + 6 * kk + 32

/-- A scan's transitions, as a bound, from the table items' indices. -/
def scanBoundG (kk : Nat) : List Nat → Nat
  | [] => 1
  | i :: is => itemBoundG kk i + scanBoundG kk is

/-- How many of the table's items have the key's index **and** tag. -/
def countHits {α : Type} (ki kt : Nat) (ix tg : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => (if ix x = ki ∧ tg x = kt then 1 else 0) + countHits ki kt ix tg xs

/-! ## The validator's data -/

/-- A tagged index's number. -/
def idxOf : (Nat ⊕ Nat) → Nat
  | .inl i => i
  | .inr j => j

/-- A tagged index's tag, as a tally height. -/
def tagOf : (Nat ⊕ Nat) → Nat
  | .inl _ => 0
  | .inr _ => 1

/-- What the validator reads: a tagged index, then a length-prefixed list of them — the shape
of the query's root-scope data. -/
def specScope : List Bool → Option (((Nat ⊕ Nat) × List (Nat ⊕ Nat)) × List Bool) :=
  prodSpec specState (decListB specState)

/-- Its encoder. -/
def encScope : (Nat ⊕ Nat) × List (Nat ⊕ Nat) → List Bool :=
  encProd encStateB (encListB encStateB)

/-- **The validator's language**: a complete encoding whose index is among the listed ones —
the root-scope conjunct. -/
def scopeOk (bs : List Bool) : Bool :=
  match specScope bs with
  | some ((x, ss), []) => decide (x ∈ ss)
  | _ => false

/-- **The validator's counter state**, as the heights of the stacks it uses — the key and its
tag, the current item and its tag, the two copies of each, the flag, and the list counter —
**over an arbitrary base**: every other counter keeps whatever the caller left there. That is
what makes the scan callable from an outer loop that is itself counting. -/
def wst (base : Ctr → List Unit) (nk nkt ni nit na nat nb nbt fl rem : Nat) :
    Ctr → List Unit
  | .key => List.replicate nk ()
  | .keyTag => List.replicate nkt ()
  | .item => List.replicate ni ()
  | .itemTag => List.replicate nit ()
  | .aux => List.replicate na ()
  | .auxTag => List.replicate nat ()
  | .bak => List.replicate nb ()
  | .bakTag => List.replicate nbt ()
  | .flag => List.replicate fl ()
  | .c0 => List.replicate rem ()
  | d => base d

/-- The state between items: only the key, the flag and the loop counter are loaded. -/
def wkey (base : Ctr → List Unit) (k : Nat ⊕ Nat) (fl rem : Nat) : Ctr → List Unit :=
  wst base (idxOf k) (tagOf k) 0 0 0 0 0 0 fl rem

/-- How many of the listed indices match the key. -/
def countMatches (k : Nat ⊕ Nat) (ss : List (Nat ⊕ Nat)) : Nat :=
  (ss.filter fun x => x == k).length

/-- The bits of a list's elements, concatenated. -/
def elemsBitsOf (ss : List (Nat ⊕ Nat)) : List Bool := ss.flatMap encStateB

/-- The transitions one item costs, as a bound: tallying it, duplicating and restoring the
key, the two comparisons, the flag and the four clears. -/
def itemBound (kk : Nat) (x : Nat ⊕ Nat) : Nat := 4 * idxOf x + 6 * kk + 32

/-- The transitions the scan costs, as a bound. -/
def scanBound (kk : Nat) : List (Nat ⊕ Nat) → Nat
  | [] => 1
  | x :: xs => itemBound kk x + scanBound kk xs

/-! ## The machine -/

/-- The validator's transition bound, quadratic in the input length: one pass per listed
index, each costing a linear amount of copying and comparing. -/
def scopeBound (L : Nat) : Nat := (L + 2) * (10 * L + 44)

/-- The validator's labels. -/
inductive WLbl where
  /-- The key's tag pair, first bit. -/
  | kt1
  /-- The key's tag pair, second bit. -/
  | kt2
  /-- The key's number, first bit. -/
  | kn1
  /-- The key's number, second bit. -/
  | kn2
  /-- The list's length prefix, first bit. -/
  | sl1
  /-- The list's length prefix, second bit. -/
  | sl2
  /-- The list's counted loop. -/
  | sloop
  /-- An item's tag pair, first bit. -/
  | it1
  /-- An item's tag pair, second bit. -/
  | it2
  /-- An item's number, first bit. -/
  | in1
  /-- An item's number, second bit. -/
  | in2
  /-- Duplicate the key. -/
  | dupK
  /-- Duplicate the key's tag. -/
  | dupKT
  /-- Restore the key. -/
  | rstK
  /-- Restore the key's tag. -/
  | rstKT
  /-- Compare the indices. -/
  | eqI
  /-- Compare the tags. -/
  | eqT
  /-- Record a match. -/
  | setF
  /-- Clear the item's index. -/
  | clrI
  /-- Clear the key's copy. -/
  | clrA
  /-- Clear the item's tag. -/
  | clrIT
  /-- Clear the key's tag copy. -/
  | clrAT
  /-- The input must be exhausted. -/
  | fin
  /-- The verdict. -/
  | verdict
  deriving DecidableEq, Repr

instance : Fintype WLbl where
  elems := {.kt1, .kt2, .kn1, .kn2, .sl1, .sl2, .sloop, .it1, .it2, .in1, .in2, .dupK,
    .dupKT, .rstK, .rstKT, .eqI, .eqT, .setF, .clrI, .clrA, .clrIT, .clrAT, .fin, .verdict}
  complete := by intro x; cases x <;> simp

/-- **The validator's program.** The key is read first and tallied; then one pass over the
list, with the work-stack machinery doing the comparison; then the verdict. -/
def scopeProgram : WLbl → TM2.Stmt alph WLbl St
  | .kt1 => pairFirst .kt2
  | .kt2 => tagSecondTally .keyTag .kn1 .kn1
  | .kn1 => pairFirst .kn2
  | .kn2 => numSecondCtr .key .kn1 .sl1
  | .sl1 => pairFirst .sl2
  | .sl2 => numSecondCtr .c0 .sl1 .sloop
  | .sloop => loopCtr .c0 .it1 .fin
  | .it1 => pairFirst .it2
  | .it2 => tagSecondTally .itemTag .in1 .in1
  | .in1 => pairFirst .in2
  | .in2 => numSecondCtr .item .in1 .dupK
  | .dupK => dupStmt .key .aux .bak .dupK .dupKT
  | .dupKT => dupStmt .keyTag .auxTag .bakTag .dupKT .rstK
  | .rstK => copyStmt .bak .key .rstK .rstKT
  | .rstKT => copyStmt .bakTag .keyTag .rstKT .eqI
  | .eqI => eqStmt .item .aux .eqI .eqT .clrI
  | .eqT => eqStmt .itemTag .auxTag .eqT .setF .clrI
  | .setF => setFlagStmt .clrI
  | .clrI => clearStmt .item .clrI .clrA
  | .clrA => clearStmt .aux .clrA .clrIT
  | .clrIT => clearStmt .itemTag .clrIT .clrAT
  | .clrAT => clearStmt .auxTag .clrAT .sloop
  | .fin => inputDoneStmt .verdict
  | .verdict => flagStmt

/-- **The validator, as a bundled machine.** Its input alphabet is `Bool`, so
`Turing.initList` starts it directly. -/
def scopeReader : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := alph
  Λ := WLbl
  main := .kt1
  σ := St
  initialState := .start
  m := scopeProgram

end Silmaril.Computability.Pds.Work
