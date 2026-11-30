module

public import Silmaril.Logic.Halting.ZFC.Certificates.Defs
public import Silmaril.Prelude.Godel.Defs
public import Mathlib.Logic.Equiv.List

/-! # Natural codes for native ZFC certificates

Each tagged node is `32 * payload + tag`. Tags are local to the syntactic category
and start at one. A node with no fields has payload zero, a single field is its
own payload, and multiple fields are right-associated Mathlib `Nat.pair` values.
Positions of binders are fixed by the constructor. Only the ZF axiom tag carries
a local name count. Its assignment is Mathlib's list code with an exact length
check. These are syntax codes. The native checker separately checks derivations
and schema side conditions.
-/

public section

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

open SetTheory.Inductive

private def node (tag payload : Nat) : Nat := 32 * payload + tag

private def unpack (code : Nat) : Nat × Nat := (code % 32, code / 32)

/-- A variable or name is coded by its numerical index. -/
def encodeName {n : Nat} (x : Fin n) : Nat := x.val

/-- The index must be below the size of its scope. -/
def decodeName (n code : Nat) : Option (Fin n) :=
  if h : code < n then some ⟨code, h⟩ else none

/-- Encode a partial assignment in order of increasing name index. -/
def encodeAssignment {n k : Nat} (assignment : Vector (Option (Fin n)) k) : Nat :=
  Encodable.encode assignment.toList

/-- Read a partial assignment, rejecting the wrong number of entries. -/
def decodeAssignment (n k code : Nat) : Option (Vector (Option (Fin n)) k) := do
  let xs ← Encodable.decode (α := List (Option (Fin n))) code
  if h : xs.length = k then some ⟨xs.toArray, by simpa using h⟩ else none

/-- Encode a scoped formula. -/
def encodeFormula : {n : Nat} → Formula n → Nat
  | _, .bot => node 1 0
  | _, .eq x y => node 2 (Nat.pair (encodeName x) (encodeName y))
  | _, .mem x y => node 3 (Nat.pair (encodeName x) (encodeName y))
  | _, .neg p => node 4 (encodeFormula p)
  | _, .imp p q => node 5 (Nat.pair (encodeFormula p) (encodeFormula q))
  | _, .iff p q => node 6 (Nat.pair (encodeFormula p) (encodeFormula q))
  | _, .conj p q => node 7 (Nat.pair (encodeFormula p) (encodeFormula q))
  | _, .disj p q => node 8 (Nat.pair (encodeFormula p) (encodeFormula q))
  | _, .all body => node 9 (encodeFormula body)
  | _, .ex body => node 10 (encodeFormula body)

private def decodeFormulaFuel : (fuel n code : Nat) → Option (Formula n)
  | 0, _, _ => none
  | fuel + 1, n, code =>
    match unpack code with
    | (1, 0) => some .bot
    | (2, fields) => do
      let (x, y) := Nat.unpair fields
      return .eq (← decodeName n x) (← decodeName n y)
    | (3, fields) => do
      let (x, y) := Nat.unpair fields
      return .mem (← decodeName n x) (← decodeName n y)
    | (4, p) => do
      return .neg (← decodeFormulaFuel fuel n p)
    | (5, fields) => do
      let (p, q) := Nat.unpair fields
      return .imp (← decodeFormulaFuel fuel n p) (← decodeFormulaFuel fuel n q)
    | (6, fields) => do
      let (p, q) := Nat.unpair fields
      return .iff (← decodeFormulaFuel fuel n p) (← decodeFormulaFuel fuel n q)
    | (7, fields) => do
      let (p, q) := Nat.unpair fields
      return .conj (← decodeFormulaFuel fuel n p) (← decodeFormulaFuel fuel n q)
    | (8, fields) => do
      let (p, q) := Nat.unpair fields
      return .disj (← decodeFormulaFuel fuel n p) (← decodeFormulaFuel fuel n q)
    | (9, body) => do
      return .all (← decodeFormulaFuel fuel (n + 1) body)
    | (10, body) => do
      return .ex (← decodeFormulaFuel fuel (n + 1) body)
    | _ => none

/-- Read a formula at the given de Bruijn scope size. Code size bounds recursion. -/
def decodeFormula (n code : Nat) : Option (Formula n) :=
  decodeFormulaFuel (code + 1) n code

/-- Encode a named predicate. -/
def encodeNamed {k : Nat} : Named.Formula (Fin k) → Nat
  | .eq x y => node 1 (Nat.pair (encodeName x) (encodeName y))
  | .mem x y => node 2 (Nat.pair (encodeName x) (encodeName y))
  | .neg p => node 3 (encodeNamed p)
  | .imp p q => node 4 (Nat.pair (encodeNamed p) (encodeNamed q))
  | .iff p q => node 5 (Nat.pair (encodeNamed p) (encodeNamed q))
  | .conj p q => node 6 (Nat.pair (encodeNamed p) (encodeNamed q))
  | .disj p q => node 7 (Nat.pair (encodeNamed p) (encodeNamed q))
  | .all x p => node 8 (Nat.pair (encodeName x) (encodeNamed p))
  | .ex x p => node 9 (Nat.pair (encodeName x) (encodeNamed p))

private def decodeNamedFuel : (fuel k code : Nat) → Option (Named.Formula (Fin k))
  | 0, _, _ => none
  | fuel + 1, k, code =>
    match unpack code with
    | (1, fields) => do
      let (x, y) := Nat.unpair fields
      return .eq (← decodeName k x) (← decodeName k y)
    | (2, fields) => do
      let (x, y) := Nat.unpair fields
      return .mem (← decodeName k x) (← decodeName k y)
    | (3, p) => do
      return .neg (← decodeNamedFuel fuel k p)
    | (4, fields) => do
      let (p, q) := Nat.unpair fields
      return .imp (← decodeNamedFuel fuel k p) (← decodeNamedFuel fuel k q)
    | (5, fields) => do
      let (p, q) := Nat.unpair fields
      return .iff (← decodeNamedFuel fuel k p) (← decodeNamedFuel fuel k q)
    | (6, fields) => do
      let (p, q) := Nat.unpair fields
      return .conj (← decodeNamedFuel fuel k p) (← decodeNamedFuel fuel k q)
    | (7, fields) => do
      let (p, q) := Nat.unpair fields
      return .disj (← decodeNamedFuel fuel k p) (← decodeNamedFuel fuel k q)
    | (8, fields) => do
      let (x, p) := Nat.unpair fields
      return .all (← decodeName k x) (← decodeNamedFuel fuel k p)
    | (9, fields) => do
      let (x, p) := Nat.unpair fields
      return .ex (← decodeName k x) (← decodeNamedFuel fuel k p)
    | _ => none

/-- Read a named predicate at the given finite name count. Code size bounds recursion. -/
def decodeNamed (k code : Nat) : Option (Named.Formula (Fin k)) :=
  decodeNamedFuel (code + 1) k code

/-- Encode a ZF schema payload. -/
def encodeSchema {k : Nat} : SchemaCertificate k → Nat
  | .ext x y z => node 1 (Nat.pair (encodeName x) (Nat.pair (encodeName y) (encodeName z)))
  | .rep x y z w p =>
    node 2 (Nat.pair (encodeName x) (Nat.pair (encodeName y)
      (Nat.pair (encodeName z) (Nat.pair (encodeName w) (encodeNamed p)))))
  | .sep x y z p =>
    node 3 (Nat.pair (encodeName x) (Nat.pair (encodeName y) (Nat.pair (encodeName z) (encodeNamed p))))
  | .nul x y => node 4 (Nat.pair (encodeName x) (encodeName y))
  | .pow x y z w =>
    node 5 (Nat.pair (encodeName x) (Nat.pair (encodeName y) (Nat.pair (encodeName z) (encodeName w))))
  | .pair x y z w =>
    node 6 (Nat.pair (encodeName x) (Nat.pair (encodeName y) (Nat.pair (encodeName z) (encodeName w))))
  | .union x y z w =>
    node 7 (Nat.pair (encodeName x) (Nat.pair (encodeName y) (Nat.pair (encodeName z) (encodeName w))))
  | .reg x y z => node 8 (Nat.pair (encodeName x) (Nat.pair (encodeName y) (encodeName z)))
  | .inf x y z w =>
    node 9 (Nat.pair (encodeName x) (Nat.pair (encodeName y) (Nat.pair (encodeName z) (encodeName w))))

/-- Read the schema tag and its named fields in the given scope. -/
def decodeSchema (k code : Nat) : Option (SchemaCertificate k) :=
  match unpack code with
  | (1, fields) => do
    let (x, rest) := Nat.unpair fields
    let (y, z) := Nat.unpair rest
    return .ext (← decodeName k x) (← decodeName k y) (← decodeName k z)
  | (2, fields) => do
    let (x, rest) := Nat.unpair fields
    let (y, rest2) := Nat.unpair rest
    let (z, rest3) := Nat.unpair rest2
    let (w, p) := Nat.unpair rest3
    return .rep (← decodeName k x) (← decodeName k y) (← decodeName k z) (← decodeName k w)
      (← decodeNamed k p)
  | (3, fields) => do
    let (x, rest) := Nat.unpair fields
    let (y, rest2) := Nat.unpair rest
    let (z, p) := Nat.unpair rest2
    return .sep (← decodeName k x) (← decodeName k y) (← decodeName k z) (← decodeNamed k p)
  | (4, fields) => do
    let (x, y) := Nat.unpair fields
    return .nul (← decodeName k x) (← decodeName k y)
  | (5, fields) => do
    let (x, rest) := Nat.unpair fields
    let (y, rest2) := Nat.unpair rest
    let (z, w) := Nat.unpair rest2
    return .pow (← decodeName k x) (← decodeName k y) (← decodeName k z) (← decodeName k w)
  | (6, fields) => do
    let (x, rest) := Nat.unpair fields
    let (y, rest2) := Nat.unpair rest
    let (z, w) := Nat.unpair rest2
    return .pair (← decodeName k x) (← decodeName k y) (← decodeName k z) (← decodeName k w)
  | (7, fields) => do
    let (x, rest) := Nat.unpair fields
    let (y, rest2) := Nat.unpair rest
    let (z, w) := Nat.unpair rest2
    return .union (← decodeName k x) (← decodeName k y) (← decodeName k z) (← decodeName k w)
  | (8, fields) => do
    let (x, rest) := Nat.unpair fields
    let (y, z) := Nat.unpair rest
    return .reg (← decodeName k x) (← decodeName k y) (← decodeName k z)
  | (9, fields) => do
    let (x, rest) := Nat.unpair fields
    let (y, rest2) := Nat.unpair rest
    let (z, w) := Nat.unpair rest2
    return .inf (← decodeName k x) (← decodeName k y) (← decodeName k z) (← decodeName k w)
  | _ => none

/-- Encode a native axiom payload. -/
def encodeAxiom {n : Nat} : AxiomCertificate n → Nat
  | .zf k schema assignment =>
    node 1 (Nat.pair k (Nat.pair (encodeSchema schema) (encodeAssignment assignment)))
  | .choice x => node 2 (encodeName x)

private def decodeZF (n : Nat) : Nat × Nat → Option (AxiomCertificate n)
  | (k, fields) => do
    let (schema, assignment) := Nat.unpair fields
    return .zf k (← decodeSchema k schema) (← decodeAssignment n k assignment)

/-- Read a ZF payload with its local name count, or a scoped choice field. -/
def decodeAxiom (n code : Nat) : Option (AxiomCertificate n) :=
  match unpack code with
  | (1, fields) => decodeZF n (Nat.unpair fields)
  | (2, x) => do
    return .choice (← decodeName n x)
  | _ => none

/-- Encode a certificate with its rule annotations. -/
def encodeCertificate : {n : Nat} → Certificate n → Nat
  | _, .hyp => node 1 0
  | _, .ax a => node 2 (encodeAxiom a)
  | _, .impI d => node 3 (encodeCertificate d)
  | _, .impE p d e =>
    node 4 (Nat.pair (encodeFormula p) (Nat.pair (encodeCertificate d) (encodeCertificate e)))
  | _, .botE d => node 5 (encodeCertificate d)
  | _, .negI d => node 6 (encodeCertificate d)
  | _, .negE p d e =>
    node 7 (Nat.pair (encodeFormula p) (Nat.pair (encodeCertificate d) (encodeCertificate e)))
  | _, .dne d => node 8 (encodeCertificate d)
  | _, .conjI d e => node 9 (Nat.pair (encodeCertificate d) (encodeCertificate e))
  | _, .conjL p d => node 10 (Nat.pair (encodeFormula p) (encodeCertificate d))
  | _, .conjR p d => node 11 (Nat.pair (encodeFormula p) (encodeCertificate d))
  | _, .disjL d => node 12 (encodeCertificate d)
  | _, .disjR d => node 13 (encodeCertificate d)
  | _, .disjE p q d e f =>
    node 14 (Nat.pair (encodeFormula p) (Nat.pair (encodeFormula q)
      (Nat.pair (encodeCertificate d) (Nat.pair (encodeCertificate e) (encodeCertificate f)))))
  | _, .iffI d e => node 15 (Nat.pair (encodeCertificate d) (encodeCertificate e))
  | _, .iffL d => node 16 (encodeCertificate d)
  | _, .iffR d => node 17 (encodeCertificate d)
  | _, .allI d => node 18 (encodeCertificate d)
  | _, .allE body x d =>
    node 19 (Nat.pair (encodeFormula body) (Nat.pair (encodeName x) (encodeCertificate d)))
  | _, .exI x d => node 20 (Nat.pair (encodeName x) (encodeCertificate d))
  | _, .exE body d e =>
    node 21 (Nat.pair (encodeFormula body) (Nat.pair (encodeCertificate d) (encodeCertificate e)))
  | _, .eqRefl x => node 22 (encodeName x)
  | _, .eqSub body x y d e =>
    node 23 (Nat.pair (encodeFormula body) (Nat.pair (encodeName x)
      (Nat.pair (encodeName y) (Nat.pair (encodeCertificate d) (encodeCertificate e)))))

private def decodeCertificateFuel : (fuel n code : Nat) → Option (Certificate n)
  | 0, _, _ => none
  | fuel + 1, n, code =>
    match unpack code with
    | (1, 0) => some .hyp
    | (2, a) => do
      return .ax (← decodeAxiom n a)
    | (3, d) => do
      return .impI (← decodeCertificateFuel fuel n d)
    | (4, fields) => do
      let (p, rest) := Nat.unpair fields
      let (d, e) := Nat.unpair rest
      return .impE (← decodeFormula n p) (← decodeCertificateFuel fuel n d)
        (← decodeCertificateFuel fuel n e)
    | (5, d) => do
      return .botE (← decodeCertificateFuel fuel n d)
    | (6, d) => do
      return .negI (← decodeCertificateFuel fuel n d)
    | (7, fields) => do
      let (p, rest) := Nat.unpair fields
      let (d, e) := Nat.unpair rest
      return .negE (← decodeFormula n p) (← decodeCertificateFuel fuel n d)
        (← decodeCertificateFuel fuel n e)
    | (8, d) => do
      return .dne (← decodeCertificateFuel fuel n d)
    | (9, fields) => do
      let (d, e) := Nat.unpair fields
      return .conjI (← decodeCertificateFuel fuel n d) (← decodeCertificateFuel fuel n e)
    | (10, fields) => do
      let (p, d) := Nat.unpair fields
      return .conjL (← decodeFormula n p) (← decodeCertificateFuel fuel n d)
    | (11, fields) => do
      let (p, d) := Nat.unpair fields
      return .conjR (← decodeFormula n p) (← decodeCertificateFuel fuel n d)
    | (12, d) => do
      return .disjL (← decodeCertificateFuel fuel n d)
    | (13, d) => do
      return .disjR (← decodeCertificateFuel fuel n d)
    | (14, fields) => do
      let (p, rest) := Nat.unpair fields
      let (q, rest2) := Nat.unpair rest
      let (d, rest3) := Nat.unpair rest2
      let (e, f) := Nat.unpair rest3
      return .disjE (← decodeFormula n p) (← decodeFormula n q) (← decodeCertificateFuel fuel n d)
        (← decodeCertificateFuel fuel n e) (← decodeCertificateFuel fuel n f)
    | (15, fields) => do
      let (d, e) := Nat.unpair fields
      return .iffI (← decodeCertificateFuel fuel n d) (← decodeCertificateFuel fuel n e)
    | (16, d) => do
      return .iffL (← decodeCertificateFuel fuel n d)
    | (17, d) => do
      return .iffR (← decodeCertificateFuel fuel n d)
    | (18, d) => do
      return .allI (← decodeCertificateFuel fuel (n + 1) d)
    | (19, fields) => do
      let (body, rest) := Nat.unpair fields
      let (x, d) := Nat.unpair rest
      return .allE (← decodeFormula (n + 1) body) (← decodeName n x) (← decodeCertificateFuel fuel n d)
    | (20, fields) => do
      let (x, d) := Nat.unpair fields
      return .exI (← decodeName n x) (← decodeCertificateFuel fuel n d)
    | (21, fields) => do
      let (body, rest) := Nat.unpair fields
      let (d, e) := Nat.unpair rest
      return .exE (← decodeFormula (n + 1) body) (← decodeCertificateFuel fuel n d)
        (← decodeCertificateFuel fuel (n + 1) e)
    | (22, x) => do
      return .eqRefl (← decodeName n x)
    | (23, fields) => do
      let (body, rest) := Nat.unpair fields
      let (x, rest2) := Nat.unpair rest
      let (y, rest3) := Nat.unpair rest2
      let (d, e) := Nat.unpair rest3
      return .eqSub (← decodeFormula (n + 1) body) (← decodeName n x) (← decodeName n y)
        (← decodeCertificateFuel fuel n d) (← decodeCertificateFuel fuel n e)
    | _ => none

/-- Read a certificate at the given de Bruijn scope size. Code size bounds recursion. -/
def decodeCertificate (n code : Nat) : Option (Certificate n) :=
  decodeCertificateFuel (code + 1) n code

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
