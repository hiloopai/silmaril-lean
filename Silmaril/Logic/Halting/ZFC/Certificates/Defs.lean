module

public import Silmaril.Logic.Halting.ZFC.Defs

/-! # Finite certificates for native scoped ZFC

A certificate contains a finite inference tree. Its index counts the variables in scope.
The checker is given the undischarged hypotheses and the conclusion. Axiom leaves carry
explicit schema parameters and a finite assignment for lowering named formulas.
-/

@[expose] public section

namespace Silmaril.Logic.Halting.ZFC.Certificates

open SetTheory.Inductive

/-- Parameters of an instance of one of the native named ZF schemas. -/
inductive SchemaCertificate (k : Nat) where
  | ext (x y z : Fin k)
  | rep (x y z w : Fin k) (p : Named.Formula (Fin k))
  | sep (x y z : Fin k) (p : Named.Formula (Fin k))
  | nul (x y : Fin k)
  | pow (x y z w : Fin k)
  | pair (x y z w : Fin k)
  | union (x y z w : Fin k)
  | reg (x y z : Fin k)
  | inf (x y z w : Fin k)

/-- Check the native side conditions and build the exact named axiom instance. -/
def SchemaCertificate.check {k : Nat} :
    SchemaCertificate k → Option {p : Named.Formula (Fin k) // ZF.Schema p}
  | .ext x y z =>
    if h : [x, y, z].Nodup then some ⟨_, .ext x y z h⟩ else none
  | .rep x y z w p =>
    if h : [x, y, z, w].Nodup then some ⟨_, .rep x y z w p h⟩ else none
  | .sep x y z p =>
    if h : [x, y, z].Nodup ∧ y ∉ p.vars ∧ z ∉ p.vars then
      some ⟨_, .sep x y z p h.1 h.2.1 h.2.2⟩
    else none
  | .nul x y =>
    if h : [x, y].Nodup then some ⟨_, .nul x y h⟩ else none
  | .pow x y z w =>
    if h : [x, y, z, w].Nodup then some ⟨_, .pow x y z w h⟩ else none
  | .pair x y z w =>
    if h : [x, z, w].Nodup ∧ [y, z, w].Nodup then
      some ⟨_, .pair x y z w h.1 h.2⟩
    else none
  | .union x y z w =>
    if h : [x, y, z, w].Nodup then some ⟨_, .union x y z w h⟩ else none
  | .reg x y z =>
    if h : [x, y, z].Nodup then some ⟨_, .reg x y z h⟩ else none
  | .inf x y z w =>
    if h : [x, y, z, w].Nodup then some ⟨_, .inf x y z w h⟩ else none

/-- A named ZF instance with a partial assignment of free names, or a choice instance. -/
inductive AxiomCertificate (n : Nat) where
  | zf (k : Nat) (schema : SchemaCertificate k) (assignment : Vector (Option (Fin n)) k)
  | choice (x : Term n)

/-- A finite, untrusted inference tree. Annotations supply formulas and terms that the
conclusion alone does not determine. No constructor embeds a derivation or a schema proof. -/
inductive Certificate : Nat → Type where
  | hyp {n} : Certificate n
  | ax {n} : AxiomCertificate n → Certificate n
  | impI {n} : Certificate n → Certificate n
  | impE {n} (antecedent : Formula n) : Certificate n → Certificate n → Certificate n
  | botE {n} : Certificate n → Certificate n
  | negI {n} : Certificate n → Certificate n
  | negE {n} (p : Formula n) : Certificate n → Certificate n → Certificate n
  | dne {n} : Certificate n → Certificate n
  | conjI {n} : Certificate n → Certificate n → Certificate n
  | conjL {n} (right : Formula n) : Certificate n → Certificate n
  | conjR {n} (left : Formula n) : Certificate n → Certificate n
  | disjL {n} : Certificate n → Certificate n
  | disjR {n} : Certificate n → Certificate n
  | disjE {n} (left right : Formula n) : Certificate n → Certificate n → Certificate n →
      Certificate n
  | iffI {n} : Certificate n → Certificate n → Certificate n
  | iffL {n} : Certificate n → Certificate n
  | iffR {n} : Certificate n → Certificate n
  | allI {n} : Certificate (n + 1) → Certificate n
  | allE {n} (body : Formula (n + 1)) (t : Term n) : Certificate n → Certificate n
  | exI {n} (t : Term n) : Certificate n → Certificate n
  | exE {n} (body : Formula (n + 1)) : Certificate n → Certificate (n + 1) → Certificate n
  | eqRefl {n} (t : Term n) : Certificate n
  | eqSub {n} (body : Formula (n + 1)) (x y : Term n) : Certificate n → Certificate n →
      Certificate n

/-- Check the axiom leaf against the goal, including distinctness, freshness and scoping. -/
def AxiomCertificate.check {n : Nat} (goal : Formula n) (c : AxiomCertificate n) :
    Option (PLift (SetTheory.Inductive.ZFC.axiomFamily n goal)) :=
  match c with
  | .zf k schema assignment => do
    let ⟨p, valid⟩ ← schema.check
    if hs : p.scope assignment.get = some goal then
      some ⟨.inl ⟨k, p, assignment.get, valid, hs⟩⟩
    else none
  | .choice x =>
    if h : goal = SetTheory.Inductive.ZFC.choice x then some ⟨.inr ⟨x, h⟩⟩ else none

/-- Check a constructed derivation's conclusion against the requested goal. -/
def checkConclusion {n : Nat} {Γ : List (Formula n)} {result : Formula n} (goal : Formula n)
    (d : Option (SetTheory.Inductive.ZFC.Derivation Γ result)) : Option (SetTheory.Inductive.ZFC.Derivation Γ goal) :=
  if h : result = goal then h ▸ d else none

/-- Check each inference against the native context and goal, returning a native derivation
on success. Recursion is structural on the certificate tree. -/
def check : {n : Nat} → Certificate n → (Γ : List (Formula n)) → (goal : Formula n) →
    Option (SetTheory.Inductive.ZFC.Derivation Γ goal)
  | _, .hyp, Γ, goal => if h : goal ∈ Γ then some (.hyp h) else none
  | _, .ax a, _, goal => (a.check goal).map fun h => .ax h.down
  | _, .impI d, Γ, .imp p q => (check d (p :: Γ) q).map .impI
  | _, .impE p f d, Γ, q => do return .impE (← check f Γ (.imp p q)) (← check d Γ p)
  | _, .botE d, Γ, _ => (check d Γ .bot).map .botE
  | _, .negI d, Γ, .neg p => (check d (p :: Γ) .bot).map .negI
  | _, .negE p f d, Γ, .bot => do return .negE (← check f Γ (.neg p)) (← check d Γ p)
  | _, .dne d, Γ, p => (check d Γ (.neg (.neg p))).map .dne
  | _, .conjI d e, Γ, .conj p q => do return .conjI (← check d Γ p) (← check e Γ q)
  | _, .conjL q d, Γ, p => (check d Γ (.conj p q)).map .conjL
  | _, .conjR p d, Γ, q => (check d Γ (.conj p q)).map .conjR
  | _, .disjL d, Γ, .disj p _ => (check d Γ p).map .disjL
  | _, .disjR d, Γ, .disj _ q => (check d Γ q).map .disjR
  | _, .disjE p q d e f, Γ, r => do
    return .disjE (← check d Γ (.disj p q)) (← check e (p :: Γ) r) (← check f (q :: Γ) r)
  | _, .iffI d e, Γ, .iff p q => do
    return .iffI (← check d Γ (.imp p q)) (← check e Γ (.imp q p))
  | _, .iffL d, Γ, .imp p q => (check d Γ (.iff p q)).map .iffL
  | _, .iffR d, Γ, .imp q p => (check d Γ (.iff p q)).map .iffR
  | _, .allI d, Γ, .all p => (check d (Γ.map Formula.weaken) p).map .allI
  | _, .allE p t d, Γ, goal => checkConclusion goal ((check d Γ (.all p)).map (.allE t))
  | _, .exI t d, Γ, .ex p => (check d Γ (p.instantiate t)).map (.exI t)
  | _, .exE p d e, Γ, q => do
    return .exE (← check d Γ (.ex p)) (← check e (p :: Γ.map Formula.weaken) q.weaken)
  | _, .eqRefl t, _, goal => checkConclusion goal (some (.eqRefl t))
  | _, .eqSub p x y d e, Γ, goal => checkConclusion goal (do
    return .eqSub p x y (← check d Γ (.eq x y)) (← check e Γ (p.instantiate x)))
  | _, _, _, _ => none
termination_by structural _ c _ _ => c

/-- The executable test for a closed proof of bottom. -/
def checkRefutation (c : Certificate 0) : Bool :=
  (check c [] .bot).isSome

end Silmaril.Logic.Halting.ZFC.Certificates
