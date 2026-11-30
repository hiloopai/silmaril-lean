module

public import Silmaril.Logic.Smt.DPLLT.Defs
public import Std.Sat.AIG.CNF
public import Std.Sat.AIG.If

/-! # Clausification of ground UFLIA assertions

The front end lowers the Boolean spine to Lean's cached and-inverter graph
(AIG) and uses its Tseitin encoder. Comparisons, non-Boolean equality and
Boolean-valued UF applications are opaque theory atoms. Their arguments stay
in the original term, including any Boolean subterms below a theory operation.

Theory variables retain the AtomMap convention `i + 1`. Tseitin variables
are above that range, indexed by their graph node. Gaps are permitted.
The optional atom test can share opaque terms using caller-supplied evidence of
equality. With no test, each opaque occurrence gets its own index. The walk
visits Boolean occurrences even in a shared source term, and using an atom
test searches the table linearly for each occurrence.
-/

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Clausification

open Std.Sat (AIG)

variable {U : Type} {A : Uflia.Signature U}

/-- A successful comparison certifies equality. False may decline a match. -/
structure AtomTest (A : Uflia.Signature U) where
  compare : Uflia.Formula A → Uflia.Formula A → Bool
  sound : ∀ {p q}, compare p q = true → p = q

/-- The theory table and the Boolean circuit for one conjunction of assertions. -/
structure Skeleton (A : Uflia.Signature U) where
  atoms : AtomMap A
  entry : AIG.Entrypoint Nat

namespace Build

/-- The atom table can grow by appending. -/
structure Prefix (xs ys : Array (Uflia.Formula A)) : Prop where
  size_le : xs.size ≤ ys.size
  get_eq : ∀ i (h : i < xs.size), ys[i]'(Nat.lt_of_lt_of_le h size_le) = xs[i]

theorem Prefix.refl (xs : Array (Uflia.Formula A)) : Prefix xs xs := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Prefix.trans {xs ys zs : Array (Uflia.Formula A)}
    (h : Prefix xs ys) (k : Prefix ys zs) : Prefix xs zs :=
  ⟨Nat.le_trans h.size_le k.size_le, fun i hi =>
    (k.get_eq i (Nat.lt_of_lt_of_le hi h.size_le)).trans (h.get_eq i hi)⟩

theorem Prefix.push (xs : Array (Uflia.Formula A)) (p : Uflia.Formula A) :
    Prefix xs (xs.push p) := ⟨by simp, fun i hi => by simp [Array.getElem_push_lt, hi]⟩

/-- An intermediate graph preserves both input prefixes. -/
structure Step (xs : Array (Uflia.Formula A)) (aig : AIG Nat) extends Skeleton A where
  atomsPrefix : Prefix xs toSkeleton.atoms.formulas
  graphPrefix : AIG.IsPrefix aig.decls toSkeleton.entry.aig.decls

theorem graphTrans {a b c : AIG Nat}
    (h : AIG.IsPrefix a.decls b.decls) (k : AIG.IsPrefix b.decls c.decls) :
    AIG.IsPrefix a.decls c.decls :=
  ⟨Nat.le_trans h.size_le k.size_le, fun i hi =>
    (k.idx_eq i (Nat.lt_of_lt_of_le hi h.size_le)).trans (h.idx_eq i hi)⟩

def Step.after {xs : Array (Uflia.Formula A)} {aig : AIG Nat}
    (first : Step xs aig) (last : Step first.atoms.formulas first.entry.aig) : Step xs aig :=
  ⟨last.toSkeleton, first.atomsPrefix.trans last.atomsPrefix,
    graphTrans first.graphPrefix last.graphPrefix⟩

def applyGate {xs : Array (Uflia.Formula A)} {aig : AIG Nat}
    {Input : AIG Nat → Type} (gate : (g : AIG Nat) → Input g → AIG.Entrypoint Nat)
    [AIG.LawfulOperator Nat Input gate] (input : Input aig) : Step xs aig :=
  ⟨⟨⟨xs⟩, gate aig input⟩, .refl xs, AIG.LawfulOperator.isPrefix_aig aig input⟩

def constant (xs : Array (Uflia.Formula A)) (aig : AIG Nat) (b : Bool) : Step xs aig :=
  ⟨⟨⟨xs⟩, ⟨aig, aig.mkConstCached b⟩⟩, .refl xs, .rfl⟩

def atom (test : Option (AtomTest A)) (xs : Array (Uflia.Formula A))
    (aig : AIG Nat) (p : Uflia.Formula A) : Step xs aig :=
  match test.bind (fun t => xs.findFinIdx? (t.compare p)) with
  | some i => applyGate AIG.mkAtomCached i.val
  | none =>
    let new : Step (xs.push p) aig := applyGate AIG.mkAtomCached xs.size
    ⟨new.toSkeleton, .push xs p, new.graphPrefix⟩

def unary {xs : Array (Uflia.Formula A)} {aig : AIG Nat} (p : Step xs aig) : Step xs aig :=
  p.after (applyGate AIG.mkNotCached p.entry.ref)

def binary {xs : Array (Uflia.Formula A)} {aig : AIG Nat}
    (gate : (g : AIG Nat) → AIG.BinaryInput g → AIG.Entrypoint Nat)
    [AIG.LawfulOperator Nat AIG.BinaryInput gate]
    (p : Step xs aig) (q : Step p.atoms.formulas p.entry.aig) : Step xs aig :=
  p.after (q.after (applyGate gate ⟨p.entry.ref.cast q.graphPrefix.size_le, q.entry.ref⟩))

def ternary {xs : Array (Uflia.Formula A)} {aig : AIG Nat} (p : Step xs aig)
    (q : Step p.atoms.formulas p.entry.aig)
    (r : Step q.atoms.formulas q.entry.aig) : Step xs aig :=
  p.after (q.after (r.after (applyGate AIG.mkIfCached
    ⟨p.entry.ref.cast (Nat.le_trans q.graphPrefix.size_le r.graphPrefix.size_le),
      q.entry.ref.cast r.graphPrefix.size_le, r.entry.ref⟩)))

def formula (test : Option (AtomTest A)) {sort : Uflia.SortCode U}
    (p : Uflia.Term A sort) (xs : Array (Uflia.Formula A)) (aig : AIG Nat) :
    sort = .bool → Step xs aig :=
  match p with
  | .var i => i.elim0
  | .app op args =>
    match (show Uflia.Operation A _ _ _ from op) with
    | .boolean b => fun _ => constant xs aig b
    | .not => fun _ => unary (formula test (args 0) xs aig rfl)
    | .and => fun _ =>
      let l := formula test (args 0) xs aig rfl
      binary AIG.mkAndCached l (formula test (args 1) l.atoms.formulas l.entry.aig rfl)
    | .or => fun _ =>
      let l := formula test (args 0) xs aig rfl
      binary AIG.mkOrCached l (formula test (args 1) l.atoms.formulas l.entry.aig rfl)
    | .eq .bool => fun _ =>
      let l := formula test (args 0) xs aig rfl
      binary AIG.mkBEqCached l (formula test (args 1) l.atoms.formulas l.entry.aig rfl)
    | .ite .bool => fun _ =>
      let c := formula test (args 0) xs aig rfl
      let l := formula test (args 1) c.atoms.formulas c.entry.aig rfl
      ternary c l (formula test (args 2) l.atoms.formulas l.entry.aig rfl)
    | .uf symbol => fun h =>
      atom test xs aig (cast (congrArg (Uflia.Term A) h) (.app (.uf symbol) args))
    | .le => fun _ => atom test xs aig (.app .le args)
    | .lt => fun _ => atom test xs aig (.app .lt args)
    | .eq .int => fun _ => atom test xs aig (.app (.eq .int) args)
    | .eq (.user s) => fun _ => atom test xs aig (.app (.eq (.user s)) args)
    | .integer _ | .add | .sub | .scale _ | .ite .int | .ite (.user _) => fun h => nomatch h
termination_by structural p

def problem (test : Option (AtomTest A))
    (Γ : Uflia.Problem A) (xs : Array (Uflia.Formula A)) (aig : AIG Nat) : Step xs aig :=
  match Γ with
  | [] => constant xs aig true
  | p :: ps =>
    let l := formula test p xs aig rfl
    binary AIG.mkAndCached l (problem test ps l.atoms.formulas l.entry.aig)

end Build

/-- Extract the Boolean skeleton, starting with an empty theory table. -/
def skeleton (Γ : Uflia.Problem A) (test : Option (AtomTest A) := none) : Skeleton A :=
  (Build.problem test Γ #[] AIG.empty).toSkeleton

/-- Relabel an AIG node into the shared DIMACS variable space. -/
def Skeleton.variable (s : Skeleton A) (node : Nat) : Nat :=
  match s.entry.aig.decls[node]? with
  | some (.atom i) => if i < s.atoms.formulas.size then i + 1 else s.atoms.formulas.size + node + 1
  | _ => s.atoms.formulas.size + node + 1

/-- Convert a zero-based node literal to signed DIMACS syntax after renumbering. -/
def Skeleton.literal (s : Skeleton A) (l : Nat × Bool) : SAT.Lit :=
  if l.2 then Int.ofNat (s.variable l.1) else -(Int.ofNat (s.variable l.1))

/-- Clausal Boolean constraints, including a unit asserting the conjunction's output. -/
def Skeleton.cnf (s : Skeleton A) : SAT.CNF :=
  (AIG.toCNF s.entry).clauses.toList.map (fun C => C.literals.map s.literal)

/-- Project onto the original atom variables, discarding the auxiliary variables. -/
def Skeleton.atomAssignment (s : Skeleton A) (τ : Assignment) (i : Nat) : Bool :=
  if i < s.atoms.formulas.size then τ (i + 1) else false

/-- Decode a signed theory variable, ignoring zero and auxiliary variables. -/
def Skeleton.theoryLiteral? (s : Skeleton A) (l : SAT.Lit) : Option (Literal s.atoms) :=
  match l.var with
  | 0 => none
  | i + 1 => if h : i < s.atoms.formulas.size then some ⟨⟨i, h⟩, l.pos⟩ else none

/-- Keep just the signed assumptions that can be sent to the theory oracle. -/
def Skeleton.projectTrail (s : Skeleton A) (trail : List SAT.Lit) : Trail s.atoms :=
  trail.filterMap s.theoryLiteral?

/-- Extend atom values by evaluating every auxiliary node in the graph. -/
def Skeleton.extend (s : Skeleton A) (τ : Assignment) : Assignment
  | 0 => false
  | v + 1 =>
    if v < s.atoms.formulas.size then τ (v + 1)
    else
      let node := v - s.atoms.formulas.size
      if h : node < s.entry.aig.decls.size then
        AIG.denote (s.atomAssignment τ) ⟨s.entry.aig, ⟨node, false, h⟩⟩
      else false

end Silmaril.Logic.Smt.DPLLT.Clausification
