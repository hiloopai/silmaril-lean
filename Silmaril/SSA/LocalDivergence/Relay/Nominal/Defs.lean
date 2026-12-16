module

public import Silmaril.SSA.LocalDivergence.Relay.Defs

/-!
# Names and resources of the relay

Finite permutations rename keys and lock identifiers, leaving all levels unchanged.
The register holds at most one message. These instances use Neel Krishnaswami's
nominal pool calculus. See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay

open Nom SepAlg
open scoped ProdAlg

def Formula.rename (π : FinPerm ℤ) : Formula → Formula
  | .channel => .channel
  | .done => .done
  | .credential c => .credential (π • c)
  | .sign y x n => .sign (π y) (π x) n
  | .send wire y c i => .send (π wire) (π y) (π • c) i

def Msg.rename (π : FinPerm ℤ) : Msg → Msg
  | .idle => .idle
  | .hello y => .hello (π y)
  | .key x => .key (π x)
  | .proof ℓ y x n => .proof (π ℓ) (π y) (π x) n

instance : MulAction (FinPerm ℤ) Formula where
  smul := Formula.rename
  one_smul f := by
    change Formula.rename 1 f = f
    cases f <;> simp [Formula.rename]
  mul_smul π ρ f := by
    change Formula.rename (π * ρ) f = Formula.rename π (Formula.rename ρ f)
    cases f <;> simp [Formula.rename, mul_smul]

instance : MulAction (FinPerm ℤ) Msg where
  smul := Msg.rename
  one_smul m := by cases m <;> rfl
  mul_smul π ρ m := by cases m <;> rfl

def creditNames : Credit → Finset ℤ
  | .inl _ => ∅
  | .inr a => {a}

def Formula.names : Formula → Finset ℤ
  | .channel | .done => ∅
  | .credential c => creditNames c
  | .sign y x _ => {y, x}
  | .send wire y c _ => insert wire (insert y (creditNames c))

def Msg.names : Msg → Finset ℤ
  | .idle => ∅
  | .hello y => {y}
  | .key x => {x}
  | .proof ℓ y x _ => {ℓ, y, x}

@[scoped simp] theorem smul_credit_inl (π : FinPerm ℤ) (k : ℕ) :
    π • (Sum.inl k : Credit) = .inl k := rfl

@[scoped simp] theorem smul_credit_inr (π : FinPerm ℤ) (x : ℤ) :
    π • (Sum.inr x : Credit) = .inr (π x) := rfl

theorem fixes_credit (π : FinPerm ℤ) (c : Credit) :
    π • c = c ↔ ∀ a ∈ creditNames c, π a = a := by
  cases c <;> simp only [smul_credit_inl, smul_credit_inr] <;> simp [creditNames]

theorem Formula.fixes (π : FinPerm ℤ) (f : Formula) :
    π • f = f ↔ ∀ a ∈ f.names, π a = a := by
  change Formula.rename π f = f ↔ _
  cases f <;> simp [Formula.rename, Formula.names, fixes_credit]

theorem Msg.fixes (π : FinPerm ℤ) (m : Msg) :
    π • m = m ↔ ∀ a ∈ m.names, π a = a := by
  change Msg.rename π m = m ↔ _
  cases m <;> simp [Msg.rename, Msg.names]

instance : Nominal ℤ Formula where
  exists_supports f := ⟨f.names, fun π h => (f.fixes π).2 h⟩

instance : Nominal ℤ Msg where
  exists_supports m := ⟨m.names, fun π h => (m.fixes π).2 h⟩

instance argNames : ∀ op, Nominal ℤ (sig.Arg op)
  | .pick | .read | .wait => inferInstanceAs (Nominal ℤ Unit)
  | .write => inferInstanceAs (Nominal ℤ Msg)

instance retNames : ∀ op, Nominal ℤ (sig.Ret op)
  | .pick => inferInstanceAs (Nominal ℤ (ℤ × ℕ))
  | .read => inferInstanceAs (Nominal ℤ Msg)
  | .write => inferInstanceAs (Nominal ℤ Unit)
  | .wait => inferInstanceAs (Nominal ℤ PEmpty)

instance worldAlg : NomSepAlg ℤ World where
  toNominal := inferInstance
  Join := OJoin
  emp := none
  join_comm := OJoin.comm
  join_assoc := OJoin.assoc
  join_emp := OJoin.none_right
  join_func := OJoin.func
  join_cancel := OJoin.cancel
  -- Both cell joins in the implication for OJoin.map reduce to False.
  join_smul π _ _ _ h := OJoin.map (f := fun b : Excl Msg => π • b) (fun hc => hc) h

scoped instance : SepAlg World := worldAlg.toSepAlg

scoped instance : SepAlg (Tok ℤ Formula) :=
  (inferInstance : NomSepAlg ℤ (Tok ℤ Formula)).toSepAlg

scoped instance : SepAlg PartR := (inferInstance : NomSepAlg ℤ PartR).toSepAlg

end SSA.LocalDivergence.Relay
