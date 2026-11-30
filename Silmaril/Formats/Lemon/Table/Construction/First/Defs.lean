module
public import Silmaril.Formats.Lemon.Table.Defs

@[expose] public section
namespace Silmaril.Formats.Lemon.Table.Construction.First

inductive Nullable (g : Grammar) : String → Prop
  | rule {p : Production} : p ∈ g.rules.toList →
      (∀ slot ∈ p.rhs.toList, ∃ name, slot = .nonterminal name) →
      (∀ name, Slot.nonterminal name ∈ p.rhs.toList → Nullable g name) →
      Nullable g p.lhs

/-- A slot can contribute to FIRST when all slots before it are nullable. -/
inductive PrefixSlot (g : Grammar) : List Slot → Slot → Prop
  | head {slot rest} : PrefixSlot g (slot :: rest) slot
  | skip {name rest slot} : Nullable g name → PrefixSlot g rest slot →
      PrefixSlot g (.nonterminal name :: rest) slot

inductive Derives (g : Grammar) : String → String → Prop
  | terminal {p : Production} {slot : Slot} {token : String} :
      p ∈ g.rules.toList → PrefixSlot g p.rhs.toList slot →
      token ∈ slot.terminals → Derives g p.lhs token
  | nonterminal {p : Production} {child token : String} :
      p ∈ g.rules.toList → PrefixSlot g p.rhs.toList (.nonterminal child) →
      Derives g child token → Derives g p.lhs token

def NullableSuffix (g : Grammar) (rhs : List Slot) : Prop :=
  ∀ slot ∈ rhs, ∃ name, slot = .nonterminal name ∧ Nullable g name

def DerivesSuffix (g : Grammar) (rhs : List Slot) (token : String) : Prop :=
  ∃ slot, PrefixSlot g rhs slot ∧
    (token ∈ slot.terminals ∨ ∃ name, slot = .nonterminal name ∧ Derives g name token)

structure NullableFact where
  rank : Nat
  rule : Nat
  deriving Repr

structure TokenFact where
  token : String
  rank : Nat
  rule : Nat
  slot : Nat
  deriving Repr

structure Entry where
  name : String
  nullable : Option NullableFact
  first : List TokenFact
  deriving Repr

structure Witness where
  entries : Array Entry
  deriving Repr

def Witness.entry (w : Witness) (name : String) : Option Entry :=
  w.entries.toList.find? (fun entry => entry.name == name)

def Witness.nullableFact (w : Witness) (name : String) : Option NullableFact :=
  (w.entry name).bind (·.nullable)

def Witness.tokenFacts (w : Witness) (name : String) : List TokenFact :=
  ((w.entry name).map (·.first)).getD []

def Witness.tokenFact (w : Witness) (name token : String) : Option TokenFact :=
  (w.tokenFacts name).find? (fun fact => fact.token == token)

def Witness.nullable (w : Witness) (name : String) : Bool :=
  (w.nullableFact name).isSome

def Witness.first (w : Witness) (name token : String) : Bool :=
  (w.tokenFact name token).isSome

def nullableSlot (test : String → Bool) : Slot → Bool
  | .nonterminal name => test name
  | _ => false

def nullableSuffix (w : Witness) (rhs : List Slot) : Bool :=
  rhs.all (nullableSlot w.nullable)

/-- The initial slots up through the first nonnullable slot. -/
def prefixSlots (w : Witness) : List Slot → List Slot
  | [] => []
  | slot :: rest => slot :: if nullableSlot w.nullable slot then prefixSlots w rest else []

def firstSuffix (w : Witness) (rhs : List Slot) (token : String) : Bool :=
  (prefixSlots w rhs).any fun slot => match slot with
    | .nonterminal child => w.first child token
    | _ => slot.terminals.contains token

def checkNullable (g : Grammar) (w : Witness) (name : String) (fact : NullableFact) : Bool :=
  g.rules[fact.rule]?.any fun rule =>
    rule.lhs == name && rule.rhs.toList.all (nullableSlot fun child =>
      (w.nullableFact child).any (fun prior => prior.rank < fact.rank))

def checkToken (g : Grammar) (w : Witness) (name : String) (fact : TokenFact) : Bool :=
  g.rules[fact.rule]?.any fun rule =>
    rule.lhs == name && ((prefixSlots w rule.rhs.toList)[fact.slot]?).any fun slot =>
      match slot with
      | .nonterminal child =>
        (w.tokenFact child fact.token).any (fun prior => prior.rank < fact.rank)
      | _ => slot.terminals.contains fact.token

def checkEntry (g : Grammar) (w : Witness) (entry : Entry) : Bool :=
  (match entry.nullable with
   | none => true
   | some fact => checkNullable g w entry.name fact) &&
  entry.first.all (checkToken g w entry.name)

def checkRule (w : Witness) (p : Production) : Bool :=
  (!nullableSuffix w p.rhs.toList || w.nullable p.lhs) &&
  (prefixSlots w p.rhs.toList).all fun slot =>
    match slot with
    | .nonterminal child => (w.tokenFacts child).all (fun fact => w.first p.lhs fact.token)
    | _ => slot.terminals.all (w.first p.lhs)

def checkEntries (g : Grammar) (w : Witness) (start count : Nat) : Bool :=
  (List.range' start count).all fun i => w.entries[i]?.any (checkEntry g w)

def checkRules (g : Grammar) (w : Witness) (start count : Nat) : Bool :=
  (List.range' start count).all fun i => g.rules[i]?.any (checkRule w)

structure Exact (g : Grammar) (w : Witness) : Prop where
  nullable : ∀ name, w.nullable name = true ↔ Nullable g name
  first : ∀ name token, w.first name token = true ↔ Derives g name token

end Silmaril.Formats.Lemon.Table.Construction.First
