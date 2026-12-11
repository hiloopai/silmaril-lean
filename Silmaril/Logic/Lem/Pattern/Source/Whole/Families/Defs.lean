module

public import Silmaril.Logic.Lem.Pattern.Partial.Standard
public import Silmaril.Logic.Lem.Reconstruction.Whole.Bundle

/-! # Source registration and meaning of the String and Set pattern families -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source.Whole.Families
open Core Elaboration Library Reconstruction.Whole
open Scalar (char string)

variable {n : Nat} {a b : Ty n} {D : TypeModel}

/-- Source cases on a carrier, independent of the operators implementing them. -/
structure Cases (D : TypeModel) (a b : Ty n) where
  empty : ∀ δ, @Val n D δ a → Prop
  more : ∀ δ, @Val n D δ a → @Val n D δ b → Prop

def bytes (base : TypeModel) : Cases (Scalar.types base) (string : Ty n) (.prod char string) where
  empty _ x := x = ([] : List UInt8)
  more _ x y := x = y.1 :: y.2

def sets (h : Collections.Carriers D) (a : Ty n) : Cases D (Collections.set a) a where
  empty δ x := h.elts δ a x = ∅
  more δ x y := h.elts δ a x = {y}

/-- Test and projection equations for both cases on arbitrary open inputs.
The selector has no specified behavior on a miss. -/
def Cases.Inverse {obs : @Observations D} {F : Fragment} {M : @Model D F} (c : Cases D a b)
    (k : @Constant D obs F n M a) {make : Closed F (.arr b a)} (v : @View D obs F n a b M (.ctor make)) : Prop :=
  letI := D
  letI := obs
  ∀ {d} {Γ : Ctx n d} (δ : TyEnv n) (ρ : Env δ Γ) (u : Term F Γ a),
    ((k.test u).eval M δ ρ = true ↔ c.empty δ (u.eval M δ ρ)) ∧
    ∀ y, ((v.test u).eval M δ ρ = true ∧ (v.select u).eval M δ ρ = y ↔ c.more δ (u.eval M δ ρ) y)

/-- Both named heads must exist and specialize. On a hit the payload
is exactly the one supplied to the subpatterns. -/
def Recognizes {obs : @Observations D} {F : Fragment} {M : @Model D F}
    (c : Cases D a b) (extra : Nat) (routes : Bool)
    (e m : Option (@Head D obs F M n)) : Prop :=
  letI := D
  letI := obs
  ∃ (z h : Head M n) (k : Constant M a) (make : Closed F (.arr b a)) (v : View M (.ctor make)),
    e = some z ∧ m = some h ∧ z.arity = 0 ∧ h.arity = extra + 1 ∧
    z.instantiate a = some (.constant k) ∧ h.instantiate a = some (.applied extra b make v) ∧
    k.route?.isSome = routes ∧ v.route?.isSome = routes ∧
    c.Inverse k v

inductive Kind where
  | bytes | sets

/-- The lexical reference reaches the locally defined value at its
complete scheme, including any dictionary arguments. -/
def Bound (f : Frame) (s : Scope) (x : String) (sig : Scheme) : Prop :=
  s.visible.values.lookup x = some (s.key x) ∧
  (f.lookup (s.key x)).map Sigma.fst = some sig ∧ (f.bodyAt (s.key x)).isSome

def Bindings (f : Frame) (s : Scope) : Kind → Prop
  | .bytes =>
    let x : Ty 1 := .param 0
    s.path = ["String"] ∧ Bound f s "empty_string" ⟨0, string⟩ ∧
      Bound f s "cons_string" ⟨0, char.arr (string.arr string)⟩ ∧
      Bound f s "string_case" ⟨1, string.arr (x.arr ((char.arr (string.arr x)).arr x))⟩
  | .sets =>
    s.path = ["Set"] ∧ Bound f s "empty" Collections.Op.empty.profile.lower ∧
      Bound f s "singleton" Collections.Patterns.singletonSlot.selected.lower ∧
      Bound f s "set_case" Collections.Op.cases.profile.lower

/-- These equations also cover qualified uses through imports. -/
def Registered (ns : Namespace) (e m : Surface.Path) : Kind → Prop
  | .bytes => Strings.Patterns.registered? ns e = some ["String", "empty_string"] ∧
      Strings.Patterns.registered? ns m = some ["String", "cons_string"]
  | .sets => Strings.Patterns.registered? ns e = none ∧ Strings.Patterns.registered? ns m = none ∧
      Collections.Patterns.registered? ns e = some false ∧ Collections.Patterns.registered? ns m = some true

instance (ns e m k) : Decidable (Registered ns e m k) := by
  cases k <;> unfold Registered <;> infer_instance

variable {t : Surface.Target} (p : Standard.Prepared t) {r : Rules}

/-- Retain both written paths and the flag. A live case scheme alone
does not make the constructor family exhaustive. -/
inductive Header (s : Scope) : {w v : World} → Extension w v → Surface.DeclNode →
    Kind → Surface.Path → Surface.Path → Prop where
  | bytes {w id e m elim} :
      Strings.Patterns.family s.path (.directive (.patternMatch .all true id [] [e,m] (some elim))) →
      Strings.Patterns.checked w.frame s →
      Header s (.id w) (.directive (.patternMatch .all true id [] [e,m] (some elim))) .bytes e m
  | sets {w id x e m elim} :
      Collections.Patterns.family s.path (.directive (.patternMatch .all false id [.ty x] [e,m] (some elim))) →
      Collections.Patterns.checked t w.frame s → p.collections?.isSome →
      Header s (.id w) (.directive (.patternMatch .all false id [.ty x] [e,m] (some elim))) .sets e m

def Issued {w v : World} (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication) : Prop :=
  pub = Strings.Patterns.publication ∧ ∃ k e m, Header p s f d.val k e m ∧
    Registered (s.install pub d.val).visible e m k

def contract : Contract := fun f s d pub _ => Issued p f s d pub

variable (inc : Component p.rules r p.types) {w : World} (hr : w.rules = some r) (hd : w.types = p.types)

/-- The resolver used by Standard at any lexical type arity, with its
actual symbol maps in the containing policy. -/
def Meaning (ns : Namespace) (e m : Surface.Path) (k : Kind) : Prop :=
  let imports := p.patternImports inc w hr hd
  letI := w.frame.types
  letI := p.patterns.observations imports.2
  ∀ ps : List String,
    let R := p.patterns.resolver imports.2 imports.1 ns ps
    match k with
    | .bytes => Recognizes ((hd.trans p.scalars.eq_types.symm).symm ▸ bytes p.types) 1 true
        (R.head? e) (R.head? m)
    | .sets => ∀ a : Ty ps.length, Recognizes (hd.symm ▸ sets p.carriers a) 0 false (R.head? e) (R.head? m)

def law : Contract.Law (contract p) := fun {w v f s d pub} _ =>
  v = w ∧ ∃ (hr : w.rules = some r) (hd : w.types = p.types) (k : Kind) (e m : Surface.Path),
    Header p s f d.val k e m ∧ Registered (s.install pub d.val).visible e m k ∧
    Meaning p inc hr hd (s.install pub d.val).visible e m k

end Silmaril.Logic.Lem.Pattern.Source.Whole.Families
