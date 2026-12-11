module

public import Silmaril.Logic.Lem.Indreln.Source.Defs
public import Silmaril.Logic.Lem.Datatype.Operators.Defs
public import Silmaril.Logic.Lem.Pattern.Optional.Defs

/-! # Ordered arguments and results of generated Core functions -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter

open Core Generation

abbrev nullary (path : List String) (x : String) : TypeCtor := ⟨path, x, 0, 0⟩
abbrev named {n} (path : List String) (x : String) : Ty n :=
  .named (nullary path x) Fin.elim0 Fin.elim0

abbrev maybe : Pattern.Optional := ⟨["Maybe"], "maybe", "Nothing", "Just"⟩
abbrev maybeHead := maybe.decl.head
abbrev maybeTy {n} (a : Ty n) : Ty n := maybe.ty a
abbrev unitTy {n} : Ty n := named [] "unit"

variable {T : TypeModel} {n d m : Nat} {δ : TyEnv n}

/-- The carriers of the two standard result types in the designated model. -/
structure Results (D : TypeModel) where
  unit : Unit ≃ (D.interpret (nullary [] "unit") Fin.elim0 Fin.elim0).carrier
  maybe : ∀ a : HOL.Pointed, Option a.carrier ≃ (D.interpret maybeHead Fin.elim0 (fun _ => a)).carrier

theorem nullary_val (path : List String) (x : String) (δ : TyEnv n) :
    Val δ (named path x) = (T.interpret (nullary path x) Fin.elim0 Fin.elim0).carrier :=
  congrArg (fun v => (T.interpret (nullary path x) Fin.elim0 v).carrier) (funext fun i => i.elim0)

def Results.unitAt (r : Results T) (δ : TyEnv n) : Unit ≃ Val δ unitTy :=
  r.unit.trans (Equiv.cast (nullary_val [] "unit" δ).symm)

abbrev Results.maybeAt (r : Results T) (δ : TyEnv n) (a : Ty n) : Option (Val δ a) ≃ Val δ (maybeTy a) :=
  r.maybe (a.denote δ)

/-- No results give unit, one result is unwrapped, and longer tuples
associate to the right. -/
def bundleTy : {d : Nat} → Ctx n d → Ty n
  | 0, _ => unitTy
  | _+1, ts => Datatype.Payload.type ts

def bundle (r : Results T) (δ : TyEnv n) : {d : Nat} → (ts : Ctx n d) →
    Env δ ts → Val δ (bundleTy ts)
  | 0, _, _ => r.unitAt δ ()
  | _+1, ts, xs => Datatype.Payload.equiv δ ts xs

def withTail (a : Ty n) : {d : Nat} → Ctx n d → Ty n
  | 0, _ => a
  | _+1, ts => .prod (ts 0) (withTail a (Fin.tail ts))

def appendValue (δ : TyEnv n) {a : Ty n} (v : Val δ a) : {d : Nat} →
    (ts : Ctx n d) → Env δ ts → Val δ (withTail a ts)
  | 0, _, _ => v
  | _+1, ts, xs => (xs 0, appendValue δ v (Fin.tail ts) (Fin.tail xs))

namespace Positions

variable {σ : Signature n m} {i : Fin m} (mode : Mode (σ i).arity) (dir : Bool)

abbrev Index := {j : Fin (σ i).arity // mode.input j = dir}

/-- Project the same ordered positions in a carrier or in source type keys. -/
def indices {k} (v : Mode k) (dir : Bool) : List {j : Fin k // v.input j = dir} :=
  (List.finRange k).filterMap fun j =>
    if h : v.input j = dir then some ⟨j, h⟩ else none

def project {k} (v : Mode k) (dir : Bool) (ts : Ctx n k) : Ctx n (indices v dir).length :=
  fun j => ts ((indices v dir).get j).val

def order : List (Index mode dir) := indices mode dir

def types : Ctx n (order mode dir).length := project mode dir (σ i).types

def pack (xs : mode.Tuple T δ dir) : Env δ (types mode dir) :=
  fun j => let k := (order mode dir).get j; xs k.val k.property

theorem present (j : Index mode dir) : j ∈ order mode dir :=
  List.mem_filterMap.mpr ⟨j.val, List.mem_finRange _, by simp [j.property]⟩

def expand (xs : Env δ (types mode dir)) : mode.Tuple T δ dir := fun j h =>
  let idx : Index mode dir := ⟨j, h⟩
  let ps := order mode dir
  have he : ps.idxOf idx < ps.length := List.idxOf_lt_length_of_mem (present mode dir idx)
  have e : (ps.get ⟨ps.idxOf idx, he⟩).val = j := congrArg Subtype.val (List.getElem_idxOf he)
  e ▸ xs ⟨ps.idxOf idx, he⟩

end Positions
end Silmaril.Logic.Lem.Indreln.Source.Adapter
