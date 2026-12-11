module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Thms
public import Silmaril.Logic.Lem.Library.Collections.Map.Quantification.Thms

/-! # The two polymorphic Map quantifiers in a linked source world -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering
open Core Elaboration
open Indreln.Source.Adapter (maybeTy)

inductive Quant where
  | all | any
  deriving DecidableEq, Repr

def Quant.key : Quant → Key
  | .all => ["Map", "all"]
  | .any => ["Map", "any"]

variable {A B : Type}

def Quant.pairs : Quant → Map.Table A B → (A → B → Prop) → Prop
  | .all => Map.allPairs
  | .any => Map.anyPair

def Quant.entries : Quant → Map.Table A B → (A → B → Prop) → Prop
  | .all => Map.allEntries
  | .any => Map.anyEntry

abbrev predTy {n} (k v : Ty n) := k.arr (v.arr .bool)
abbrev callTy {n} (k v : Ty n) := (predTy k v).arr ((mapTy k v).arr .bool)
abbrev qualified {n} (k v : Ty n) := Ty.arr .bool ((dict v).arr (callTy k v))
abbrev sig : Scheme := ⟨2, qualified K V⟩
abbrev sym (w : World) (q : Quant) := Library.Lists.Inline.Check.Symbol w q.key sig.body
abbrev outer : Ctx 2 4 := (Ctx.push Fin.elim0 .bool |>.push (dict V) |>.push (predTy K V)).push KV
abbrev inner := (outer.push K).push V

variable {w : World} (i : Input w) (q : Quant)

def flip {n d} {Γ : Ctx n d} (u : Term w.frag Γ .bool) : Term w.frag Γ .bool :=
  letI := types i.base
  match q with
  | .all => u
  | .any => i.L.neg u

def test (o : Options i) (l : Slot i .lookup) (eq : Comparison i inner (maybeTy V)) :
    Term w.frag inner .bool :=
  letI := types i.base
  let x : Term w.frag inner .bool := lem_app% (Term.var 3) [.var 1, .var 0]
  let y : Term w.frag inner (maybeTy V) := lem_app% (lookup l.val K V) [.var 5, .var 1, .var 2]
  Pattern.branch i.L.data (flip i q x) (lem_app% eq.term [y, .app (just o V) (.var 0)]) (.bool false)

def template (o : Options i) (l : Slot i .lookup) (eq : Comparison i inner (maybeTy V)) (Q : Full i) :
    Body w.frag sig :=
  .lam (.lam (.lam (.lam (flip i q (every i Q (a := K) (every i Q (a := V) (test i q o l eq)))))))

/-- Agreement is required for every assignment of the two types and every residual
dictionary, predicate and map. In particular this fixes the observation
even if an output directive is present. -/
structure Definition where
  symbol : sym w q
  law : letI := types i.base
    ∀ (δ : TyEnv 2) dk dv P m, i.model sig symbol.sym δ dk dv P m = true ↔
      q.pairs m (fun k v => P k v = true)

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering
