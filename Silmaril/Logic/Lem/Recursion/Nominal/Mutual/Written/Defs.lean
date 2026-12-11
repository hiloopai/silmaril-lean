module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Install
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Source

/-! # Substitution from fold slots into the scope of a written equation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
open Core Indreln.Binders Directives.Inline
variable {a : Family} {i : a.Id} {c : a.G.Tag i} {F : Fragment} {I : TypeModel}
  {d : Nat} {Γ : Ctx 0 d} {x y : Ty 0}

/-- The written scope contains the recursive group, parameters and
constructor binders and any named scrutinee. It has no auxiliary functions for child slots. -/
inductive Binder (a : Family) (i : a.Id) (c : a.G.Tag i) where
  | fn (k : a.Id)
  | param (k : Fin a.pre.length)
  | field (j : a.G.Slot i c)
  deriving DecidableEq

def Binder.ty : Binder a i c → Ty 0
  | .fn k => (a.scheme k).body
  | .param k => a.pre.get k
  | .field j => a.G.args Fin.elim0 i c j

def spelling (u : Names a i c) : Binder a i c → String
  | .fn k => a.fn k
  | .param k => u.pre k
  | .field j => u.field j

def binders (a : Family) (i : a.Id) (c : a.G.Tag i) : List (Binder a i c) :=
  List.ofFn .fn ++ List.ofFn .param ++ List.ofFn .field

/-- A signed match also binds its scrutinee. Split equations have no
such binder. The reserved spelling cannot be a source identifier. -/
def slots (u : Names a i c) : List (Option (Binder a i c)) :=
  (binders a i c).map some ++ if u.parent == "#parent" then [] else [none]

def locals (u : Names a i c) := (slots u).map fun b => b.elim u.parent (spelling u)
def input (u : Names a i c) (j : Fin (locals u).length) : Option (Binder a i c) :=
  (slots u).get (j.cast (List.length_map ..))
def slotTy (b : Option (Binder a i c)) := b.elim (a.self i) Binder.ty

abbrev ctx (u : Names a i c) : Ctx 0 (locals u).length := fun j => slotTy (input u j)

def Binder.value (δ : TyEnv 0) (f : a.Table (I := I) δ) (xs : Inputs (I := I) δ a i c)
    (vs : a.Args (I := I) δ) : (b : Binder a i c) → Val δ b.ty
  | .fn k => Curried.curry δ a.pre.get _ fun args child => f k child args
  | .param k => vs k
  | .field j => xs j

def slotValue (δ : TyEnv 0) (f : a.Table (I := I) δ) (parent : Val δ (a.self i))
    (xs : Inputs (I := I) δ a i c) (vs : a.Args (I := I) δ) :
    (b : Option (Binder a i c)) → Val δ (slotTy b)
  | none => parent
  | some b => b.value δ f xs vs

def env (u : Names a i c) (δ : TyEnv 0) (f : a.Table (I := I) δ) (parent : Val δ (a.self i))
    (xs : Inputs (I := I) δ a i c) (vs : a.Args (I := I) δ) : Env δ (ctx u) :=
  fun j => slotValue δ f parent xs vs (input u j)

def var (u : Names a i c) (b : Binder a i c) : Term F (ctx u) b.ty :=
  have mem : some b ∈ slots u := by cases b <;> simp [slots, binders]
  let j : Fin (locals u).length := ⟨(slots u).idxOf (some b),
    by simpa [locals] using List.idxOf_lt_length_of_mem mem⟩
  have hit : input u j = some b := List.getElem_idxOf _
  cast (congrArg (fun z => Term F (ctx u) (slotTy z)) hit) (.var j)

def lift (t : Term F Γ x) (b : Ty 0) : Term F (Γ.push b) x := rename (shift Γ b) t

/-- Compose after the preceding parameters. This makes freshly
supplied arguments available even when a recursive call changes them. -/
def after {d} {Γ : Ctx 0 d} : {k : Nat} → (pre : Fin k → Ty 0) →
    Term F Γ (Ty.arrows pre x) → Term F Γ (.arr x y) → Term F Γ (Ty.arrows pre y)
  | 0, _, f, g => .app g f
  | _+1, pre, f, g => .lam (after (fun j => pre j.succ)
      (.app (lift f (pre 0)) (.var 0)) (lift g (pre 0)))

abbrev MapSymbol (F : Fragment) := F.Const ⟨2, Library.Lists.Mapping.mapTy⟩

def mapTerm (m : MapSymbol F) (x y : Ty 0) : Term F Γ (.arr (.arr x y) (.arr (.list x) (.list y))) :=
  .global ⟨_, m, fun i => if i.val = 0 then x else y⟩

/-- Keep the explicit lambda when the source wrote a callback. -/
def callback (explicit : Bool) (g : Term F Γ (.arr x y)) : Term F Γ (.arr x y) :=
  if explicit then .lam (.app (lift g x) (.var 0)) else g

def project (D : Hom Data.fragment F) (l : Ty 0) (g : Term F Γ (.arr x y)) :
    Term F Γ (.arr (.prod l x) y) :=
  .lam (.app (lift g (.prod l x)) (.app ((Data.snd l x).map D) (.var 0)))

def retain (D : Hom Data.fragment F) (l : Ty 0) (g : Term F Γ (.arr x y)) :
    Term F Γ (.arr (.prod l x) (.prod l y)) :=
  .lam (.app (.app ((Data.pair l y).map D) (.app ((Data.fst l x).map D) (.var 0)))
    (.app (lift g (.prod l x)) (.app ((Data.snd l x).map D) (.var 0))))

def action (D : Hom Data.fragment F) (m : MapSymbol F) (explicit : Bool) :
    {s : Datatype.Field a.H} → (r : Read a s) → Term F Γ (s.type Fin.elim0) →
      Term F Γ (.arr (.arr (a.self r.target) (a.out r.target)) r.yields)
  | _, .direct _, v => .lam (.app (.var 0) (lift v _))
  | _, .each k, v =>
    .lam (.app (.app (mapTerm m (a.self k) (a.out k)) (callback explicit (.var 0))) (lift v _))
  | _, .snd b k, v =>
    let l := b.val.erase Fin.elim0
    .lam (.app (.app (mapTerm m (.prod l (a.self k)) (a.out k)) (project D l (.var 0))) (lift v _))
  | _, .keep b k, v =>
    let l := b.val.erase Fin.elim0
    .lam (.app (.app (mapTerm m (.prod l (a.self k)) (.prod l (a.out k))) (retain D l (.var 0))) (lift v _))

def replacement (u : Names a i c) (D : Hom Data.fragment F) (m : MapSymbol F) (explicit : Bool) :
    (b : Local a i c) → Term F (ctx u) b.ty
  | .parameter k => var u (.param k)
  | .field j => var u (.field j)
  | .call j r => after a.pre.get (var u (.fn r.target)) (action D m explicit r (var u (.field j)))

def restore (u : Names a i c) (D : Hom Data.fragment F) (m : MapSymbol F) (explicit : Bool) :
    Sub F u.ctx (ctx u) :=
  fun k => replacement u D m explicit (u.atSlot k)

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
