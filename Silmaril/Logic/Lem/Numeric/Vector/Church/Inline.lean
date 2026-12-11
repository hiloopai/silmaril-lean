module

public import Silmaril.Logic.Lem.Numeric.Vector.Church.Relation
public import Silmaril.Logic.Lem.ToHOL.Defs

/-! # Substituting closed selector terms into typed Lem programs -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church

open Core (Term Ref Fragment Hom TypeModel Model Ctx TyEnv)
variable {F G H : Fragment} {n d : Nat}

/-- Substitute at the actual type arguments of each occurrence. -/
abbrev Inline (F G : Fragment) := ∀ {n}, (r : Ref F n) → Term G Fin.elim0 (translate r.type)

def vectors : Inline fragment pure
  | _, ⟨_, .bitLit b, _⟩ => .bool b
  | _, ⟨_, .empty, ts⟩ => empty (translate (ts 0))
  | _, ⟨_, .cons w, ts⟩ => cons (translate (ts 0)) w
  | _, ⟨_, .get w i, ts⟩ => get (translate (ts 0)) w i
  | _, ⟨_, .sub w lo k h, ts⟩ => gather (translate (ts 0)) w k (Pattern.sliceIndex lo k h)

/-- Core data operations retain their meanings at the rewritten types. -/
def data : Inline Core.Data.fragment Core.Data.fragment
  | _, ⟨_, .numeral k, _⟩ => Core.Data.numeral k
  | _, ⟨_, .succ, _⟩ => Core.Data.succ
  | _, ⟨_, .cond, ts⟩ => Core.Data.cond (translate (ts 0))
  | _, ⟨_, .pair, ts⟩ => Core.Data.pair (translate (ts 0)) (translate (ts 1))
  | _, ⟨_, .fst, ts⟩ => Core.Data.fst (translate (ts 0)) (translate (ts 1))
  | _, ⟨_, .snd, ts⟩ => Core.Data.snd (translate (ts 0)) (translate (ts 1))

def Inline.map (f : Inline F G) (g : Hom G H) : Inline F H := fun r => (f r).map g

def Inline.sum (f : Inline F H) (g : Inline G H) : Inline (F.sum G) H
  | _, ⟨s, .inl c, ts⟩ => f ⟨s, c, ts⟩
  | _, ⟨s, .inr c, ts⟩ => g ⟨s, c, ts⟩

def fromPure : Hom pure G := fun _ e => nomatch e

def Inline.withVectors (f : Inline F G) : Inline (F.sum fragment) G :=
  f.sum (vectors.map fromPure)

abbrev Aligned (Γ Δ : Ctx n d) := ∀ i, Δ i = translate (Γ i)

theorem Aligned.push {Γ Δ : Ctx n d} (h : Aligned Γ Δ) (a : Core.Ty n) :
    Aligned (Γ.push a) (Δ.push (translate a)) := Fin.cases rfl h

/-- Only the instances in the existing target layout need replacements.
Proof irrelevance makes repeated occurrences agree. -/
abbrev Inline.On (G : Fragment) (rs : List (Ref F n)) :=
  (r : Ref F n) → r ∈ rs → Term G Fin.elim0 (translate r.type)

/-- Traverse every binder and application. A closed replacement can
be weakened under any binder without capturing a local. -/
def Inline.onTerm {d} {Γ Δ : Ctx n d} {a : Core.Ty n} (h : Aligned Γ Δ) :
    (t : Term F Γ a) → Inline.On G (Lem.ToHOL.refs t) → Term G Δ (translate a)
  | .var i, _ => h i ▸ Term.var i
  | .global r, code => Indreln.Binders.rename (fun i => i.elim0) (code r (.head []))
  | .bool b, _ => .bool b
  | .lam (a := a) t, code => .lam (Inline.onTerm (h.push a) t code)
  | .app u v, code =>
    .app (Inline.onTerm h u (fun r hr => code r (List.mem_append_left _ hr)))
      (Inline.onTerm h v (fun r hr => code r (List.mem_append_right _ hr)))

def Inline.term (f : Inline F G) {Γ Δ : Ctx n d} {a : Core.Ty n}
    (h : Aligned Γ Δ) (t : Term F Γ a) : Term G Δ (translate a) :=
  Inline.onTerm h t (fun r _ => f r)

def Inline.On.Sound {rs : List (Ref F n)} {T U : TypeModel} (code : Inline.On G rs)
    (M : @Model (types T) F) (N : @Model U G) (δ : TyEnv n) : Prop :=
  ∀ r hr, (relation T U δ r.type).rel (@Ref.eval _ (types T) _ M δ r)
    (@Term.value _ U _ _ N (code r hr) δ)

def Inline.closed (f : Inline F G) {a : Core.Ty n} (t : Term F Fin.elim0 a) :
    Term G Fin.elim0 (translate a) :=
  f.term (fun i => i.elim0) t

/-- The only obligations at imported symbols. Vector and data
implementations discharge their cases for arbitrary carrier models. -/
def Inline.Sound {T U : TypeModel} (f : Inline F G)
    (M : @Model (types T) F) (N : @Model U G) : Prop :=
  ∀ {n} (δ : TyEnv n) (r : Ref F n),
    (relation T U δ r.type).rel (@Ref.eval _ (types T) _ M δ r) (@Term.value _ U _ _ N (f r) δ)

def EnvRel {T U : TypeModel} (δ : TyEnv n) {Γ Δ : Ctx n d} (h : Aligned Γ Δ)
    (ρ : @Core.Env _ _ (types T) δ Γ) (σ : @Core.Env _ _ U δ Δ) : Prop :=
  ∀ i, (relation T U δ (Γ i)).rel (ρ i) (h i ▸ σ i)

end Silmaril.Logic.Lem.Numeric.Vector.Church
