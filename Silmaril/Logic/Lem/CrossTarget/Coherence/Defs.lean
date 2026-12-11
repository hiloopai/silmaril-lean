module

public import Silmaril.Logic.Lem.Classes.Interpretation.Thms
public import Silmaril.Logic.Lem.ToHOL.Defs

/-! # Observations of ordered instance search at specialized source references -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Coherence
open Core Classes
variable {D : TypeModel} {F : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n}
    (M : Model F) (δ : TyEnv n) (locals : Values D δ)

/-- The ordered choice must exist and every required parameter must be supplied. -/
def Supplies (rs : List (Entry F)) (g : Goal n) (v : Val δ g.dict) : Prop :=
  ∃ p : Evidence F g, Selected rs p ∧ p.interpret M δ locals = some v

abbrev Args (D : TypeModel) (δ : TyEnv n) (r : Ref (source F) n) := Env δ ((Symbol.signature r.sym).domains r.args)

def SuppliesAll (rs : List (Entry F)) (r : Ref (source F) n) (ds : Args D δ r) : Prop :=
  ∀ i, Supplies M δ locals rs ((Symbol.signature r.sym).goals r.args i) (ds i)

/-- Preserve a successful lookup up to exactly what this reference consumes.
For a class method this only observes one field of one dictionary. -/
def Preserves (rs ts : List (Entry F)) (r : Ref (source F) n) : Prop :=
  ∀ ds, SuppliesAll M δ locals rs r ds → ∃ es, SuppliesAll M δ locals ts r es ∧
    Symbol.meaning M δ r.sym r.args ds = Symbol.meaning M δ r.sym r.args es

def OnUses (rs ts : List (Entry F)) (u : Term (source F) Γ a) : Prop :=
  ∀ r ∈ ToHOL.refs u, Preserves M δ locals rs ts r

/-- A single value exists for both interpretations for every assignment.
Thus this check cannot accept by failing to supply a dictionary. -/
def CommonValue (q : Qualified) (rs ts : List (Entry F)) (r : Ref (source F) q.plain.arity) : Prop :=
  ∀ (δ : TyEnv q.plain.arity) (ds : Env δ (q.domains Ty.param)),
    ∃ v, Denotes (Γ := Fin.elim0) M rs δ (q.arguments ds) (.global r) (fun j => j.elim0) v ∧
      Denotes (Γ := Fin.elim0) M ts δ (q.arguments ds) (.global r) (fun j => j.elim0) v

end Silmaril.Logic.Lem.CrossTarget.Coherence
