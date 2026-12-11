module

public import Silmaril.Logic.Isabelle.HOL.Native.Optional.Thms
public import Silmaril.Logic.Lem.Library.Collections.Client.Thms
import Silmaril.Logic.Lem.Library.Collections.Adapter.Thms

/-! # Isabelle's Map.lookup k m is application m k

Use the result codec retained by the standard linker. No declaration
or target constant stands for the lookup operation. -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Maps

open Core Library.Collections
open Indreln.Source.Adapter (Results)
open Isabelle.HOL.Native.Optional (rep predTy mapAdd addQuote)
open HOLLight (Carrier Eval)

universe u
variable {K V : Type} {A B : Carrier.{u}} (i : K ≃ A.val) (j : V ↪ B.val)

/-- A partial function represented by its graph. -/
noncomputable def table (m : Map.Table K V) : A → B → Carrier.bool.{u} :=
  fun x => rep B ((m (i.symm x)).map j)

theorem table_apply (m : Map.Table K V) (k : K) :
    table i j m (i k) = rep B ((m k).map j) := by rw [table, i.symm_apply_apply]

theorem table_injective : Function.Injective (table i j) := by
  intro m n h
  exact funext fun k => j.optionMap.injective (Isabelle.HOL.Native.Optional.rep_injective B
    ((table_apply i j m k).symm.trans ((congrFun h (i k)).trans (table_apply i j n k))))

theorem add_value (m n : Map.Table K V) :
    mapAdd A B (table i j m) (table i j n) = table i j (Map.prefer n m) := by
  funext x
  unfold table Map.prefer
  rw [Isabelle.HOL.Native.Optional.add_rep]; cases n (i.symm x) <;> rfl

local notation "keyTy" => Ty.param (0 : Fin 2)
local notation "valTy" => Ty.param (1 : Fin 2)

variable {D : TypeModel} (h : Carriers D) (δ : TyEnv 2)
variable {r : Elaboration.Rules} {inputs : List Surface.File} {path : Elaboration.Key}
  {b : Elaboration.DevelopmentWith r D inputs}
  {sig : HOLLight.Signature} {Γ : List HOLLight.Ty} {N : HOLLight.Model.{u} sig}
  {ρ : HOLLight.TypeValuation.{u}} {ν : HOLLight.FreeEnv N ρ} {η : HOLLight.BoundEnv N ρ Γ}
  {C E : HOLLight.Ty}

/-- Apply this to the evidence in `Client.lookup_realized`. The result
is independent of the MapKeyType dictionary. The two operands can be
open terms. Their representations can vary with the assignment. -/
theorem lookup_eval (codec : Results D) (ok : Realized .lookup (h.lookup codec) b.world.frame)
    (v : Shallow.Value b path Op.lookup.profile.lower) (key : v.key = Op.lookup.slot.key)
    (ds : Env δ (Op.lookup.profile.domains Ty.param))
    (i : (δ 0).carrier ≃ (HOLLight.Value N ρ C).val)
    (j : (δ 1).carrier ↪ (HOLLight.Value N ρ E).val)
    {m : Val δ (mapTy keyTy valTy)} {k : (δ 0).carrier} {M K : HOLLight.Tm}
    (hm : Eval N ρ ν η M (.arr C (predTy E)) (table i j (h.table δ keyTy valTy m)))
    (hk : Eval N ρ ν η K C (i k)) :
    let result := Curried.uncurry δ (Op.lookup.profile.domains Ty.param) Op.lookup.profile.plain.body
      (v.apply δ) ds k m
    Eval N ρ ν η (.app M K) (predTy E)
      (rep (HOLLight.Value N ρ E) (((codec.maybeAt δ valTy).symm result).map j)) := by
  dsimp only
  erw [ok.shallow v key δ ds, h.lookup_eq]
  exact table_apply i j (h.table δ keyTy valTy m) k ▸ hm.app hk

/-- In a Standard Isabelle development, compile the resolved `++` by
a case split on the second lookup. The job check is independent of
the keys, tables and dictionary implementations. -/
theorem union_eval {ss : Elaboration.Sources} (d : Standard.Linked .isabelle ss)
    (v : Shallow.Value d.development path Op.mapUnion.profile.lower)
    (has : d.development.files.jobs.any (Client.installs .mapUnion)) (key : v.key = Op.mapUnion.slot.key)
    (ds : @Env 2 _ d.prepared.types δ (Op.mapUnion.profile.domains Ty.param))
    (ha : C.WellFormed sig.tyOps) (hb : E.WellFormed sig.tyOps)
    (i : (δ 0).carrier ≃ (HOLLight.Value N ρ C).val)
    (j : (δ 1).carrier ↪ (HOLLight.Value N ρ E).val)
    {m n : Map.Table (δ 0).carrier (δ 1).carrier} {s t : HOLLight.Tm}
    (hs : Eval N ρ ν η s (.arr C (predTy E)) (table i j m))
    (ht : Eval N ρ ν η t (.arr C (predTy E)) (table i j n)) :
    Eval N ρ ν η (.app (.app (addQuote.{u} (Γ := Γ) ha hb).term s) t)
      (.arr C (predTy E)) (table i j (Client.merge d v δ ds m n)) := by
  rw [Client.merge_eq d v has key]
  exact add_value i j m n ▸ (((addQuote ha hb).eval N ρ ν η).app hs).app ht

end Silmaril.Logic.Lem.ToIsabelle.Maps
