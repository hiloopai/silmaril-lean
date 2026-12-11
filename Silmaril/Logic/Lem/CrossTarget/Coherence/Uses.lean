module

public import Silmaril.Logic.Lem.CrossTarget.Coherence.Defs
import Silmaril.Proofs.Logic.Lem.CrossTarget.Coherence.Use

/-! # Preserving an interpretation across changes of instance table -/

public section
namespace Silmaril.Logic.Lem.CrossTarget.Coherence
open Core Classes
variable {D : TypeModel} {F : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n}
    {M : Model F} {δ : TyEnv n} {locals : Values D δ}
    {rs ts : List (Entry F)} {r : Ref (source F) n} {u : Term (source F) Γ a}

/-- Reduces dictionary supply to the interpretation of the actual ordered tree. -/
theorem supplies_iff {g : Goal n} {v : Val δ g.dict} {p : Evidence F g} (h : Selected rs p) :
    Supplies M δ locals rs g v ↔ p.interpret M δ locals = some v :=
  Proofs.supplies_iff h

theorem SuppliesAll.unique {ds es : Args D δ r}
    (x : SuppliesAll M δ locals rs r ds) (y : SuppliesAll M δ locals rs r es) : ds = es :=
  Proofs.unique x y

/-- Once both resolutions supply the arguments, equality of the value of
this specialized symbol is necessary and sufficient. -/
theorem preserves_iff {ds es : Args D δ r}
    (x : SuppliesAll M δ locals rs r ds) (y : SuppliesAll M δ locals ts r es) :
    Preserves M δ locals rs ts r ↔ Symbol.meaning M δ r.sym r.args ds = Symbol.meaning M δ r.sym r.args es :=
  Proofs.preserves_iff x y

/-- Sufficient for arbitrary qualified consumers, with no restrictions on
the factory identities, argument order inside a factory, or tree shape. -/
theorem of_supplies
    (h : ∀ i v, Supplies M δ locals rs ((Symbol.signature r.sym).goals r.args i) v →
      Supplies M δ locals ts ((Symbol.signature r.sym).goals r.args i) v) : Preserves M δ locals rs ts r :=
  fun ds hd => ⟨ds, fun i => h i _ (hd i), rfl⟩

theorem Preserves.trans {vs} (h : Preserves M δ locals rs ts r) (j : Preserves M δ locals ts vs r) :
    Preserves M δ locals rs vs r := fun ds hd =>
  let ⟨es, he, eq⟩ := h ds hd
  let ⟨fs, hf, ef⟩ := j es he
  ⟨fs, hf, eq.trans ef⟩

/-- A single global already observes the whole specialized function. -/
theorem global_iff (ρ : Env δ Γ) : Preserves M δ locals rs ts r ↔
    ∀ v, Denotes M rs δ locals (.global r) ρ v → Denotes M ts δ locals (.global r) ρ v :=
  Proofs.global_iff ρ

theorem of_retains (h : Retains rs ts u) : OnUses M δ locals rs ts u :=
  Proofs.retained h

/-- Applies under arbitrary binders. The prior success prevents vacuity
and determinacy gives reflection without requiring the reverse simulation. -/
theorem OnUses.denotes {ρ : Env δ Γ} {v : Val δ a}
    (h : OnUses M δ locals rs ts u) (e : Denotes M rs δ locals u ρ v) (x : Val δ a) :
    Denotes M ts δ locals u ρ x ↔ x = v :=
  let p := Proofs.denotes h e
  ⟨fun j => j.unique p, fun eq => eq.symm ▸ p⟩

/-- Extend the signature and reselect in an arbitrary new order. -/
theorem transport {G : Fragment} (f : Hom F G) (N : Model G) {ys : List (Entry G)}
    {ρ : Env δ Γ} {v : Val δ a} (e : Denotes (N.reduct f) rs δ locals u ρ v)
    (h : OnUses N δ locals (rs.map (Entry.map f)) ys (u.map (Symbol.map f))) (x : Val δ a) :
    Denotes N ys δ locals (u.map (Symbol.map f)) ρ x ↔ x = v :=
  h.denotes (e.transport f N Retains.refl) x

/-- Local preservation exactly characterizes preservation for all clients
built from this set of specialized references, including higher-order uses. -/
theorem contexts_iff (refs : List (Ref (source F) n)) :
    (∀ r ∈ refs, Preserves M δ locals rs ts r) ↔
    ∀ (d : Nat) (Γ : Ctx n d) (a : Ty n) (u : Term (source F) Γ a) (ρ : Env δ Γ) (x : Val δ a),
      ToHOL.refs u ⊆ refs → Denotes M rs δ locals u ρ x → Denotes M ts δ locals u ρ x :=
  Proofs.contexts_iff refs

/-- At a direct class method, differences at other fields and at the
tail of the dictionary are unobservable. -/
theorem method_iff (c : Class) (i : c.Field) (σ : Fin 1 → Ty n)
    (ds es : Env δ ((c.signature i).domains σ))
    (x : SuppliesAll M δ locals rs ⟨_, Symbol.method c i, σ⟩ ds)
    (y : SuppliesAll M δ locals ts ⟨_, Symbol.method c i, σ⟩ es) :
    Preserves M δ locals rs ts ⟨_, Symbol.method c i, σ⟩ ↔
      Dictionary.get δ (ds (0 : Fin 1)) i = Dictionary.get δ (es (0 : Fin 1)) i := by
  rw [preserves_iff x y]; simp only [Symbol.meaning]
  exact ⟨fun h => eq_of_heq ((eqRec_heq _ _).symm.trans ((heq_of_eq h).trans (eqRec_heq _ _))),
    fun h => by erw [h]; rfl⟩

open Indreln.Binders
variable {q : Qualified} {ref : Ref (source F) q.plain.arity}

theorem CommonValue.preserves (h : CommonValue M q rs ts ref) (δ : TyEnv q.plain.arity)
    (ds : Env δ (q.domains Ty.param)) :
    Preserves M δ (q.arguments ds) rs ts ref := by
  obtain ⟨v, x, y⟩ := h δ ds
  exact (global_iff (Γ := Fin.elim0) (fun j => j.elim0)).mpr fun _ hx => (hx.unique x).symm ▸ y

variable {ops : Hom Data.fragment F} (hm : M.reduct ops = Data.model) {x y : Term F q.ctx ref.type} {depth : Nat}

include hm in
theorem common_of_bodies
    (l : (Backend.mk ops rs depth).body q (.global ref) = some x)
    (t : (Backend.mk ops ts depth).body q (.global ref) = some y)
    (eq : (abstractArgs (q.domains Ty.param) x).value M = (abstractArgs (q.domains Ty.param) y).value M) :
    CommonValue M q rs ts ref :=
  Proofs.common_of_bodies hm l t eq

include hm in
/-- Both searches succeeded. An observer can now refute a common value
at one assignment. This reasoning does not apply to failed searches. -/
theorem not_common {α : Type}
    (l : (Backend.mk ops rs depth).body q (.global ref) = some x)
    (t : (Backend.mk ops ts depth).body q (.global ref) = some y)
    (δ : TyEnv q.plain.arity) (ds : Env δ (q.domains Ty.param)) (obs : Val δ ref.type → α)
    (diff : let ρ := extend (Γ := Fin.elim0) (fun j => j.elim0) ds
      obs (x.eval M δ ρ) ≠ obs (y.eval M δ ρ)) : ¬ CommonValue M q rs ts ref :=
  Proofs.not_common hm l t δ ds obs diff

end Silmaril.Logic.Lem.CrossTarget.Coherence
