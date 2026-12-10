module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Thms

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Datatype

open Silmaril.Logic Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.FromLem
open Silmaril.Logic.HOL4.FromLem.Datatype
open Lem
open Lem.Datatype (Group Header)
open Lem.Datatype.Adapter (anchor Exposes)

private theorem uncurried {T : Core.TypeModel} {n k} (δ : Core.TyEnv n)
    (as : Fin k → Core.Ty n) (b : Core.Ty n) :
    Function.Injective (Core.Curried.uncurry δ as b) := by
  induction k with
  | zero => intro f g e; exact congrFun e (fun i => i.elim0)
  | succ k ih =>
    intro f g e
    funext x
    apply ih (fun j => as j.succ)
    funext xs
    have eq := congrFun e (Fin.cases x xs : Core.Curried.Args δ as)
    simpa only [Core.Curried.uncurry, Fin.cases_zero, Fin.cases_succ] using eq

variable {H : Header} {G : Group H} {O : TypeOps} {B : Library O} {S : Signature O} {p : Mapping.Plan}
  {w v : Elaboration.World} {i : H.Index} {c : G.Tag i} {x : String}

theorem linked (e : Elaboration.Extension w v) {h : G.Realizes w.types}
    (src : Exposes w.frame h i c x) (b : Bindings G anchor p B S) (name : (b i c).route.source = H.modulePath ++ [x])
    (N : Model S) {n : Nat} (σ : Fin n → Ty O 0) (args : Fin H.params → Core.Ty n)
    (ok : letI := w.types
      AgreesAt b.link (h.model.reduct (includeCtors G anchor)) N σ ⟨_, .mk i c, args⟩) :
    letI := w.types
    ∃ a : Mapping.Visible p v B S (ctorScheme G anchor i c), a.route = (b i c).route ∧
      AgreesAt (Mapping.link p v B S) ((v.runtimeAt e.types_eq).reduct (Mapping.forget p v B S)) N σ
        ⟨_, a, args⟩ := by
  let _ := w.types
  obtain ⟨z, hz, law⟩ := src.after e
  let a : Mapping.Visible p v B S (ctorScheme G anchor i c) :=
    ⟨z, (b i c).route, (b i c).listed, name.symm ▸ hz, (b i c).covers, (b i c).declared⟩
  refine ⟨a, rfl, HEq.trans ok ?_⟩
  let δ := params N.families (fun j => (ty B (args j)).subst σ)
  apply heq_of_eq
  apply uncurried δ (G.args anchor i c) (H.self anchor i)
  exact funext fun xs => (h.ctor_eq anchor i c δ xs).trans (law δ xs).symm

end Silmaril.Proofs.Logic.HOL4.FromLem.Datatype
