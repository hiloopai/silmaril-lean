module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Source

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Proofs
open Core Indreln.Binders

section
variable {n k : Nat} {T : TypeModel} {S : Signature n k} {p : Prefix n} {F : Fragment}

private theorem atSlot (p : Prefix n) (unique : p.needs.Nodup) {δ : TyEnv n} (ds : @Env _ _ T δ p.domains)
    (j : Fin p.needs.length) : p.bindings.values ds (p.needs.get j) = some (ds j) := by
  simp only [Classes.Bindings.values, Prefix.bindings, List.get_eq_getElem, unique.idxOf_getElem, j.isLt, dite_true,
    Option.map_some]

private theorem cast_ref {d} {Γ : Ctx n d} {M : @Model T F} {δ : TyEnv n} {rs dicts ρ b}
    {r : Ref (Classes.source F) n} (e : r.type = b) {v}
    (h : Classes.Denotes M rs δ dicts (.global (Γ := Γ) r) ρ v) :
    Classes.Denotes M rs δ dicts (r.term e) ρ (e ▸ v) := by cases e; exact h

public theorem call_iff (a : Orders S p) (unique : p.needs.Nodup) (g : Hom a.publicSig.fragment F)
    (M : @Model T F) (δ : TyEnv n) (ds : Env δ p.domains) (rs : List (Classes.Entry F))
    {d} {Γ : Ctx n d} (ρ : Env δ Γ) (i : Fin k) (v : Val δ (ctx S i)) :
    Classes.Denotes M rs δ (p.bindings.values ds) (a.sourceCall g i) ρ v ↔
      v = locals S p ((shared S p).table (a.toShared (M.reduct g)) δ) ds i := by
  have call := ((a.align i).denotes Ty.param M δ ρ (g _ (.fn i)) rs (p.bindings.values ds) _).mpr
    ⟨ds, fun j => ⟨.need (p.needs.get j), .need _, atSlot p unique ds j⟩, rfl⟩
  have ok : Classes.Denotes M rs δ (p.bindings.values ds) (a.sourceCall g i) ρ
      (locals S p ((shared S p).table (a.toShared (M.reduct g)) δ) ds i) := by
    rw [a.forward]
    exact cast_ref (r := ⟨_, .qualified (a.spec i) (g _ (.fn i)), Ty.param ∘ (a.align i).params⟩)
      (a.align i).body call
  exact ⟨fun h => h.unique ok, fun h => h.symm ▸ ok⟩

end

variable {w s info ps xs S p a} (o : Origin w s info ps xs S p a)
    {T : TypeModel} (M : @Model T w.frag) (δ : TyEnv ps.length) (hd : M.reduct w.data = Data.model)

include hd in
public theorem denotes (f : Table (shared S p) δ Id) (ds : Env δ p.domains) (i : Fin xs.length)
    (v : Val δ (ctx S i)) :
    Classes.Denotes M o.entries δ ((p.scheme (ctx S i)).arguments ds) (o.original i) (locals S p f ds) v ↔
      v = locals S p (step o.bodies M δ f) ds i := by
  have h := (o.clause i).inserts.eval_iff hd (extend (locals S p f ds) ds) v
  erw [Classes.Bindings.values_rename, pull_inner, pull_outer, p.values (ctx S i),
    ← eval_close M δ i (o.clause i).code f ds] at h
  exact h

include hd in
public theorem equations (f : Table (shared S p) δ Id) :
    o.Equations M δ f ↔ step o.bodies M δ f = f := by
  constructor
  · intro eq
    have h (i) : env (step o.bodies M δ f) i = env f i :=
      (Datatype.uncurried δ p.domains (ctx S i)).injective
        (funext fun ds => ((denotes o M δ hd f ds i _).mp (eq i ds)).symm)
    exact funext fun z => congrFun (h z.1) z.2
  · intro eq i ds
    exact (denotes o M δ hd f ds i _).mpr (by rw [eq])

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Proofs
