module

public import Silmaril.SSA.LexicalReflection.Quotation.Defs
import Silmaril.Proofs.SSA.LexicalReflection.Quotation

/-! Sequential composition, lexical loops and the λ_iter quotation. -/

public section

namespace SSA.LexicalReflection

open Rgn LexEquations

variable {S : Sig} {Γ Δ K L : Ctx S} {A B C : S.Ty} {ε : Eff}

theorem bind_paper {r : Rgn S Γ [A]} {k : Rgn S (A :: Γ) L} (hr : IsPaper r) (hk : IsPaper k) :
    IsPaper (bindR r k) :=
  Proofs.bind_paper hr hk

theorem bind_congr {r s : Rgn S Γ [A]} {k l : Rgn S (A :: Γ) L}
    (h : RegionEq r s) (e : RegionEq k l) : RegionEq (bindR r k) (bindR s l) :=
  Proofs.bind_congr h e

theorem bind_ret (r : Rgn S Γ [A]) : bindR r (ret (.var .z)) = r :=
  Proofs.bind_ret r

theorem ret_bind (v : Tm S .pure Γ A) (k : Rgn S (A :: Γ) L) :
    bindR (ret v) k = k.subst₁ v :=
  Proofs.ret_bind v k

theorem single_wk (k : Rgn S (A :: Γ) L) :
    (single k).wk (B := B) = single (k.ren Ren.wk.lift) :=
  Proofs.single_wk k

theorem bind_lsubst (r : Rgn S Γ [A]) (k : Rgn S (A :: Γ) K) (f : LSubst S Γ K L) :
    (bindR r k).lsubst f = bindR r (k.lsubst f.wk) :=
  Proofs.bind_lsubst r k f

theorem bind_assoc (r : Rgn S Γ [A]) (k : Rgn S (A :: Γ) [B]) (l : Rgn S (B :: Γ) L) :
    bindR (bindR r k) l = bindR r (bindR k (l.ren Ren.wk.lift)) :=
  Proofs.bind_assoc r k l

theorem bind_lren (r : Rgn S Γ [A]) (k : Rgn S (A :: Γ) K) (κ : Ren K L) :
    (bindR r k).lren κ = bindR r (k.lren κ) :=
  Proofs.bind_lren r k κ

theorem bind_ren (r : Rgn S Γ [A]) (k : Rgn S (A :: Γ) K) (ρ : Ren Γ Δ) :
    (bindR r k).ren ρ = bindR (r.ren ρ) (k.ren ρ.lift) :=
  Proofs.bind_ren r k ρ

theorem bind_subst (r : Rgn S Γ [A]) (k : Rgn S (A :: Γ) K) (σ : Subst Γ Δ) :
    (bindR r k).subst σ = bindR (r.subst σ) (k.subst σ.lift) :=
  Proofs.bind_subst r k σ

theorem loop_congr {r r' : Rgn S Γ [A]} {s s' : Rgn S (A :: Γ) (A :: L)}
    (h : RegionEq r r') (e : RegionEq s s') : RegionEq (loop r s) (loop r' s') :=
  Proofs.loop_congr h e

theorem loop_subst (r : Rgn S Γ [A]) (s : Rgn S (A :: Γ) (A :: L)) (σ : Subst Γ Δ) :
    (loop r s).subst σ = loop (r.subst σ) (s.subst σ.lift) :=
  Proofs.loop_subst r s σ

theorem loop_ren (r : Rgn S Γ [A]) (s : Rgn S (A :: Γ) (A :: L)) (ρ : Ren Γ Δ) :
    (loop r s).ren ρ = loop (r.ren ρ) (s.ren ρ.lift) :=
  Proofs.loop_ren r s ρ

theorem route_paper (B A : S.Ty) : IsPaper (route (Γ := Γ) B A) :=
  Proofs.route_paper B A

theorem quote_paper (a : Tm S ε Γ A) : IsPaper (quote a) :=
  Proofs.quote_paper a

theorem quote_up (a : Tm S .pure Γ A) : quote (a.up (ε := ε)) = quote a :=
  Proofs.quote_up a

theorem quote_ren (a : Tm S ε Γ A) (ρ : Ren Γ Δ) :
    quote (a.ren ρ) = (quote a).ren ρ :=
  Proofs.quote_ren a ρ

theorem bind_let (a : Tm S ε Γ A) (r : Rgn S (A :: Γ) [B]) (k : Rgn S (B :: Γ) L) :
    bindR (.let_ a r) k = .let_ a (bindR r (k.ren Ren.wk.lift)) :=
  Proofs.bind_let a r k

theorem bind_case (a : Tm S ε Γ (.sum A B)) (r : Rgn S (A :: Γ) [C])
    (s : Rgn S (B :: Γ) [C]) (k : Rgn S (C :: Γ) L) :
    bindR (.case a r s) k = .case a (bindR r (k.ren Ren.wk.lift)) (bindR s (k.ren Ren.wk.lift)) :=
  Proofs.bind_case a r s k

theorem bind_letpair (a : Tm S ε Γ (.prod A B)) (r : Rgn S (B :: A :: Γ) [C])
    (k : Rgn S (C :: Γ) L) :
    bindR (.letpair a r) k = .letpair a (bindR r (k.ren (Ren.wk.comp Ren.wk).lift)) :=
  Proofs.bind_letpair a r k

end SSA.LexicalReflection
