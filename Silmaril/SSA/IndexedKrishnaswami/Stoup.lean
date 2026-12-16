module

public import Silmaril.SSA.IndexedKrishnaswami.Substitution

/-!
# Substitution for the distinguished linear variable

Adapted from Neel Krishnaswami's λ_lab and EEC†. A data binder weakens
the replacement. A new stoup shadows the old one, including in every
arm of an indexed computation match. No surrounding node is normalized.
-/

@[expose] public section

namespace SSA.Indexed

variable {S : Sig} {d : Dialect}

namespace Control

def wk {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {A : S.Ty} (t : Control d S Γ L P) :
    Control d S (A :: Γ) L P :=
  t.subst (Subst.ofRen Ren.wk)

def ssubst {Γ : Ctx S} {L₀ L : S.LTy} {P : S.CTy} :
    Control d S Γ L P → Control d S Γ L₀ (.lab L) → Control d S Γ L₀ P
  | .stoup, t => t
  | .lam r, t => .lam (r.ssubst t.wk)
  | .fix s u, t => .fix (s.ssubst t) u
  | .app s v, t => .app (s.ssubst t) v
  | .let_ v r, t => .let_ v (r.ssubst t.wk)
  | .op f v r, t => .op f v (r.ssubst t.wk)
  | .letpair v r, t => .letpair v (r.ssubst t.wk.wk)
  | .slet s u, t => .slet (s.ssubst t) u
  | .tuple f A xs, t => .tuple f A (fun i => (xs i).ssubst t)
  | .get f A i u, t => .get f A i (u.ssubst t)
  | .cases f A v k, t => .cases f A v (fun i => (k i).ssubst t.wk)

@[simp] theorem expand_wk {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {A : S.Ty}
    (t : Control d S Γ L P) : (t.wk (A := A)).expand = t.expand.wk := by
  rw [wk, expand_subst, LTm.subst_ofRen]

end Control

namespace Comp

open SSA.EEC (VTy Cmp Stoup)

def wk {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {P : SSA.EEC.CTy S.Base} {A : VTy S.Base}
    (t : Comp d S Γ Δ P) : Comp d S (A :: Γ) Δ P :=
  t.subst (SSA.EEC.Subst.ofRen SSA.EEC.Ren.wk)

/-- Generalize the source stoup index for structural recursion. -/
def ssubstOf {Γ : SSA.EEC.Ctx S} {Δ D : Stoup S} {P Q : SSA.EEC.CTy S.Base} :
    Comp d S Γ D Q → D = some P → Comp d S Γ Δ P → Comp d S Γ Δ Q
  | .let_ v u, h, t => .let_ v (u.ssubstOf h t.wk)
  | .letpair v u, h, t => .letpair v (u.ssubstOf h t.wk.wk)
  | .stoup, rfl, t => t
  | .lapp v u, h, t => .lapp v (u.ssubstOf h t)
  | .slet u k, h, t => .slet (u.ssubstOf h t) k
  | .letstar u k, h, t => .letstar (u.ssubstOf h t) k
  | .tens v u, h, t => .tens v (u.ssubstOf h t)
  | .lettens u k, h, t => .lettens (u.ssubstOf h t) k
  | .lam u, h, t => .lam (u.ssubstOf h t.wk)
  | .app u v, h, t => .app (u.ssubstOf h t) v
  | .opl f v u, h, t => .opl f v (u.ssubstOf h t)
  | .iter s b, h, t => .iter (s.ssubstOf h t) b
  | .fix s b, h, t => .fix (s.ssubstOf h t) b
  | .tuple f A xs, h, t => .tuple f A (fun i => (xs i).ssubstOf h t)
  | .get f A i u, h, t => .get f A i (u.ssubstOf h t)
  | .tag f A i u, h, t => .tag f A i (u.ssubstOf h t)
  | .cases f A v k, h, t => .cases f A v (fun i => (k i).ssubstOf h t.wk)
  | .matchSum f A u k, h, t => .matchSum f A (u.ssubstOf h t) k

def ssubst {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {P Q : SSA.EEC.CTy S.Base} :
    Comp d S Γ (some P) Q → Comp d S Γ Δ P → Comp d S Γ Δ Q
  | u, t => u.ssubstOf rfl t

@[simp] theorem expand_wk {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {P : SSA.EEC.CTy S.Base}
    {A : VTy S.Base} (t : Comp d S Γ Δ P) : (t.wk (A := A)).expand = t.expand.wk := by
  rw [wk, expand_subst, Cmp.subst_ofRen]

end Comp
end SSA.Indexed
