module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Redirect
public import Silmaril.SSA.StoupRead.Thms

/-!
# What the observation premise forces

New necessary condition for Neel Krishnaswami's base rules. Adapts the
exit test of `SSA.BasePreservation.Invariant` to empty inputs and to
redirection of the extra instruction in a competing derivation.
We test both equation endpoints as well as the typing conclusions.
-/

@[expose] public section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref SepAlg BaseStructure
open Silmaril.SSA.StoupRead (Arg)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy} {X : sig.CTy}

/-- If invariance is allowed, the actual tree or its redirection fails
read-only behavior on a frame of the empty input. -/
def Barrier (inv : Prop) (r : RTm (model N) Γ l .reg) (γ : (model N).env Γ) : Prop :=
  inv → ¬ (model N).M.RoOut (r.den γ) emp ∨
    ∃ (x : Var Γ loc) (w : Heap N), ¬ (model N).M.RoOut ((redirect x r).den γ) w

/-- Follow a call from the empty heap to an observation. At the leaf the
continuation can return the test heap unchanged, with no escaping names. -/
def Probe (inv : Prop) (w : Heap N) : {Γ : Ctx sig} → {l : sig.LTy} → {X : sig.CTy} →
    RTm (model N) Γ l X → (model N).env Γ → Arg N X → Prop
  | _, _, _, .lam r, γ, a => Barrier inv r (γ, a) ∧ Probe inv w r (γ, a) ()
  | _, _, _, .app t v, γ, _ => Probe inv w t γ ((model N).val v γ)
  | _, _, _, .inhale _ P r, γ, _ => ∃ a, emp ∈ P.sat (γ, a) ∧ Barrier inv r (γ, a) ∧ Probe inv w r (γ, a) ()
  | _, _, _, .observe _ Q r, γ, _ =>
    ∀ a, w ∈ Q.sat (γ, a) ∧ ∃ x, (model N).M.ExitsTo (r.den (γ, a)) w (Res.mk ∅ (x, w))
  | _, _, _, _, _, _ => False

def Accepts (w : Heap N) (L : LTyR (model N) Γ l) (γ : (model N).env Γ) :=
  ∃ x, w ∈ L.at γ x

def RegTest (inv : Prop) (w : Heap N) (L : LTyR (model N) Γ l) (r : RTm (model N) Γ l .reg) (P : Assn (model N) Γ) :=
  ∀ γ, emp ∈ P.sat γ → Barrier inv r γ → Probe inv w r γ () → Accepts w L γ

def LabTest (inv : Prop) (w : Heap N) (L : LTyR (model N) Γ l) (t : RTm (model N) Γ l (.lab k)) (M : LTyR (model N) Γ k) :=
  ∀ γ a, emp ∈ M.at γ a → Probe inv w t γ a → Accepts w L γ

def Test (inv : Prop) (w : Heap N) : Judg (model N) (effects N) → Prop
  | .reg _ L r P _ => RegTest inv w L r P
  | .lab _ L t M => LabTest inv w L t M
  | .eqReg L r s P => RegTest inv w L r P ∧ RegTest inv w L s P
  | .eqLab L t u M => LabTest inv w L t M ∧ LabTest inv w L u M

variable {inv : Prop}

theorem barrier_ren (r : RTm (model N) Γ l .reg) (ρ : Ren Γ Δ) (δ : (model N).env Δ)
    (h : Barrier inv r ((model N).renEnv ρ δ)) : Barrier inv (r.ren ρ) δ := by
  intro hi
  rcases h hi with h | ⟨x, w, h⟩
  · left
    rwa [RTm.den_ren]
  · exact .inr ⟨ρ x, w, by rwa [redirect_ren, RTm.den_ren]⟩

theorem probe_ren (w : Heap N) (t : RTm (model N) Γ l X) (ρ : Ren Γ Δ) (δ : (model N).env Δ)
    (x : Arg N X) : Probe inv w t ((model N).renEnv ρ δ) x → Probe inv w (t.ren ρ) δ x := by
  induction t generalizing Δ <;> try exact fun h => h.elim
  case app ih => simpa only [RTm.ren, Probe, Model.val_ren] using ih ρ δ _
  case lam ih =>
    rintro ⟨b, h⟩
    rw [← (model N).renEnv_lift ρ δ x] at b h
    exact ⟨barrier_ren _ _ _ b, ih _ _ _ h⟩
  case inhale ih =>
    rintro ⟨a, hp, b, h⟩
    rw [← (model N).renEnv_lift ρ δ a] at hp b h
    exact ⟨a, hp, barrier_ren _ _ _ b, ih _ _ _ h⟩
  case observe =>
    simp only [RTm.ren, Probe, Assn.ren, Assn.map, RTm.den_ren, (model N).renEnv_lift ρ δ, imp_self]

theorem probe_wk (w : Heap N) (t : RTm (model N) Γ l X) {A : sig.Ty}
    (γ : (model N).env Γ) (a : (model N).ty A) (x : Arg N X) (h : Probe inv w t γ x) :
    Probe inv w (t.wk (A := A)) (γ, a) x :=
  probe_ren w t Ren.wk (γ, a) x (by rwa [Model.renEnv_wk])

omit [Infinite N] in
theorem split_emp {p q : Heap N} (h : Join p q emp) : p = emp ∧ q = emp := by
  have e := Heap.join_dom h
  have hd : p.dom = ∅ := Finset.union_eq_empty.mp e.symm |>.1
  have hp : p = emp := Heap.ext_val (funext fun a => Heap.val_eq_none (by rw [hd]; exact Finset.notMem_empty a))
  subst p
  exact ⟨rfl, join_func (join_comm (join_emp q)) h⟩

theorem observe_test {A : sig.Ty} {L : LTyR (model N) Γ l} {Q : Assn (model N) (A :: Γ)}
    {F : Assn (model N) Γ} {r : RTm (model N) (A :: Γ) l .reg} {e : Tm sig .pure Γ A} {w : Heap N}
    (ht : TypReg L.wk r (((Q.subst e).star F).wk.and (Assn.eqTop e))) :
    RegTest inv w L (.observe A Q r) ((Q.subst e).star F) := by
  rintro γ ⟨p, q, _, hq, hj⟩ _ g
  obtain ⟨_, rfl⟩ := split_emp hj
  let a := (model N).val e γ
  obtain ⟨hw, x, B, y, u, hx, he⟩ := g a
  obtain ⟨C, z, v, u', he', _, _, hv, hz⟩ :=
    ((ht (γ, a)) w ⟨⟨w, emp, hw, hq, join_emp w⟩, rfl⟩ emp w (join_emp w)).2 B y u hx
  have eq := (Res.eq_of_mk_eq_mk_empty (he'.symm.trans he.symm)).1
  have h : v = w := (join_func (join_emp v) hv).trans (congrArg Prod.snd eq)
  change v ∈ L.wk.at (γ, a) z at hz
  rw [LTyR.at_wk, h] at hz
  exact ⟨z, hz⟩

end SSA.BaseInsertion.Signature.Proofs
