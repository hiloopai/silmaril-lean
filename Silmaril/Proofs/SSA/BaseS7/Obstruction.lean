module

public import Silmaril.SSA.BaseStructure.Standard.Thms
public import Silmaril.SSA.RuleCorrespondence.Derived

/-! One-sided typing in Neel Krishnaswami's *ssa-v2*, base assertion calculus.
New Silmaril proofs for S7. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.BaseS7.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard RuleCorrespondence SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {m : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}

local notation "E" => HeapTypicality.effects N
local notation "G" => baseSpecs N
local macro "ok" : term => `(by unfold Regular; decide)

/-- Follow free instructions to a standalone inhale. Adapted from
BasePreservation.Limits' necessity argument for separated allocation. -/
private def Needs : {Γ : Ctx sig} → {l : sig.LTy} → {X : sig.CTy} →
    RTm (model N) Γ l X → (model N).env Γ → Prop
  | _, _, _, .inhale A P _, γ =>
      ∀ w : Heap N, ∃ (x : (model N).ty A) (p z : Heap N), p ∈ P.sat (γ, x) ∧ Join w p z
  | _, _, _, .op f _ r, γ => f = SEOp.free → ∃ x, Needs r (γ, x)
  | _, _, _, _, _ => True

private theorem needs_ren {Δ : Ctx sig} {X : sig.CTy} (t : RTm (model N) Γ l X)
    (ρ : Ren Γ Δ) (δ : (model N).env Δ) :
    Needs (t.ren ρ) δ ↔ Needs t ((model N).renEnv ρ δ) := by
  induction t generalizing Δ <;> try rfl
  case inhale => simp only [RTm.ren, Needs, Assn.ren, Assn.map, (model N).renEnv_lift ρ δ]
  case op ih => simp only [RTm.ren, Needs, ih, (model N).renEnv_lift ρ δ]

private def Necessary {D : EffAlg (model N)} : Judg (model N) D → Prop
  | .reg m _ t P _ => m = .tot → ∀ γ w, w ∈ P.sat γ → Needs t γ
  | _ => True

private theorem necessary {D : EffAlg (model N)} {j : Judg (model N) D} (d : Der G D j) : Necessary j := by
  induction d
  all_goals try exact trivial
  all_goals try assumption
  all_goals intro hm γ w hw
  all_goals try contradiction
  all_goals try exact trivial
  case conseq h ih => exact ih hm γ w (h γ hw)
  case or ih ih' => exact hw.elim (ih hm γ w) (ih' hm γ w)
  case frameReg ih =>
    obtain ⟨p, _, hp, _⟩ := hw
    exact ih hm γ p hp
  case roInv ih =>
    obtain ⟨p, _, hp, _⟩ := hw
    exact ih hm γ p hp.1
  case exReg ih =>
    obtain ⟨a, ha⟩ := hw
    have h := ih hm (γ, a) w ha
    rwa [RTm.wk, needs_ren, Model.renEnv_wk] at h
  case inhaleTotal ha _ _ =>
    intro g
    obtain ⟨x, p, hp, z, hj⟩ := ha γ g
    exact ⟨x, p, z, hp, hj⟩
  case op ih =>
    rintro rfl
    obtain ⟨_, f, _, hf, _⟩ := hw
    exact ⟨PUnit.unit, ih hm (γ, PUnit.unit) f ⟨emp, f, rfl, hf, join_comm (join_emp f)⟩⟩
  case opFresh hf _ _ => rintro rfl; cases hf

variable (a : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))

theorem no_free_refill {D : EffAlg (model N)} {δ : D.E Γ}
    (r : RTm (model N) (.unit :: .unit :: Γ) l .reg) (hne : ∃ γ w, w ∈ P.sat γ) :
    ¬ Der G D (.reg .tot L (.op SEOp.free a (.inhale .unit (pt a v).wk.wk r)) P δ) := by
  intro d
  obtain ⟨γ, w, hw⟩ := hne
  obtain ⟨x, hx⟩ := necessary d rfl γ w hw rfl
  obtain ⟨y, p, z, hp, hj⟩ := hx (Heap.single ((model N).val a γ) (.num 0))
  change p = Heap.single ((model N).val a γ) ((model N).val v γ) at hp
  subst p
  exact Finset.disjoint_left.mp hj.1 (mem_dom_single _ _) (mem_dom_single _ _)

theorem adjacent_refill (γ : (model N).env Γ) :
    (∃ w, w ∈ (ptAny a).sat γ) ∧
    On G E Regular (.reg .tot (.arr .unit .top .one)
      (.exhale .unit (ptAny a).wk (.inhale .unit (pt a v).wk.wk (.app .stoup .unit)))
      (ptAny a) (Fx.detNb.both (Fx.none.both Fx.one))) := by
  refine ⟨⟨Heap.single ((model N).val a γ) (.num 0), .num 0, rfl⟩, ?_⟩
  refine .conseq ok (.refillTotal (𝓔 := E) (ε := Fx.one) (F := .emp) ok .unit
    (fun δ => ptAnyF_determinate ((model N).val a δ))
    (fun δ => ResourceLaws.cell_room a v δ.1) ?_) (fun _ w h => ⟨w, emp, h, rfl, join_emp w⟩)
  exact .conseq ok (.app ok (.stoup ok) .unit (Fx.one_le _)) (fun _ _ _ => trivial)

end SSA.BaseS7.Proofs
