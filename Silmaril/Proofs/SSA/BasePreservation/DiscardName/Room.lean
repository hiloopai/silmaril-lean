module

public import Silmaril.SSA.BasePreservation.DiscardName.Defs

/-! The last name before an inhale may be chosen after the ambient
heap. Earlier names must work uniformly. Follow this quantifier
order even through existential and read-only rules. -/

public section

namespace SSA.BasePreservation.DiscardName.Proofs
open Nom Ref SSA.Std BaseStructure Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {S : Specs (model N)} {E : EffAlg (model N)}
  {Γ Δ : Ctx sig} {l : sig.LTy} {P : Assn (model N) Γ} {L : LTyR (model N) Γ l}

private def Fits {A : sig.Ty} (Q : Assn (model N) (A :: Γ)) (γ : (model N).env Γ) (w : Heap N) : Prop :=
  ∃ (v : (model N).ty A) (p z : Heap N), p ∈ Q.sat (γ, v) ∧ Join w p z

private theorem fits_ren {A : sig.Ty} (Q : Assn (model N) (A :: Γ)) (ρ : Ren Γ Δ)
    (δ : (model N).env Δ) (w : Heap N) :
    Fits (Q.ren ρ.lift) δ w ↔ Fits Q ((model N).renEnv ρ δ) w := by
  simp only [Fits, Assn.ren, Assn.map, (model N).renEnv_lift ρ δ]

private def Room : {Γ : Ctx sig} → {l : sig.LTy} → {X : sig.CTy} →
    RTm (model N) Γ l X → (model N).env Γ → Prop
  | _, _, _, .inhale _ Q _, γ => ∀ w, Fits Q γ w
  | _, _, _, .new (.inhale _ Q _), γ => ∀ w, ∃ a : N, Fits Q (γ, a) w
  | _, _, _, .new t, γ => ∃ a : N, Room t (γ, a)
  | _, _, _, _, _ => True

private theorem room_ren {X : sig.CTy} (t : RTm (model N) Γ l X) (ρ : Ren Γ Δ)
    (δ : (model N).env Δ) : Room (t.ren ρ) δ ↔ Room t ((model N).renEnv ρ δ) := by
  induction t generalizing Δ <;> try rfl
  case inhale => simp only [RTm.ren, Room, fits_ren]
  case new t ih =>
    have eq : (∃ a : N, Room (t.ren ρ.lift) (δ, a)) ↔
        ∃ a : N, Room t ((model N).renEnv ρ δ, a) := by
      simp only [ih, (model N).renEnv_lift ρ δ]
    cases t <;> try exact eq
    simp only [RTm.ren, Room, fits_ren, (model N).renEnv_lift ρ δ]

private def Necessary : Judg (model N) E → Prop
  | .reg m _ t P _ => m = .tot → ∀ γ w, w ∈ P.sat γ → Room t γ
  | _ => True

private theorem necessary {j : Judg (model N) E} (d : Der S E j) : Necessary j := by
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
    rwa [RTm.wk, room_ren, Model.renEnv_wk] at h
  case inhaleTotal ha _ _ =>
    intro g
    obtain ⟨x, p, hp, z, hj⟩ := ha γ g
    exact ⟨x, p, z, hp, hj⟩
  case newInhaleTotal ha _ _ =>
    intro g
    obtain ⟨a, h⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ ∪ supp g)
    rw [Finset.mem_union, not_or] at h
    obtain ⟨x, p, hp, z, hj⟩ := ha γ g a h.1 h.2
    exact ⟨a, x, p, z, hp, hj⟩
  case new t _ _ ih =>
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
    have h := ih hm (γ, a) w ⟨hw, by
      change Disjoint (supp (𝔸 := N) a) (supp γ)
      rwa [supp_name, Finset.disjoint_singleton_left]⟩
    cases t <;> try exact ⟨a, h⟩
    exact fun g => ⟨a, h g⟩

theorem two_names {A : sig.Ty} {Q : Assn (model N) (A :: Addr :: Addr :: Γ)}
    {t : RTm (model N) (A :: Addr :: Addr :: Γ) l .reg} {ε : E.E Γ}
    (d : Der S E (.reg .tot L (.new (.new (.inhale A Q t))) P ε))
    (γ : (model N).env Γ) (hp : (P.sat γ).Nonempty) :
    ∃ a : N, ∀ w : Heap N, ∃ (b : N) (v : (model N).ty A) (p z : Heap N),
      p ∈ Q.sat (((γ, a), b), v) ∧ Join w p z := by
  obtain ⟨w, hw⟩ := hp
  exact necessary d rfl γ w hw

theorem no_total {L : LTyR (model N) [] Limits.out} {P : Assn (model N) []} {ε : E.E []}
    (hp : ∃ γ w, w ∈ P.sat γ) : ¬ Der S E (.reg .tot L (inside N) P ε) := by
  intro h
  obtain ⟨γ, w, hw⟩ := hp
  obtain ⟨a, good⟩ := two_names h γ ⟨w, hw⟩
  obtain ⟨b, v, p, z, hq, hj⟩ := good (Heap.single a (.num 0))
  change p ∈ ((pt (𝔸 := N) (.var .z) (numT 0)).wk.ren (Ren.wk (A := Addr)).lift).sat (((γ, a), b), v) at hq
  simp only [Assn.ren, Assn.map] at hq
  rw [Model.renEnv_lift, Model.renEnv_wk] at hq
  change p ∈ (pt (𝔸 := N) (.var .z) (numT 0)).sat (γ, a) at hq
  simp only [pt, Set.mem_ofPred_eq, val_numT, Model.val, Model.var] at hq
  subst p
  exact Finset.disjoint_left.mp hj.1 (mem_dom_single _ _) (mem_dom_single _ _)

end SSA.BasePreservation.DiscardName.Proofs
