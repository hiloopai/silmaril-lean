module

public import Silmaril.SSA.BasePreservation.ObservedHeaps.Defs
import Silmaril.Proofs.SSA.BasePreservation.Coarse.Probe

/-! An inversion test for a destructive observation with a non-unit answer.
An ordinary allocation needs just one bad reply. When opFresh is allowed,
bad replies must still exist outside every finite set of names. -/

public section
namespace SSA.BasePreservation.ObservedHeaps.Proofs
open Ref Nom SSA.Std SepAlg BaseStructure Escape Coarse
open Coarse.Proofs (sound)
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
local notation "I" => model N

inductive Probe (R : Rule → Prop) : {Γ : Ctx sig} → {l : sig.LTy} → RTm I Γ l .reg →
    (I).env Γ → Heap N → (I).lab l → Prop
  | new {Γ l t γ x} :
      (∀ b, Probe R t (γ, b) emp x) → Probe R (Γ := Γ) (l := l) (.new t) γ emp x
  | allocate {Γ l t γ x} {v : Tm sig .pure Γ Data} (key : Finset N → N) :
      (R .opFresh → ∀ D, key D ∉ D) →
      (∀ D, Probe R t (γ, key D) (Heap.single (key D) ((I).val v γ)) x) →
      Probe R (l := l) (.op .alloc v t) γ emp x
  | observe {Γ l B t γ w x} {H : Assn I (B :: Γ)} :
      (∃ y, (I).M.Exits ((RTm.observe B H t).den γ) w ∅ y emp) →
      (∀ a p g, p ∈ H.sat (γ, a) → Join p g w →
        g = emp ∧ ∃ q ∈ H.sat (γ, a), (I).M.Exits (t.den (γ, a)) q ∅ x emp) →
      Probe R (l := l) (.observe B H t) γ w x

variable {R : Rule → Prop} {γ : (model N).env Γ} {w : Heap N} {x : (model N).lab l}
  {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {r : RTm (model N) Γ l .reg} {E : EffAlg (model N)}

theorem Probe.move (h : Probe R r γ w x) (σ : Subst Γ Δ) (δ : (I).env Δ) (e : (I).substEnv σ δ = γ) :
    Probe R (r.subst σ) δ w x := by
  induction h generalizing Δ with
  | new _ ih => exact .new (fun b => ih b σ.lift (δ, b) (by rw [Model.substEnv_lift, e]))
  | allocate key hb _ ih =>
    refine .allocate key hb fun D => ?_
    rw [Model.val_subst, e]
    exact ih D σ.lift (δ, key D) (by rw [Model.substEnv_lift, e])
  | @observe _ _ B t γ w x H ht h =>
    refine .observe ?_ ?_
    · change ∃ y, (I).M.Exits (((RTm.observe B H t).subst σ).den δ) w ∅ y emp
      rwa [RTm.den_subst, e]
    · intro a p g hp j
      have eq : (H.substS σ.lift).sat (δ, a) = H.sat (γ, a) := by
        change H.sat ((I).substEnv σ.lift (δ, a)) = _
        rw [Model.substEnv_lift, e]
      rw [eq] at hp ⊢
      rw [RTm.den_subst, Model.substEnv_lift, e]
      exact h a p g hp j

omit [Infinite N] in
private theorem empty {p g : Heap N} (j : Join p g emp) : g = emp := by
  have h := (Finset.union_eq_empty.mp (Heap.join_dom j).symm).2
  exact Heap.ext_val (funext fun a => Heap.val_eq_none (by rw [h]; exact Finset.notMem_empty a))

private theorem emptyFrame (h : Probe R r γ w x) {p g : Heap N} (j : Join p g w)
    (d : TypReg L r P) (hp : p ∈ P.sat γ) : g = emp := by
  cases h with
  | new | allocate => exact empty j
  | observe ht _ =>
    obtain ⟨_, hx⟩ := ht
    obtain ⟨_, i, _⟩ := (d γ).exits (L.supports_post γ) hp j hx (Finset.disjoint_empty_left _)
    exact empty i

private theorem readOnly (h : Probe R r γ w x) (d : (I).M.RoOut (r.den γ) w) : w = emp := by
  cases h with
  | new | allocate => rfl
  | observe ht _ =>
    obtain ⟨y, hx⟩ := ht
    rcases d.2 with k | ⟨_, _, _, eq⟩
    · exact (k.2 _ ⟨∅, y, emp, hx, rfl⟩).elim
    obtain ⟨π, he, _⟩ := Res.mk_eq_mk.mp (eq _ ⟨∅, y, emp, hx, rfl⟩)
    exact (congrArg Prod.snd he).symm.trans (NomSepAlg.smul_emp π)

private def Test (R : Rule → Prop) : Judg I E → Prop
  | .reg _ L r P _ => ∀ γ w x, w ∈ P.sat γ → Probe R r γ w x → emp ∈ L.at γ x
  | _ => True

private theorem force {j : Judg I E} (d : On (specs N) E R j) : Test R j := by
  induction d with
  | forgetReg _ _ ih | subEffectReg _ _ _ ih | eqEffectReg _ _ _ _ ih _ _ => exact ih
  | conseq _ _ e ih => exact fun γ w x hp => ih γ w x (e γ hp)
  | narrowReg _ _ e ih => exact fun γ w x hp g => e.sound.1 γ x (ih γ w x hp g)
  | or _ _ _ i j => exact fun γ w x h g => h.elim (fun k => i γ w x k g) (fun k => j γ w x k g)
  | exReg _ _ ih =>
    rintro γ w x ⟨a, ha⟩ g
    have k := ih (γ, a) w x ha
    rw [wk_eq_subst, LTyR.at_wk] at k
    exact k (g.move _ _ (by rw [Model.substEnv_ofRen, Model.renEnv_wk]))
  | bot => exact fun _ _ _ h => h.elim
  | thenReg _ _ _ ih =>
    intro γ w x hp g
    rw [LTyR.at_seq]
    exact ih γ w x hp g
  | frameReg _ d _ ih =>
    rintro γ w x ⟨p, q, hp, hq, j⟩ g
    obtain rfl := emptyFrame g j (ValidReg.typ (sound (toDer d))) hp
    obtain rfl := join_func j (join_emp p)
    rw [LTyR.at_star]
    exact ⟨emp, emp, ih γ _ x hp g, hq, join_emp _⟩
  | roInv _ d hr _ _ _ ih =>
    rintro γ w x ⟨p, q, ⟨hp, hi⟩, hq, j⟩ g
    obtain rfl := readOnly g (((sound (toDer d) γ).2 .ro hr).1 p hp q w j)
    obtain rfl := empty j
    obtain rfl := empty (join_comm j)
    rw [LTyR.at_seq, LTyR.at_star, LTyR.at_and]
    exact ⟨emp, emp, ⟨ih γ _ x hp g, hi⟩, hq, join_emp _⟩
  | new _ _ ih =>
    rintro γ _ x hp g
    cases g with
    | new h =>
      obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
      have hd : Disjoint (supp (𝔸 := N) b) (supp γ) := by rwa [supp_name, Finset.disjoint_singleton_left]
      have k := ih (γ, b) emp x ⟨hp, hd⟩ (h b)
      rwa [LTyR.at_wk] at k
  | newInhaleTotal =>
    rintro γ _ _ _ g
    cases g with
    | new h => obtain ⟨a⟩ := Infinite.nonempty N; cases h a
  | op _ _ _ _ ih =>
    rintro γ _ x ⟨_, q, _, hq, j⟩ g
    cases g with
    | allocate key hb h =>
      obtain rfl := empty j
      let b := key ∅
      have k := h ∅
      have u := ih (γ, b) _ x ⟨_, emp, rfl, hq, join_emp _⟩ k
      rwa [LTyR.at_wk] at u
  | opFresh hf _ _ _ _ ih =>
    rintro γ _ x ⟨_, q, _, hq, j⟩ g
    cases g with
    | allocate key hb h =>
      obtain rfl := empty j
      let b := key (supp γ)
      have k := h (supp γ)
      have hd : Disjoint (supp (𝔸 := N) b) (supp γ) := by
        rw [supp_name, Finset.disjoint_singleton_left]; exact hb hf _
      have u := ih (γ, b) _ x ⟨⟨_, emp, rfl, hq, join_emp _⟩, hd⟩ k
      rwa [LTyR.at_wk] at u
  | @observe _ _ _ _ L _ _ _ _ _ e _ d _ =>
    rintro γ w x ⟨p, f, hp, hf, j⟩ g
    cases g with
    | observe _ h =>
      obtain ⟨rfl, q, hq, ex⟩ := h _ p f hp j
      have t := ValidReg.typ (sound (toDer d)) (γ, (I).val e γ)
      obtain ⟨a, i, post⟩ := t.exits (L.wk.supports_post _) ⟨⟨q, emp, hq, hf, join_emp q⟩, rfl⟩
        (join_emp q) ex (Finset.disjoint_empty_left _)
      rw [empty (join_comm i), LTyR.post_wk] at post
      exact post
  | _ => first | exact trivial | intro _ _ _ _ h; cases h

theorem necessary {m : Mode} {ε : E.E Γ} (d : On (specs N) E R (.reg m L r P ε))
    (hp : w ∈ P.sat γ) (h : Probe R r γ w x) : emp ∈ L.at γ x :=
  force d γ w x hp h

end SSA.BasePreservation.ObservedHeaps.Proofs
