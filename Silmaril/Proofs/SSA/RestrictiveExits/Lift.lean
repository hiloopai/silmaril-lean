module

public import Silmaril.Proofs.SSA.RestrictiveExits.Equation
public import Silmaril.Proofs.SSA.RestrictiveExits.Endpoint

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}
  {Sg : Specs I} {B : S.Ty} {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool}

open ConcurrentSyntax (BasicEq Within)

variable {L : LTyR T.parts Γ l} {M : Refinement T Γ p} {u v : LTm S Γ l p}
  {R : CRule → Prop} {μ : Mode}

theorem lift (eq : BasicEq u v) (h : Admits Sg B L (u.emb T) M) :
    CEq Sg 𝓔 Ax b (equation L u v M) := by
  cases p <;> exact extend (derive (𝓔 := 𝓔) (b := b) eq h)

theorem admitBy {F : S.EOp → Prop} {c : Check}
    (inv : Reinforce Sg 𝓔 Ax R c F)
    (eff : R .eqEffectReg ∨ R .eqEffectLab → ∀ {a d : Prop}, c.need a → c.need d)
    (keep : ∀ {Γ} f (v : Tm S .pure Γ (S.esrc f)), F f → c.need (𝓔.pred .ro (𝓔.act f v)) → Unchanged Sg f)
    (hu : Within F u) (h : TypedOn Sg 𝓔 Ax R μ L u M) : ∃ B, Admits Sg B L (u.emb T) M := by
  rw [← enabled_emb (T := T)] at hu
  cases p with
  | reg =>
    obtain ⟨ε, h⟩ := h
    obtain ⟨B, hb⟩ := (endpoint inv eff keep h).get
    refine ⟨B, fun γ _ w hw => ?_⟩
    exact mono (u.emb T) γ (by exact fun _ _ a => a.1) () (hb hu γ w hw)
  | lab k =>
    obtain ⟨B, hb⟩ := (endpoint inv eff keep h).get
    refine ⟨B, fun γ e w hw => ?_⟩
    exact mono (u.emb T) γ (by exact fun _ _ a => a.1) e (hb hu γ e w hw)

theorem without_inv (no : ¬ R .roInv) (h : TypedOn Sg 𝓔 Ax R μ L u M) :
    ∃ B, Admits Sg B L (u.emb T) M :=
  admitBy (c := .off) (by_gate (fun r => (no r).elim)) (fun _ => id) (fun _ _ _ n => n.elim)
    (ConcurrentSyntax.within_all (fun _ => True) (fun _ => trivial) u) h

theorem graded (no : ¬ (R .eqEffectReg ∨ R .eqEffectLab)) (hu : Within (RespectsRO Sg 𝓔) u)
    (h : TypedOn Sg 𝓔 Ax R μ L u M) : ∃ B, Admits Sg B L (u.emb T) M :=
  admitBy (c := .graded) (by_gate (fun _ => id)) (fun r => (no r).elim) (fun _ v hv => hv v) hu h

theorem unchanged (hu : Within (Unchanged Sg) u) (h : Typed Sg 𝓔 Ax L u M) :
    ∃ B, Admits Sg B L (u.emb T) M := by
  have d : TypedOn Sg 𝓔 Ax (fun _ => True) .part L u M := by
    cases p with
    | reg => exact ⟨_, h.choose_spec.toOn⟩
    | lab k => exact h.toOn
  exact admitBy (c := .all) (by_gate (c := .all) (fun _ _ _ => trivial)) (fun _ => id) (fun _ _ hv _ => hv) hu d

theorem within_pure {F : S.EOp → Prop} (h : u.Pure) : Within F u := by
  induction h <;> simp only [Within, *, and_self]

theorem same_reg {r s : Reg S Γ l} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (eq : BasicEq r s) (h : Admits Sg B L (r.emb T) P)
    (d : CDer Sg 𝓔 Ax (.reg .part L (r.emb T) P ε)) :
    CDer Sg 𝓔 Ax (.reg .part L (s.emb T) P ε) := by
  obtain ⟨_, ds⟩ := typed_reg (𝓔 := 𝓔) (transfer eq h)
  exact .eqEffectReg _ (extend ds) (.symmReg (lift eq h)) d

theorem same_lab {s t : Lbl S Γ l k} {N : LTyR T.parts Γ k}
    (eq : BasicEq s t) (h : Admits Sg B L (s.emb T) N)
    (d : CDer Sg 𝓔 Ax (.lab .part L (s.emb T) N)) :
    CDer Sg 𝓔 Ax (.lab .part L (t.emb T) N) :=
  .eqEffectLab _ (extend (typed_lab (transfer eq h))) (LTyR.set_set _ _ _) (.symmLab (lift eq h)) d

end Silmaril.SSA.RestrictiveExits.Proofs
