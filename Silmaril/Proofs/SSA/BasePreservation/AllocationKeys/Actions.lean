module

public import Silmaril.Proofs.SSA.BasePreservation.AllocationKeys.Domain

/-! The owned inputs certify that a key is absent. Retain that fact
in the frame of the action, even when its arguments mention the key. -/

@[expose] public section
namespace SSA.BasePreservation.AllocationKeys.Proofs.Keys
open Ref Nom SSA.Std Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {b : Bool} (g : Keys N Γ)

noncomputable def remember (U F : Assn (model N) Γ) := (g.cut F).and (CallDomain.enabled (g.cut U))

theorem input (U F : Assn (model N) Γ) : (g.cut (U.star F)).Entails (U.star (g.remember U F)) := by
  rintro γ w ⟨⟨x, f, hx, hf, j⟩, hs⟩
  obtain ⟨a, u⟩ := (split _ j).mp hs
  exact ⟨x, f, hx, ⟨⟨hf, u⟩, x, hx, a⟩, j⟩

private theorem post (f : SEOp) (v : (model N).ty (sig.esrc f)) (e : (model N).ty ((specs N).sp f).G)
    (a : (model N).ty (sig.etrg f)) {p q : Heap N} {D : Finset N}
    (hp : p ∈ ((specs N).sp f).pre v e) (hs : Disjoint p.dom D)
    (ha : f = .alloc → Disjoint (supp (𝔸 := N) a) D) (hq : q ∈ ((specs N).sp f).post v e a) :
    Disjoint q.dom D := by
  cases f with
  | read => obtain rfl := hp; obtain ⟨_, rfl⟩ := hq; exact hs
  | alloc => obtain rfl := hq; rw [Heap.single_dom, ← supp_name]; exact ha rfl
  | write => obtain ⟨_, rfl⟩ := hp; obtain rfl := hq; simpa only [Heap.single_dom] using hs
  | free | ch => obtain rfl := hq; exact Finset.disjoint_empty_left _

variable {f : SEOp} (v : Tm sig .pure Γ (sig.esrc f))
  (e : Tm sig .pure Γ ((specs N).sp f).G) (F : Assn (model N) Γ)
  {r : RTm (model N) (sig.etrg f :: Γ) l .reg} {L : LTyR (model N) Γ l}

private theorem output (γ : (model N).env Γ) (a : (model N).ty (sig.etrg f)) {w : Heap N}
    (ha : f = .alloc → Disjoint (supp (𝔸 := N) a) (supp γ))
    (hw : w ∈ ((((specs N).sp f).postAt v e).star (g.remember (((specs N).sp f).preAt v e) F).wk).sat (γ, a)) :
    w ∈ (g.wk.cut ((((specs N).sp f).postAt v e).star F.wk)).sat (γ, a) := by
  obtain ⟨q, t, hq, ⟨⟨ht, u⟩, p, hp, s⟩, j⟩ := hw
  have k := post f _ _ a hp s (fun z => (ha z).mono_right (g.sub _)) hq
  exact ⟨⟨q, t, hq, ht, j⟩, (split _ j).mpr ⟨k, u⟩⟩

private theorem step (h : b = true → f = .read) : ((actFx f).both (grade b)).le (grade b) := by
  have nb : (actFx f).nb := by cases f <;> trivial
  exact ⟨fun k => ⟨(h k).symm ▸ trivial, k⟩, fun k => ⟨(h k).symm ▸ trivial, k⟩, fun k => ⟨nb, k⟩⟩

local notation "E" => HeapTypicality.effects N

theorem action (h : b = true → f = .read)
    (d : Proven (.reg .tot (g.wk.lab b L.wk) r (g.wk.cut ((((specs N).sp f).postAt v e).star F.wk)) (grade b))) :
    Proven (.reg .tot (g.lab b L) (.op f v r) (g.cut ((((specs N).sp f).preAt v e).star F)) (grade b)) := by
  rw [under] at d
  refine .conseq (.subEffectReg ?_ (step h)) (g.input _ F)
  by_cases hf : f = .alloc
  · refine .opFresh (𝓔 := E) (ε := grade b) v e hf (.conseq d ?_)
    exact fun ⟨γ, a⟩ _ hw => g.output v e F γ a (fun _ => hw.2) hw.1
  · refine .op (𝓔 := E) (ε := grade b) v e (.conseq d ?_)
    exact fun ⟨γ, a⟩ _ hw => g.output v e F γ a (fun m => (hf m).elim) hw

theorem freshAction (h : b = true → f = .read) (hf : (specs N).fresh f)
    (d : Proven (.reg .tot (g.wk.lab b L.wk) r
      (g.wk.cut (((((specs N).sp f).postAt v e).star F.wk).and .fresh)) (grade b))) :
    Proven (.reg .tot (g.lab b L) (.op f v r) (g.cut ((((specs N).sp f).preAt v e).star F)) (grade b)) := by
  rw [under] at d
  refine .conseq (.subEffectReg (.opFresh (𝓔 := E) (ε := grade b) v e hf (.conseq d ?_)) (step h)) (g.input _ F)
  rintro ⟨γ, a⟩ w ⟨hw, ha⟩
  have k := g.output v e F γ a (fun _ => ha) hw
  exact ⟨⟨k.1, ha⟩, k.2⟩

end SSA.BasePreservation.AllocationKeys.Proofs.Keys
