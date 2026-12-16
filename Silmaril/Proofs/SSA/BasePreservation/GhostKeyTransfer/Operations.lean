module

public import Silmaril.Proofs.SSA.BasePreservation.GhostKeyTransfer.Restriction

/-! At a ghost premise, remember a *compatible* old footprint in the
assertion on the residual frame. This lets the proof check ownership
only across pairs of heaps possible beside that very frame. -/

public section
namespace SSA.BasePreservation.GhostKeyTransfer.Proofs
open Nom Ref SSA.Std Escape BaseStructure SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy} {A B : sig.Ty}
  {G : Assn (model N) Δ} {H F : Assn (model N) Γ} {L : LTyR (model N) Γ l} {ε : Fx} {m : Mode}

private def remember (U F H : Assn (model N) Γ) : Assn (model N) Γ where
  sat γ := {f | f ∈ F.sat γ ∧ ∃ p w, p ∈ U.sat γ ∧ Join p f w ∧ w ∈ H.sat γ}
  smul_mem π γ _ h := by
    obtain ⟨hf, p, w, hp, j, hw⟩ := h
    exact ⟨F.smul_mem π γ _ hf, π • p, π • w, U.smul_mem π γ _ hp, NomSepAlg.join_smul π j, H.smul_mem π γ _ hw⟩

private theorem pre (U F H : Assn (model N) Γ) : ((U.star F).and H).Entails (U.star (remember U F H)) :=
  fun _ w ⟨⟨p, f, hp, hf, j⟩, k⟩ => ⟨p, f, hp, ⟨hf, p, w, hp, j, k⟩, j⟩

local notation "E" => HeapTypicality.effects N

section
variable {f : SEOp} (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ ((specs N).sp f).G)
  {r : RTm (model N) (sig.etrg f :: Γ) l .reg}

private theorem keys (f : SEOp) (v : (model N).ty (sig.esrc f)) (e : (model N).ty ((specs N).sp f).G)
    (a : (model N).ty (sig.etrg f)) {p q : Heap N} {D : Finset N}
    (hp : p ∈ ((specs N).sp f).pre v e) (hs : Disjoint p.dom D)
    (ha : f = .alloc → Disjoint (supp (𝔸 := N) a) D) (hq : q ∈ ((specs N).sp f).post v e a) :
    Disjoint q.dom D := by
  cases f with
  | read => obtain rfl := hp; obtain ⟨_, rfl⟩ := hq; exact hs
  | alloc => obtain rfl := hq; rw [Heap.single_dom, ← supp_name]; exact ha rfl
  | write => obtain ⟨_, rfl⟩ := hp; obtain rfl := hq; simpa only [Heap.single_dom] using hs
  | free | ch => obtain rfl := hq; exact Finset.disjoint_empty_left _

private theorem post (h : Reservation H) (γ : (model N).env Γ) (a : (model N).ty (sig.etrg f)) {w : Heap N}
    (ha : f = .alloc → Disjoint (supp (𝔸 := N) a) (supp γ))
    (hw : w ∈ ((((specs N).sp f).postAt v e).star (remember (((specs N).sp f).preAt v e) F H).wk).sat (γ, a)) :
    w ∈ (((((specs N).sp f).postAt v e).star F.wk).and H.wk).sat (γ, a) := by
  obtain ⟨q, t, hq, ⟨ht, p, u, hp, k, s⟩, j⟩ := hw
  obtain ⟨x, y⟩ := (split h k).mp s
  obtain ⟨D, sub, ok⟩ := h γ
  have z := keys f _ _ a hp ((ok _).mp x) (fun i => (ha i).mono_right sub) hq
  exact ⟨⟨q, t, hq, ht, j⟩, (split h j).mpr ⟨(ok _).mpr z, y⟩⟩

theorem action (h : Reservation H)
    (d : Proven (.reg m (L.wk.and H.wk) r (((((specs N).sp f).postAt v e).star F.wk).and H.wk) ε)) :
    Proven (.reg m (L.and H) (.op f v r) (((((specs N).sp f).preAt v e).star F).and H) ((actFx f).both ε)) := by
  rw [under] at d
  refine .conseq ?_ (pre _ F H)
  by_cases hf : f = .alloc
  · exact .opFresh (𝓔 := E) (ε := ε) v e hf (.conseq d (fun ⟨γ, a⟩ _ k => post v e h γ a (fun _ => k.2) k.1))
  · exact .op (𝓔 := E) (ε := ε) v e (.conseq d (fun ⟨γ, a⟩ _ k => post v e h γ a (fun t => (hf t).elim) k))

theorem freshAction (h : Reservation H) (hf : (specs N).fresh f)
    (d : Proven (.reg m (L.wk.and H.wk) r ((((((specs N).sp f).postAt v e).star F.wk).and .fresh).and H.wk) ε)) :
    Proven (.reg m (L.and H) (.op f v r) (((((specs N).sp f).preAt v e).star F).and H) ((actFx f).both ε)) := by
  rw [under] at d
  refine .conseq (.opFresh (𝓔 := E) (ε := ε) v e hf (.conseq d ?_)) (pre _ F H)
  rintro ⟨γ, a⟩ w ⟨hw, ha⟩
  have k := post v e h γ a (fun _ => ha) hw
  exact ⟨⟨k.1, ha⟩, k.2⟩
end

variable {P : Assn (model N) (A :: Γ)} {Q : Assn (model N) (B :: A :: Γ)}
  {r : RTm (model N) (A :: Γ) l .reg} {s : RTm (model N) (B :: A :: Γ) l .reg}
  (e : Tm sig .pure Γ A) {φ : Fx}

theorem observe (h : Lift G H) (hf : ∀ γ, (P.fam γ).Functional)
    (ok : Keeps G .observe (.reg m L (.observe A P r) ((P.subst e).star F) φ))
    (d : Proven (.reg m (L.wk.and H.wk) r ((((P.subst e).star F).wk.and (Assn.eqTop e)).and H.wk) ε)) :
    Proven (.reg m (L.and H) (.observe A P r) (((P.subst e).star F).and H) (Fx.one.both ε)) := by
  rw [under] at d
  refine .conseq (.observe (𝓔 := E) (ε := ε) e hf (.conseq d ?_)) (pre _ F H)
  rintro ⟨γ, a⟩ u ⟨⟨q, t, hq, ⟨ht, p, w, hp, k, v⟩, j⟩, ha⟩
  exact ⟨⟨⟨q, t, hq, ht, j⟩, ha⟩, ok H h γ w u ⟨⟨p, t, hp, ht, k⟩, v⟩ (.observe hp hq k j)⟩

theorem inhale {b : Rule} (hb : b = .inhale ∨ b = .inhaleTotal) (h : Lift G H)
    (ok : Keeps G b (.reg m L (.inhale A P r) F φ)) :
    (P.star (F.and H).wk).Entails ((P.star F.wk).and H.wk) := by
  rintro ⟨γ, a⟩ u ⟨q, w, hq, k, j⟩
  exact ⟨⟨q, w, hq, k.1, j⟩, ok H h γ w u k (.inhale hb hq j)⟩

theorem refill (h : Lift G H) (hd : ∀ γ, (P.fam γ).Determinate) (room : Assn.Room P Q)
    (ok : Keeps G .refillTotal (.reg .tot L (.exhale A P (.inhale B Q s)) ((P.subst e).star F) φ))
    (d : Proven (.reg .tot (L.wk.wk.and H.wk.wk) s (((Q.star F.wk.wk).and (Assn.eqTop e).wk).and H.wk.wk) ε)) :
    Proven (.reg .tot (L.and H) (.exhale A P (.inhale B Q s)) (((P.subst e).star F).and H)
      (Fx.detNb.both (Fx.none.both ε))) := by
  rw [under, under] at d
  refine .conseq (.refillTotal (𝓔 := E) (ε := ε) e hd room (.conseq d ?_)) (pre _ F H)
  rintro ⟨⟨γ, a⟩, c⟩ u ⟨⟨q, t, hq, ⟨ht, p, w, hp, k, v⟩, j⟩, ha⟩
  change a = (model N).val e γ at ha
  subst a
  exact ⟨⟨⟨q, t, hq, ht, j⟩, rfl⟩, ok H h γ w u ⟨⟨p, t, hp, ht, k⟩, v⟩ (.refill hp hq k j)⟩

theorem freshInhale {Q : Assn (model N) (B :: Addr :: Γ)} {s : RTm (model N) (B :: Addr :: Γ) l .reg}
    (h : Lift G H) (ok : Keeps G .newInhaleTotal (.reg .tot L (.new (.inhale B Q s)) F φ)) :
    ((Q.star (F.and H).wk.wk).and Assn.fresh.wk).Entails (((Q.star F.wk.wk).and Assn.fresh.wk).and H.wk.wk) := by
  rintro ⟨⟨γ, y⟩, a⟩ u ⟨⟨q, w, hq, k, j⟩, hy⟩
  have t : y ∉ supp (𝔸 := N) γ := by
    change Disjoint (supp (𝔸 := N) (y : N)) (supp γ) at hy
    rwa [supp_name, Finset.disjoint_singleton_left] at hy
  exact ⟨⟨⟨q, w, hq, k.1, j⟩, hy⟩, ok H h γ w u k (.fresh t hq j)⟩

end SSA.BasePreservation.GhostKeyTransfer.Proofs
