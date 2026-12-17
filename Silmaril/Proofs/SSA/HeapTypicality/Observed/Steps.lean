module

public import Silmaril.SSA.HeapTypicality.Observed.Defs
public import Silmaril.Proofs.SSA.HeapTypicality.Local
import Silmaril.Proofs.SSA.HeapTypicality.Footprint

/-! Transport a bare-heap post along one genuine machine step. -/

public section
namespace SSA.HeapTypicality.Observed.Proofs
open Ref Nom SSA.Std SepAlg HeapTypicality.Proofs BasePreservation.Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {d k n : ℕ}
  {r : RTm (model N) Γ (.arr A) .reg} {s : RTm (model N) (B :: Γ) (.arr A) .reg}
  {P : Assn (model N) Γ} {V : Assn (model N) (A :: Γ)} {Q : Assn (model N) (B :: Γ)}

theorem reindex (hr : Path A d n r) (σ : Subst Γ Δ) : Path A d n (r.subst σ) := by
  induction hr generalizing Δ with
  | jump => exact .jump _
  | abort => exact .abort _
  | let_ _ _ ih => exact .let_ _ (ih _)
  | letpair _ _ ih => exact .letpair _ (ih _)
  | case _ _ _ ih jh => exact .case _ (ih _) (jh _)
  | op f _ _ ih => exact .op f _ (ih _)
  | new _ ih => exact .new (ih _)
  | observe H hf _ ih =>
    refine .observe _ ?_ (ih _)
    intro δ w u x v y a b i j hx hy
    change x ∈ H.sat ((model N).substEnv σ.lift (δ, a)) at hx
    change y ∈ H.sat ((model N).substEnv σ.lift (δ, b)) at hy
    rw [Model.substEnv_lift] at hx hy
    exact hf _ i j hx hy

theorem step (ok : LocalPost (k + n) r P V)
    (reach : ∀ γ b u, u ∈ Q.sat (γ, b) →
      ∃ w ∈ P.sat γ, ∃ C : Finset N, C.card ≤ k ∧ Disjoint C (supp γ) ∧
        (model N).M.Step (r.den γ) w C (s.den (γ, b)) u) :
    LocalPost n s Q (liftPost V) := by
  rintro ⟨γ, b⟩ u hu
  obtain ⟨w, hw, C, hc, hd, st⟩ := reach γ b u hu
  obtain ⟨safe, post⟩ := ok γ w hw
  refine ⟨?_, fun D a q hx hd' hc' => post _ a q (.step st hx)
    (Finset.disjoint_union_left.mpr ⟨hd, disjoint_prev γ b hd'⟩)
    ((Finset.card_union_le C D).trans (Nat.add_le_add hc hc'))⟩
  rintro ⟨_, _, _, _, hr, hn, he⟩
  exact safe ⟨_, _, _, _, .step st hr, hn, he⟩

theorem wkPost (ok : LocalPost n r P V) : LocalPost n (r.wk (A := B)) P.wk (liftPost V) := by
  rintro ⟨γ, b⟩ w hw
  rw [RTm.den_wk]
  exact ⟨(ok γ w hw).1, fun C a u he hd hc => (ok γ w hw).2 C a u he (disjoint_prev γ b hd) hc⟩

section Action

variable {f : SEOp} (v : Tm sig .pure Γ (sig.esrc f))
  {t t' : RTm (model N) (sig.etrg f :: Γ) (.arr A) .reg}

/-- Include both scheduler replies alongside the four deterministic instructions. -/
private theorem replies {a : (model N).ty (sig.esrc f)} {b : (model N).ty (sig.etrg f)}
    {e : (model N).ty ((specs N).sp f).G} {x y g w u : Heap N} {D : Finset N}
    (hx : x ∈ ((specs N).sp f).pre a e) (i : Join x g w)
    (hy : y ∈ ((specs N).sp f).post a e b) (j : Join y g u)
    (ha : supp a ⊆ D) (hw : supp w ⊆ D) (hb : f = .alloc → Disjoint (supp b) D) :
    ∃ C : Finset N, C.card ≤ cost f ∧ C ⊆ supp (b, u) ∧ Disjoint C D ∧
      ∃ O, (mach N).step ⟨f, a⟩ w = some O ∧ Res.mk C (b, u) ∈ O := by
  by_cases h : f = .ch
  · subst f
    obtain rfl := hx
    obtain rfl := hy
    obtain rfl := join_func j i
    refine ⟨∅, Nat.zero_le _, Finset.empty_subset _, Finset.disjoint_empty_left _, _, rfl, ?_⟩
    cases b with
    | inl => exact .inl rfl
    | inr => exact .inr rfl
  obtain ⟨C, hc, hs, hd, eq⟩ := reconstruct h hx i hy j ha hw hb
  exact ⟨C, hc, hs, hd, _, eq, rfl⟩

/-- Remove the operation's pre-footprint. The specification argument is
in the environment and can name the current contents of a read. -/
private noncomputable def remain (e : Tm sig .pure Γ ((specs N).sp f).G) (P : Assn (model N) Γ) :
    Assn (model N) Γ where
  sat γ := {g | ∃ w ∈ P.sat γ, ∃ x ∈ (((specs N).sp f).preAt v e).sat γ, Join x g w}
  smul_mem π _ _ := fun ⟨w, hw, x, hx, j⟩ =>
    ⟨π • w, P.smul_mem π _ _ hw, π • x, (((specs N).sp f).preAt v e).smul_mem π _ _ hx, NomSepAlg.join_smul π j⟩

private theorem next (e : Tm sig .pure Γ ((specs N).sp f).G) (hp : Exact P)
    (ok : LocalPost (cost f + n) (.op f v t) P V) {R : Assn (model N) (sig.etrg f :: Γ)}
    (h : R.Entails ((((specs N).sp f).postAt v e).star (remain v e P).wk))
    (ha : f = .alloc → R.Entails .fresh) : Exact R ∧ LocalPost n t R (liftPost V) := by
  constructor
  · rintro ⟨γ, b⟩ u hu u' hu'
    obtain ⟨y, g, hy, ⟨w, hw, x, hx, i⟩, j⟩ := h _ hu
    obtain ⟨y', g', hy', ⟨w', hw', x', hx', i'⟩, j'⟩ := h _ hu'
    obtain rfl := hp γ hw hw'
    obtain rfl := uniqueRest hx i hx' i'
    obtain rfl := uniquePost hy hy'
    exact join_func j j'
  apply step ok
  intro γ b u hu
  obtain ⟨y, g, hy, ⟨w, hw, x, hx, i⟩, j⟩ := h _ hu
  obtain ⟨C, hc, hs, hd, O, eq, mem⟩ := replies hx i hy j (supp_val v γ) (supp_exact hp hw) (fun a => ha a _ hu)
  exact ⟨w, hw, C, hc, hd, ⟨.inl f, (model N).val v γ⟩, _, O, b, op_node v t γ, eq, mem, hs,
    ⟨_, (RTm.op f v t).supports_den γ, hd⟩, hd.mono_right (supp_exact hp hw), rfl⟩

private theorem choose (ok : LocalPost (cost f + n) (.op f v t) P V)
    {γ : (model N).env Γ} {w : Heap N} (hw : w ∈ P.sat γ) :
    ∃ e x g, x ∈ ((specs N).sp f).pre ((model N).val v γ) e ∧ Join x g w := by
  by_cases hc : f = .ch
  · subst f
    exact ⟨(), emp, w, rfl, join_comm (join_emp w)⟩
  exact footprint hc (fun h => (ok γ w hw).1 ⟨_, _, _, _, .refl _ _, op_node v t γ, h⟩)

private theorem useReply (e : Tm sig .pure Γ ((specs N).sp f).G) (hp : Exact P)
    (ok : LocalPost (cost f + n) (.op f v t) P V)
    (ih : ∀ R, Exact R ∧ LocalPost n t R (liftPost V) →
      Proven (.reg .tot (.arr A (liftPost V) .one) t' R Fx.nbOnly)) :
    Proven (.reg .tot (.arr A V .one) (.op f v t')
      ((((specs N).sp f).preAt v e).star (remain v e P)) Fx.nbOnly) := by
  refine .subEffectReg (ε := (actFx f).both Fx.nbOnly) ?_ ?_
  swap; cases f <;> exact ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial⟩⟩
  by_cases h : f = .alloc
  · refine Der.opFresh (𝓔 := effects N) (ε := Fx.nbOnly) v e h ?_
    exact ih _ (next v e hp ok (fun _ _ k => k.1) (fun _ _ _ k => k.2))
  · refine Der.op (𝓔 := effects N) (ε := Fx.nbOnly) v e ?_
    exact ih _ (next v e hp ok (fun _ _ k => k) (fun a => (h a).elim))

theorem action (hp : Exact P) (ok : LocalPost (cost f + n) (.op f v t) P V)
    (ih : ∀ {Δ} (ρ : Ren (sig.etrg f :: Γ) Δ) R W, Exact R → LocalPost n (t.ren ρ) R W →
      Proven (.reg .tot (.arr A W .one) (t'.ren ρ) R Fx.nbOnly)) :
    Proven (.reg .tot (.arr A V .one) (.op f v t') P Fx.nbOnly) := by
  let G := ((specs N).sp f).G
  let e : Tm sig .pure (G :: Γ) G := .var .z
  let R := (((specs N).sp f).preAt v.wk e).star (remain v.wk e P.wk)
  refine .conseq (P := R.ex) (.exReg ?_) ?_
  · exact useReply (t := t.ren Ren.wk.lift) v.wk e (fun δ => hp δ.1) (wkPost ok)
      (fun T h => ih _ T _ h.1 h.2)
  · intro γ w hw
    obtain ⟨z, x, g, hx, j⟩ := choose v ok hw
    have h : x ∈ (((specs N).sp f).preAt v.wk e).sat (γ, z) := by
      change x ∈ ((specs N).sp f).pre ((model N).val v.wk (γ, z)) ((model N).val e (γ, z))
      rw [Tm.wk, Model.val_ren, (model N).renEnv_wk γ z]
      simpa only [e, Model.val_var, Model.var] using hx
    exact ⟨z, x, g, h, ⟨w, hw, x, h, j⟩, j⟩

end Action
end SSA.HeapTypicality.Observed.Proofs
