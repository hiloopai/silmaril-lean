module

public import Silmaril.SSA.RunCong.Iter.Defs
import Silmaril.Proofs.SSA.RunCong.Iter.Rounds
import Silmaril.Proofs.SSA.RunCong.Iter.Gate

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.15 row 2,
`212a869c4e9041f8e76f2ae708ad5dfabe25f039`. See `NOTICES/KrishnaswamiSSA`.
Silmaril, 2026-12-17. Specialize SC `PoolLoopCong4` to a common state.
Use validity at a singleton and transport absence of faults backwards
to an arbitrary pool at the start of a round.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

namespace Iter.Proofs

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸}
  {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {a : A} {p g₁ : Part 𝔸 W Fml}
  (H : RoundsHyp M sem J sd c c')
  (hB : BdrySound M sem E J J sd c' id id t D_R D σ q a a p)

include H in
theorem start {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ J D) (hK : Start E D T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q)) :
    BdrySound M sem E J J sd c' id id t D D (Cfg.one T t (Tree.dagger c' a) p o) q a a p := by
  have hv := validR H hsd ha hm
  exact ⟨Finset.Subset.refl D, hsd, FMap.val_single_self _ _, hK.known hv.sup,
    (hv.valid H.hW (Finset.Subset.refl D) hK (stopOk_empty _) (fits_one_iff.1 hF)).sound,
    rfl, hm, hm, ha, ha⟩

include H hB

theorem soundL : Sound M sem E (D, σ.setThr t (Tree.dagger c a) p, q) := by
  have hv := validL H hB.base hB.supL hB.memL
  have hK := (hB.known.mono hB.sub).setThr hB.thr hv.sup
  obtain ⟨-, -, -, hrest⟩ := replace_start hB.thr hB.fits
  refine (finite H hB.base hB.supL hB.memL).sound_back
    H.hW H.hM H.hE H.hI H.hsem (Finset.Subset.refl D) hv
    (FMap.val_insert_self _ _ _) hK (hrest _).2 (stopOk_empty _) ?_
  rw [Cfg.setThr_setThr, Cfg.setThr_self hB.thr]
  exact hB.sound.mono hB.sub

/-- The lifted loop returns only on the left, even beside an environment
which could take a feedback result. -/
private theorem valid_lift :
    ValidRuns M sem leftPost (fun _ => ∅) D (Tree.dagger (Tree.lift c) a) p := by
  rw [Tree.dagger_lift]
  have hd : FunSupports (↑sd : Set 𝔸)
      (fun y : Y => (Tree.ret (Sum.inl y) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))) :=
    fun π _ y => by rw [Tree.smul_ret, Sum.smul_inl]
  exact ValidRuns.bind H.hW H.hM H.hE H.hI H.hsem hd hB.base (validL H hB.base hB.supL hB.memL)
    fun _ y _ _ hz _ => ValidRuns.ret (Machine.supports_ret_inl.2 hz) (fun _ _ => ⟨y, rfl⟩)

variable {F : E.Q → Prop}
  (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
  (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)

include hF hside

theorem knownResume {w : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} (hw : Supports (↑D : Set 𝔸) w) :
    Known (E.resume M sem (Tree.go c) F) D (Cfg.one σ.toTbl t w p (σ.tok.val t))
      (σ.sansD16 t, g₁, q) :=
  ⟨(hB.known.env.mono hB.sub).resume H.hW H.hM H.hE H.hI H.hsem H.hcs.resume hB.base
      (fun π hπ q hq => hF π (fun a ha => hπ a (hB.base ha)) q hq),
    hB.sup_one hw, hB.sup_state hside⟩

theorem knownLoop {w : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} (hw : Supports (↑D : Set 𝔸) w)
    (fl : Bool) : Known (E.loop M sem c F) D (Cfg.one σ.toTbl t w p (σ.tok.val t))
      ((σ.sansD16 t, g₁, q), fl) := by
  have h := knownResume H hB hF hside hw
  exact ⟨h.env.gate (fun π hπ q hq => hF π (fun a ha => hπ a (hB.base ha)) q.2.2 hq),
    h.pool, fun π hπ => Prod.ext (h.state π hπ) rfl⟩

/-- Every finite prefix can be split off beside the gated observer.
Closing the gate excludes no run of the lifted loop. -/
theorem split_prefix (fl : Bool) {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hr : (sys M sem E).Reach (D, σ.setThr t (Tree.dagger c a) p, q) u₁) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (b₁ : Bool),
      (sys M sem (E.loop M sem c F)).Reach
        (D, Cfg.one σ.toTbl t (Tree.rounds c m a) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl))
        (D₁, τ₁, (x₁, b₁)) ∧
      FRelOf sem E (Sound M sem E) (Tree.go c) u₁ (D₁, τ₁, x₁) := by
  have hRP := split_frel_of (I := Sound M sem E) (d := Tree.go c) hB.thr hB.fits hside hB.ids
    (Tree.dagger (Tree.lift c) a) (by rw [Tree.dagger_lift_cont]; exact soundL H hB)
  rw [Tree.dagger_lift_cont] at hRP
  obtain ⟨⟨D₁, σi, x₁⟩, hv₁, hR₁⟩ := (resume_split_sound H.hW).reach hRP hr
  have hr₁ := (reach_resume_iff (F := F)).2 hv₁
  have hv := valid_lift H hB
  have hK := knownResume H hB hF hside hv.sup
  have hV := hv.valid H.hW (Finset.Subset.refl D) hK.start (stopOk_empty _)
    (split_fitsD16 hB.thr hB.fits hside _)
  obtain ⟨_, hw₁, -, b₁, rfl⟩ := (gate_of_inv (M := M) (sem := sem)
    (E₀ := E.resume M sem (Tree.go c) F) (fun x => F x.2.2)
    (I := Valid M sem (E.resume M sem (Tree.go c) F) leftPost (fun _ => ∅) t)
    (fun _ _ h hs => h.tr (.inl hs)) (fun _ b _ h hm => h.tr (.inr ⟨b, hm⟩))
    (fun _ h s _ _ ho => by
      obtain ⟨-, y, hy⟩ := h.here.2.out s _ _ ho
      cases hy)).reach ⟨hV, fl, rfl⟩ hr₁
  let k : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A) := fun z => Tree.ret (Sum.inr z)
  let σ₀ := Cfg.one σ.toTbl t
    (Tree.ret (Sum.inr a) : Tree (thrSigF 𝔸 Fml S).R ((Y ⊕ A) ⊕ A)) p (σ.tok.val t)
  have hb : PRel (Bnd (Tree.dagger (Tree.lift c))) InlRel σ₀
      (Cfg.one σ.toTbl t (Tree.dagger (Tree.lift c) a) p (σ.tok.val t)) :=
    prel_singleD16 _ _ _ _ (Tree.ret_bind (Sum.inr a) (Sum.elim Tree.ret (Tree.dagger (Tree.lift c)))).symm
  obtain ⟨n, hn⟩ := cut_reach (c := Tree.lift c) (E := E.loop M sem c F) k hw₁ _ hb
  refine ⟨n, fun m hm => ?_⟩
  have hτ : PRel (CutGE (Tree.lift c) k n) InlRel σ₀
      (Cfg.one σ.toTbl t (Tree.rounds c m a) p (σ.tok.val t)) :=
    prel_singleD16 _ _ _ _ ⟨m, hm, ((Tree.ret_bind (Sum.inr a) _).trans (Tree.cutOff_lift c m a)).symm⟩
  obtain ⟨τ₁, _, hrτ, hB₁, hC₁⟩ := hn _ hτ
  refine ⟨D₁, τ₁, x₁, b₁, hrτ, hR₁.setPool (fun _ h => PRel.cont_of_shadow hB₁ hC₁ h) ?_⟩
  rw [hC₁.pool.dom_eq.trans hB₁.pool.dom_eq.symm, hC₁.out.dom_eq.trans hB₁.out.dom_eq.symm]
  exact hR₁.ids

/-- Compare finite rounds under the very same observer. The result type
is shared, so there is no need to guess an inverse image of a state. -/
theorem transfer {n m : ℕ} (hle : LeRet M sem D (Tree.rounds c n a) (Tree.rounds c' m a) p)
    (fl : Bool) :
    Sys.XLe (sys M sem (E.loop M sem c F)) (sys M sem (E.loop M sem c F))
      (D, Cfg.one σ.toTbl t (Tree.rounds c n a) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl))
      (D, Cfg.one σ.toTbl t (Tree.rounds c' m a) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl)) := by
  have hK := knownLoop H hB hF hside hle.valid.sup fl
  have hV := hle.valid.valid H.hW (Finset.Subset.refl D) hK.start (stopOk_empty _)
    (split_fitsD16 hB.thr hB.fits hside _)
  have hP := hle.shows.poolLe H.hW H.hM H.hE H.hI H.hsem hle.valid'.sup (Finset.Subset.refl D)
    (t := t) (FMap.val_single_self _ _) hK hV.sound (stopOk_empty _)
  rw [Cfg.setThr_oneD16] at hP
  exact hP.xleD16

/-- At first feedback the principal's result starts both loops at the
same state. Read the right round beside the left observer through the
consumption itself, so validity also controls all the surviving children. -/
theorem take (m : ℕ) {fl acc : Bool}
    {w₁ w₂ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)}
    (hr : (sys M sem (E.loop M sem c F)).Reach
      (D, Cfg.one σ.toTbl t (Tree.rounds c' m a) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl)) w₁)
    (hmv : (sys M sem (E.loop M sem c F)).move w₁ acc w₂)
    (hTk : Take E (fun z _ u => u = Tree.go c z) (fun x => F x.2.2) w₁ acc w₂)
    {v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hBw : BRel sem E (Tree.go c') (w₁.1, w₁.2.1, w₁.2.2.1) v')
    (hrv : (sys M sem E).Reach (D_R, σ, q) v') :
    ∃ (a₂ : A) (r' : Part 𝔸 W Fml),
      w₁.2.1.out.val t = some (Sum.inr a₂, r') ∧ (w₁.2.2.2 = true ∨ F w₁.2.2.1.2.2) ∧
      v'.2.2 = w₁.2.2.1.2.2 ∧
      BdrySound M sem E J J sd c' id id t v'.1 w₂.1 v'.2.1 v'.2.2 a₂ a₂ r' ∧
      BRel sem E (Tree.go c') (w₂.1, w₂.2.1, w₂.2.2.1)
        (w₂.1, v'.2.1.setThr t (Tree.dagger c a₂) r', v'.2.2) ∧
      (sys M sem (E.loop M sem c F)).Always (fun w => ∀ s, w.2.1.out.val s = none) w₂ := by
  obtain ⟨Dw, σw, ⟨σ₂, g₁w, qw⟩, flw⟩ := w₁
  obtain ⟨D₂, σ₂', x₂'⟩ := w₂
  obtain ⟨D₃, σ₃, q₃⟩ := v'
  obtain ⟨s, a₂, r', u, g₁', ho, rfl, hfl, -, -, hside', hDw, hw₂⟩ := hTk
  have hDw' : Dw ⊆ D₂ := hDw
  have hw₂' : (σ₂', x₂') = ((σw.dropOut s).dropTok s,
      (((σ₂.setThr s (Tree.dagger c a₂) r').putTok s (σw.tok.val s), g₁', qw), flw || acc)) := hw₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw₂'
  have hv := valid_rounds H.hW H.hM H.hE H.hI H.hsem H.hJ H.hcs' H.hc' m D a p hB.base hB.supR hB.memR
  have hK := knownLoop H hB hF hside hv.sup fl
  have hV := (hv.valid H.hW (Finset.Subset.refl D) hK.start (stopOk_empty _)
    (split_fitsD16 hB.thr hB.fits hside _)).reach hr
  obtain ⟨rfl, hmem⟩ := hV.here.2.out s _ _ ho
  obtain ⟨htw, hbw, _⟩ := Cfg.supports_out (Known.reach H.hW hr hK).pool ho
  have hp : σw.pool.val s = none := by
    obtain ⟨_, hf⟩ := hV.here.1.fits
    exact FMap.not_mem_dom_iff.1 fun hm =>
      Finset.disjoint_left.1 hf.out hm (FMap.mem_dom_of_eq_some ho)
  have hdom : ∀ s', s' ∈ σw.out.dom → s' = s := fun s' hs' => by
    obtain ⟨⟨x, p'⟩, hx⟩ := FMap.mem_dom_iff.1 hs'
    exact (hV.here.2.out s' x p' hx).1
  obtain ⟨hthr₃, rfl, hnext⟩ := BRel.take (D₂ := D₂) (D_L := D₂) hBw ho hp hdom hside'
  have hK₃ := Known.reach H.hW hrv hB.known
  have hG₃ := hB.sound.reach hrv
  obtain ⟨-, -, -, hrest⟩ := replace_start hthr₃ hG₃.here.fits
  have hsd₂ := hB.base.trans ((reach_names hr).trans hDw')
  have hsup : Supports (↑Dw : Set 𝔸) a₂ := fun π hπ =>
    Sum.inr.inj ((supports_iff_supp.2 hbw) π hπ)
  have ha₂ : Supports (↑D₂ : Set 𝔸) (Tree.ret a₂ : Tree (thrSigF 𝔸 Fml S).R A) :=
    supports_ret_selfD16 (hsup.mono (Finset.coe_subset.2 hDw'))
  have hm₂ : (a₂, r') ∈ J D₂ := H.hJ Dw D₂ hDw' hmem
  exact ⟨a₂, r', ho, hfl, rfl,
    ⟨hBw.subD16.trans hDw', hsd₂, hthr₃, hK₃, hG₃, rfl, hm₂, hm₂, ha₂, ha₂⟩,
    hnext (hrest _).2 hDw' (Finset.Subset.refl _),
    no_results (hV.tr (.inr ⟨acc, hmv⟩)) (hDw' htw) hp (FMap.val_erase_self _ _)⟩

end Iter.Proofs

end SSA.Pool
