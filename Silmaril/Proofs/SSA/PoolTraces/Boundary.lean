module

public import Silmaril.Proofs.SSA.PoolTraces.Expand

/-! Relate the two completed pools through one unfinished pool. Every
live thread may have recursive calls and every pending result may resume.

Based on Neel Krishnaswami’s *ssa-v2*, `lean/SSA/Thread/`,
`PoolLoopCong4`. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Proofs

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

structure Progress (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J : Inv 𝔸 W Fml Y A) (s₀ sd : Finset 𝔸) (c c' : A → Tr 𝔸 Fml S (Y ⊕ A)) : Prop
    extends Laws M sem where
  recurs : Recursive M sem J s₀ c c'
  base : s₀ ⊆ sd

structure Boundary (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (J : Inv 𝔸 W Fml Y A) (sd : Finset 𝔸)
    (c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
    (x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)
    (σc : Cfg 𝔸 S W Fml Y) (qc : E.Q) (ρ' : Cfg 𝔸 S W Fml Y) : Prop where
  /-- The unfinished pool satisfies the local typing discipline. -/
  good : Checked (windows M sem J) D σ₁ x.2.1
  /-- The initial support remains known. -/
  base : sd ⊆ D
  /-- the names of the first pool -/
  pool : Supports (↑D : Set 𝔸) σ₁
  /-- the names of the state of the environment that goes on -/
  state : Supports (↑D : Set 𝔸) x
  /-- Complete the unfinished threads with the source continuation. -/
  left : FRel M sem E (Tree.go c) (D, σc, qc) (D, σ₁, x)
  /-- its names are known -/
  known : Known E D σc qc
  /-- Complete the same threads with the target continuation. -/
  right : PRel (Cont (Tree.go c')) NoRes σ₁ ρ'
  /-- beside `E` -/
  join : JRel sem E u' (D, ρ', x)

section Bdry

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {J : Inv 𝔸 W Fml Y A} {s₀ sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {t : 𝔸}
  {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)}
  {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {a : A} {r : Part 𝔸 W Fml}
  {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {ρ' : Cfg 𝔸 S W Fml Y}

namespace Boundary

theorem named_loop (H : Progress M sem J s₀ sd c c')
    (hB : Boundary M sem E J sd c c' u' D σ₁ x σc qc ρ') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q)) :
    (E.loop M sem c F).Named D :=
  (hB.known.env.resume H.hW H.hM H.hE H.hI H.hsem H.recurs.supports.resume (H.base.trans hB.base)
    fun π hπ q hq => hF π (fun a ha => hπ a (hB.base ha)) q hq).gate
    fun π hπ q hq => hF π (fun a ha => hπ a (hB.base ha)) q.2.2 hq

theorem known_loop (H : Progress M sem J s₀ sd c c')
    (hB : Boundary M sem E J sd c c' u' D σ₁ x σc qc ρ') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    {w : OpenCfg 𝔸 S W Fml Y A} (hw : Supports (↑D : Set 𝔸) w) (b : Bool) :
    Known (E.loop M sem c F) D w (x, b) :=
  ⟨hB.named_loop H hF, hw, fun π hπ => Prod.ext (hB.state π hπ) rfl⟩

theorem poolLe (H : Progress M sem J s₀ sd c c')
    (hB : Boundary M sem E J sd c c' u' D σ₁ x σc qc ρ') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q)) (m : ℕ) (b : Bool) :
    PoolLe M sem (E.loop M sem c F) D (mapLive (unroll c m) σ₁)
      (mapLive (unroll c' m) σ₁) (x, b) := by
  have hd := H.base.trans hB.base
  have hg := (expandHeld H.recurs m hd hB.good hB.right.out_empty).checked
  refine replaceMany H.toLaws (hB.known_loop H hF (mapKnown hB.pool _ hg) b) hg
    rfl rfl rfl rfl σ₁.pool.dom ?_ ?_
  · intro t ht
    simp only [mapLive, FMap.val_mapVal, FMap.not_mem_dom_iff.1 ht, Option.map_none]
  · intro t ht
    obtain ⟨⟨v, p⟩, he⟩ := FMap.mem_dom_iff.1 ht
    have hm : Monotone (σ₁.stopPost sem t) := fun _ _ _ => subset_rfl
    exact ⟨_, _, _, mapped _ he, mapped _ he,
      orderLayer H.toLaws (expandLayer H.recurs m hd (hB.good.safe _ _ _ he) hm) hm⟩

theorem right_brel (hB : Boundary M sem E J sd c c' u' D σ₁ x σc qc ρ') (m : ℕ) :
    BRel sem E (Tree.go c') (D, mapLive (unroll c' m) σ₁, x) u' :=
  BRel.of_cont (mapCont hB.right _ (fun _ => sameRounds m)) hB.join hB.left.ids

theorem «prefix» (H : Progress M sem J s₀ sd c c')
    (hB : Boundary M sem E J sd c c' u' D σ₁ x σc qc ρ') (F : E.Q → Prop) (b : Bool)
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach (D, σc, qc) u₁) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (b₁ : Bool),
      (sys M sem (E.loop M sem c F)).Reach (D, mapLive (unroll c m) σ₁, (x, b))
        (D₁, τ₁, (x₁, b₁)) ∧
      FRel M sem E (Tree.go c) u₁ (D₁, τ₁, x₁) := by

  have hRP := hB.left.setPool (σ₁' := mapLive (full c) σ₁)
    (fun _ h => mapCont h _ (fun _ => sameFull)) hB.left.ids
  obtain ⟨⟨D₁, σi, x₁⟩, hv₁, hR₁⟩ := (resume_split H.hW).reach hRP hr
  have hr₁ : (sys M sem (E.resume M sem (Tree.go c) F)).Reach
      (D, mapLive (full c) σ₁, x) (D₁, σi, x₁) :=
    reach_resume_iff.2 hv₁
  -- it has no result on the right: its runs are runs beside the gate

  have hKP := fullHeld H.recurs (H.base.trans hB.base) hB.good hB.right.out_empty
  obtain ⟨_, hw₁, -, b₁, rfl⟩ := (gate_of_inv (M := M) (sem := sem)
    (E₀ := E.resume M sem (Tree.go c) F)
    (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
    (I := fun u => Held (onlyLeft M sem) u.1 u.2.1 ((E.resume M sem (Tree.go c) F).part u.2.2))
    (fun u u' h hs => Held.estep (E := E.resume M sem (Tree.go c) F) h hs)
    (fun u acc u' h hm => Held.emove (E := E.resume M sem (Tree.go c) F) h hm)
    (fun u h s a' r' ho => by
      obtain ⟨y, hy⟩ := (h.out s _ _ ho).unfold.ret _ rfl
      cases hy)).reach ⟨hKP, b, rfl⟩ hr₁
  obtain ⟨n, hn⟩ := cut_reach (c := Tree.lift c) (E := E.loop M sem c F)
    (fun x' : A => (Tree.ret (Sum.inr x') : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))) hw₁ _ shadowFull
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨τ₁, σ₀₁, hrτ, hB₁, hC₁⟩ := hn _ (shadowCut hm)
  refine ⟨D₁, τ₁, x₁, b₁, hrτ, hR₁.setPool (fun ρ hρ => PRel.cont_of_shadow hB₁ hC₁ hρ) ?_⟩
  have h1 : τ₁.pool.dom = σi.pool.dom := hC₁.pool.dom_eq.trans hB₁.pool.dom_eq.symm
  have h2 : τ₁.out.dom = σi.out.dom := hC₁.out.dom_eq.trans hB₁.out.dom_eq.symm
  rw [h1, h2]
  exact hR₁.ids

/-- Restore all pending returns, even when several children have completed an expansion. -/
theorem next (H : Progress M sem J s₀ sd c c')
    (hB : Boundary M sem E J sd c c' u' D σ₁ x σc qc ρ') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q)) (m : ℕ) {b₀ bw : Bool}
    {Dw : Finset 𝔸} {σw : OpenCfg 𝔸 S W Fml Y A} {xw : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (hU : (sys M sem (E.loop M sem c F)).Reach (D, mapLive (unroll c' m) σ₁, (x, b₀))
      (Dw, σw, (xw, bw))) :
    ∃ (Dc : Finset 𝔸) (σc₀ : Cfg 𝔸 S W Fml Y) (qc₀ : E.Q), D ⊆ Dc ∧ Dc ⊆ Dw ∧
      Known E Dc σc₀ qc₀ ∧ BRel sem E (Tree.go c) (Dw, σw, xw) (Dc, σc₀, qc₀) ∧
      ∀ u'₀, BRel sem E (Tree.go c') (Dw, σw, xw) u'₀ →
        ∃ τ ρ'₀, Boundary M sem E J sd c c' u'₀ Dw τ xw σc₀ qc₀ ρ'₀ := by
  have hd := H.base.trans hB.base
  have hg := expandHeld (recursiveRight H.recurs) m hd hB.good hB.right.out_empty
  have hKw := Held.reach (E := E.loop M sem c F) hU hg
  have hKnw := Known.reach H.hW hU (hB.known_loop H hF (mapKnown hB.pool _ hg.checked) b₀)
  obtain ⟨ρ, hk, hgood, hBh⟩ := hybridMany H.recurs hd hg.checked hB.known hB.left
    rfl rfl rfl rfl σ₁.pool.dom (fun t ht => by
      simp only [mapLive, FMap.val_mapVal, FMap.not_mem_dom_iff.1 ht, Option.map_none])
    (fun t ht => by
      obtain ⟨⟨v, p⟩, he⟩ := FMap.mem_dom_iff.1 ht
      exact ⟨_, _, _, he, mapped _ he⟩)
  obtain ⟨_, hUE, rfl⟩ := (gate_sim (M := M) (sem := sem) (E₀ := E.resume M sem (Tree.go c) F)
    (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)).reach rfl hU
  obtain ⟨⟨Dc, σc₀, qc₀⟩, hrc, hBc⟩ := (resume_merge H.hW H.hM).reach hBh (reach_resume_iff.1 hUE)
  have hK₀ := Known.reach H.hW hrc hk
  obtain ⟨τ, _, hUn, _, _, _⟩ := show BRel sem E (Tree.go c) _ _ from hBc
  have hGτ := hKw.unret hUn
  obtain ⟨ρ₀, hPρ₀, hJρ₀, hidsτ⟩ := hBc.unret hUn
  obtain ⟨hDc, hJρ₀'⟩ := hJρ₀.grow
  refine ⟨Dc, σc₀, qc₀, reach_names hrc, hDc, hK₀, hBc, fun u'₀ hB' => ?_⟩
  obtain ⟨ρ'₀, hPρ', hJρ', _⟩ := hB'.unret hUn
  exact ⟨τ, ρ'₀,
    { good := hGτ
      base := hB.base.trans (reach_names hU)
      pool := knownUnret hKnw.pool hUn hGτ
      state := fun π hπ => congrArg Prod.fst (hKnw.state π hπ)
      left := ⟨ρ₀, hPρ₀, hJρ₀', subset_rfl, fun _ _ => Finset.subset_union_left,
        (Good.reach hrc hgood).mono hDc, hidsτ⟩
      known := hK₀.mono hDc
      right := hPρ'
      join := hJρ' }⟩

theorem start (H : Progress M sem J s₀ sd c c') {q : E.Q} {T : Tbl 𝔸 W Fml} {p : Part 𝔸 W Fml}
    {o : Option Fml}
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
     {Sp : Stops 𝔸 W Fml} (hm : (windows M sem J).ok Sp D (Tree.ret (.inr a)) p)
    (hSp : StopOk sem Sp o) (hmon : Monotone Sp) (hK : Start E D T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q)) :
    ∃ (σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)) (x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)
      (ρ' : Cfg 𝔸 S W Fml Y),
      Boundary M sem E J sd c c' (D, Cfg.one T t (Tree.dagger c' a) p o, q) D σ₁ x
        (Cfg.one T t (Tree.dagger c a) p o) q ρ' := by

  have hda := safeLayer H.recurs hmon (H.base.trans hsd) hm
  rw [Tree.go_inr] at hda
  have hF₁ : Fits sem (Cfg.one T t (Tree.bind (Tree.ret (Sum.inr a)) (Tree.go c)) p o)
      (E.part q) := by
    rw [Tree.go_inr]
    exact hF
  have hF₁' : Fits sem (Cfg.one T t (Tree.bind (Tree.ret (Sum.inr a)) (Tree.go c')) p o)
      (E.part q) := by
    rw [Tree.go_inr]
    exact fits_one_iff.1 hF
  obtain ⟨g₁, hside, hfit₁, hFR, -⟩ := seq_start (M := M) (D := D) (d := Tree.go c)
    (c := Tree.ret (Sum.inr a)) hK.id hF₁
  obtain ⟨g₁', hside', -, -, hBR⟩ := seq_start (M := M) (D := D) (d := Tree.go c')
    (c := Tree.ret (Sum.inr a)) hK.id hF₁'
  have hBR₀ := hBR (Tree.ret (Sum.inr a))
  rw [Tree.go_inr] at hside hFR hside' hBR₀
  rw [Cfg.one_dropThr T t (Tree.dagger c' a) (Tree.dagger c a) p o] at hside' hBR₀
  obtain rfl : g₁ = g₁' := hside.func hside'
  obtain ⟨ρ', hPρ', hJρ', -⟩ := hBR₀.unret
    (show Unret (Cfg.one T t (Tree.ret (Sum.inr a)) p o : Cfg 𝔸 S W Fml (Y ⊕ A)).out.dom _ _ from
      Unret.refl _)
  have hK₁ : Known E D (Cfg.one T t (Tree.dagger c a) p o) q := hK.known hda.supports
  have hσ₂ : Supports (↑D : Set 𝔸)
      ((((Cfg.one T t (Tree.dagger c a) p o).dropThr t).dropTok t).withTbl Tbl.nil) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr hK₁.pool (Finset.mem_coe.2 hK.id)) (Finset.mem_coe.2 hK.id))
      Tbl.supports_nil
  have hg₁ : Supports (↑D : Set 𝔸) g₁ := Cfg.supports_prod hσ₂
    (supports_iff_supp.2 (hK.env.supp_part (Finset.Subset.refl _) hK.state)) hside
  refine ⟨_, _, ρ',
    { good := checked_one hm subset_rfl hSp hfit₁
      base := hsd
      pool := Cfg.supports_iff.2 ⟨hK.tbl,
        FMap.supports_single (Finset.mem_coe.2 hK.id)
          (supports_pair (Machine.supports_ret_inr.2 ha) (supports_iff_supp.2 hK.part)),
        FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π,
        supports_tokOne (Finset.mem_coe.2 hK.id) fun Q hQ => supports_iff_supp.2 (hK.tok Q hQ)⟩
      state := supports_pair hσ₂ (supports_pair hg₁ hK.state)
      left := hFR (good_one_of_safeD hda (Finset.Subset.refl D) hSp hF)
      known := hK₁
      right := hPρ'
      join := hJρ' }⟩

end Boundary
end Bdry
end SSA.Pool.PoolTraces.Proofs
