module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeFin.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem PRel.proof_eq_of_dom_empty {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop}
    {σ τ : Cfg 𝔸 S W Fml X} (h : PRel Rt Eq σ τ) (hemp : σ.pool.dom = ∅) : τ = σ := by
  obtain ⟨Tσ, pσ, kσ, oσ, rσ⟩ := σ
  obtain ⟨Tτ, pτ, kτ, oτ, rτ⟩ := τ
  obtain rfl : Tτ = Tσ := h.tbl
  obtain rfl : rτ = rσ := h.rest
  obtain rfl : kτ = kσ := h.tok
  have hp : pτ = pσ := FMap.ext_val (funext fun a => by
    have e : pσ.val a = none := by
      by_contra hne
      have : a ∈ pσ.dom := (pσ.hdom a).2 hne
      rw [show pσ.dom = ∅ from hemp] at this
      exact Finset.notMem_empty a this
    rw [e, h.pool.none_left e])
  have ho : oτ = oσ := FMap.ext_val (funext fun a => by
    rcases h.out a with ⟨e, e'⟩ | ⟨x, y, ex, ey, hxy, hp⟩
    · exact e'.trans e.symm
    · exact ey.trans ((congrArg some (Prod.ext hxy.symm hp)).trans ex.symm))
  rw [hp, ho]

variable {E : Env 𝔸 W Fml X}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_tr_rel {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop}
    {σ τ : Cfg 𝔸 S W Fml X} {D : Finset 𝔸} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hR : PRel Rt Eq σ τ)
    (hh : ∀ s c c' p, σ.pool.val s = some (c, p) → τ.pool.val s = some (c', p) → c ≠ ⊥ →
      Head Rt Eq c c')
    (h : (sys M sem E).tr (D, σ, q) u') :
    ∃ τ', (sys M sem E).tr (D, τ, q) (u'.1, τ', u'.2.2) ∧ PRel Rt Eq u'.2.1 τ' := by
  rcases h with hs | ⟨acc, hm⟩
  · cases hs with
    | @mk _ _ σ' _ s B N z hF hst hd =>
      obtain ⟨τ', hst', hR'⟩ := hst.rel hR (hh s)
      exact ⟨τ', Or.inl (EStep.mk (hR.fitsAt hF) hst' hd), hR'⟩
  · cases hm with
    | @mk _ _ σ' _ q' B N l z hF hmE hmv hfit hd =>
      obtain ⟨l', τ', hmv', hR', hl⟩ := hmv.rel hR
      obtain rfl := hl.eq
      exact ⟨τ', Or.inr ⟨acc, EMove.mk (hR.fitsAt hF) hmE hmv' (hR'.fits_iff.2 hfit) hd⟩, hR'⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_head_isCut {a b : Tree (thrSigF 𝔸 Fml S).R X} (h : IsCut a b) (ha : a ≠ ⊥) :
    Head (IsCut (𝔸 := 𝔸) (Fml := Fml) (S := S) (X := X)) Eq a b := by
  obtain ⟨i, rfl⟩ := h
  cases i with
  | zero => exact (ha rfl).elim
  | succ i =>
    rcases Tree.thr_cases b with rfl | ⟨x, rfl⟩ | ⟨kd, v, κ, rfl⟩ | ⟨kd, v, κ, rfl⟩
    · exact (ha (Tree.trunc_bot _)).elim
    · rw [Tree.trunc_ret]
      exact .ret rfl
    · rw [Tree.trunc_node]
      exact .node fun r => ⟨i + 1, rfl⟩
    · rw [Tree.trunc_thr]
      exact .node fun r => ⟨i, rfl⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_head_cutAbove {j : ℕ} {a b : Tree (thrSigF 𝔸 Fml S).R X} (h : CutAbove (j + 1) a b)
    (ha : a ≠ ⊥) : Head (CutAbove (𝔸 := 𝔸) (Fml := Fml) (S := S) (X := X) j) Eq a b := by
  obtain ⟨i, hi, rfl⟩ := h
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rcases Tree.thr_cases a with rfl | ⟨x, rfl⟩ | ⟨kd, v, κ, rfl⟩ | ⟨kd, v, κ, rfl⟩
  · exact (ha rfl).elim
  · rw [Tree.trunc_ret]
    exact .ret rfl
  · rw [Tree.trunc_node]
    exact .node fun r => ⟨i + 1, by omega, rfl⟩
  · rw [Tree.trunc_thr]
    exact .node fun r => ⟨i, by omega, rfl⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_reach_of_trunc {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach u u') {τ : Cfg 𝔸 S W Fml X} (hR : PRel IsCut Eq u.2.1 τ) :
    ∃ τ', (sys M sem E).Reach (u.1, τ, u.2.2) (u'.1, τ', u'.2.2) ∧ PRel IsCut Eq u'.2.1 τ' := by
  induction h with
  | refl => exact ⟨τ, Sys.Reach.refl _, hR⟩
  | @tail b c _ hbc ih =>
    obtain ⟨τb, hrb, hRb⟩ := ih
    obtain ⟨τc, htr, hRc⟩ := proof_tr_rel (D := b.1) (q := b.2.2) hRb
      (fun s c₁ c₁' p hs hs' hne => by
        obtain ⟨c₂, e, hc⟩ := hRb.thr hs
        obtain rfl : c₂ = c₁' := (Prod.mk.inj (Option.some.inj (e.symm.trans hs'))).1
        exact proof_head_isCut hc hne) hbc
    exact ⟨τc, hrb.tail htr, hRc⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_reach_trunc {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach u u') :
    ∃ n : ℕ, ∀ (j : ℕ) (τ : Cfg 𝔸 S W Fml X), PRel (CutAbove (j + n)) Eq u.2.1 τ →
      ∃ τ', (sys M sem E).Reach (u.1, τ, u.2.2) (u'.1, τ', u'.2.2) ∧
        PRel (CutAbove j) Eq u'.2.1 τ' := by
  induction h with
  | refl => exact ⟨0, fun j τ hR => ⟨τ, Sys.Reach.refl _, hR⟩⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, fun j τ hR => ?_⟩
    obtain ⟨τb, hrb, hRb⟩ := hn (j + 1) τ (by rwa [Nat.add_right_comm, Nat.add_assoc])
    have hRb' : PRel (CutAbove j) Eq b.2.1 τb :=
      hRb.mono (fun _ _ ⟨i, hi, e⟩ => ⟨i, by omega, e⟩) fun _ _ e => e
    obtain ⟨τc, htr, hRc⟩ := proof_tr_rel (D := b.1) (q := b.2.2) hRb'
      (fun s c₁ c₁' p hs hs' hne => by
        obtain ⟨c₂, e, hc⟩ := hRb.thr hs
        obtain rfl : c₂ = c₁' := (Prod.mk.inj (Option.some.inj (e.symm.trans hs'))).1
        exact proof_head_cutAbove hc hne) hbc
    exact ⟨τc, hrb.tail htr, hRc⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem ShowsFinS.proof_shows {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : ShowsFinS M sem Sp s c c' p)
    (h' : ShowsInfS M sem Sp s c c' p) : ShowsLeS M sem Sp s c c' p :=
  ⟨h.ends, h.covers, h'.divAt, h'.infs⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_prel_one_of {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop}
    (T : Tbl 𝔸 W Fml) (t : 𝔸) {c c' : Tree (thrSigF 𝔸 Fml S).R X} (h : Rt c c')
    (p : Part 𝔸 W Fml) (o : Option Fml) : PRel Rt Eq (Cfg.one T t c p o) (Cfg.one T t c' p o) :=
  ⟨rfl, rfl, MRel.single t ⟨h, rfl⟩, MRel.empty, rfl⟩

end Pool

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

open Pool in
theorem TEq.proof_showsFin (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEq sem Q Sp D₀ c c' p) :
    ShowsFinS M sem Sp D₀ c c' p := by
  have key : ∀ (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q)
      (t : 𝔸) (T : Tbl 𝔸 W Fml) (o : Option Fml), D₀ ⊆ D → Start E D T t p o q → StopOk sem Sp o →
      Fits sem (Cfg.one T t c p o) (E.part q) → ∀ (D₂ : Finset 𝔸) (σ₂ : Cfg 𝔸 S W Fml X) (q₂ : E.Q),
      (sys M sem E).Reach (D, Cfg.one T t c p o, q) (D₂, σ₂, q₂) →
      Covers M sem E D (Cfg.one T t c' p o) q q₂ ∧
        (σ₂.pool.dom = ∅ → Ends M sem E D (Cfg.one T t c' p o) q σ₂ q₂) := by
    intro E _ D q t T o hD hS hSp' hfit D₂ σ₂ q₂ hr
    obtain ⟨n, hn⟩ := proof_reach_trunc hr
    obtain ⟨τ₂, hr₂, hR₂⟩ := hn 0 (Cfg.one T t (Tree.trunc n c) p o)
      (proof_prel_one_of T t ⟨n, by omega, rfl⟩ p o)
    have hle := h.le_trunc hW hM hE hI hsem n hQ hSp
    have hfit' : Fits sem (Cfg.one T t (Tree.trunc n c) p o) (E.part q) := by
      obtain ⟨z, hz⟩ := hfit
      exact ⟨z, fitsAt_one_iff.1 hz⟩
    have hcut : PRel IsCut Eq (Cfg.one T t (Tree.trunc n c') p o) (Cfg.one T t c' p o) :=
      proof_prel_one_of T t ⟨n, rfl⟩ p o
    refine ⟨?_, fun hemp => ?_⟩
    · obtain ⟨D₃, τ₃, hr₃⟩ := hle.shows.covers E D q t T o hD hS hSp' hfit' q₂ ⟨D₂, τ₂, hr₂⟩
      obtain ⟨σ₃, hr', -⟩ := proof_reach_of_trunc hr₃ hcut
      exact ⟨D₃, σ₃, hr'⟩
    · obtain rfl : τ₂ = σ₂ := hR₂.proof_eq_of_dom_empty hemp
      obtain ⟨-, D₃, hr₃⟩ := hle.shows.ends E D q t T o hD hS hSp' hfit' τ₂ q₂ ⟨hemp, D₂, hr₂⟩
      obtain ⟨σ₃, hr', hR₃⟩ := proof_reach_of_trunc hr₃ hcut
      obtain rfl : σ₃ = τ₂ := hR₃.proof_eq_of_dom_empty hemp
      exact ⟨hemp, D₃, hr'⟩
  refine ⟨fun E _ D q t T o hD hS hSp' hfit σ₂ q₂ ⟨hemp, D₂, hr⟩ =>
      (key E D q t T o hD hS hSp' hfit D₂ σ₂ q₂ hr).2 hemp,
    fun E _ D q t T o hD hS hSp' hfit q₂ ⟨D₂, σ₂, hr⟩ =>
      (key E D q t T o hD hS hSp' hfit D₂ σ₂ q₂ hr).1⟩

open Pool in
theorem TEq.proof_equivS_of_inf (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEq sem Q Sp D₀ c c' p)
    (hinf : ShowsInfS M sem Sp D₀ c c' p) (hinf' : ShowsInfS M sem Sp D₀ c' c p) :
    EquivS M sem Sp D₀ c c' p := by
  have hs : M.SafeD sem (fun _ => Set.univ) Sp D₀ c p :=
    h.unfold.safe.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  have hs' : M.SafeD sem (fun _ => Set.univ) Sp D₀ c' p :=
    h.unfold.safe'.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  exact ⟨⟨hs, hs', (h.proof_showsFin hW hM hE hI hsem hQ hSp).proof_shows hinf⟩,
    ⟨hs', hs, (h.symm.proof_showsFin hW hM hE hI hsem hQ hSp).proof_shows hinf'⟩⟩

open Pool in
theorem TEq.proof_equivS_of_depth (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : Monotone Q) (hSp : Monotone Sp) {k : ℕ} (hc : Tree.trunc k c = c)
    (hc' : Tree.trunc k c' = c') (h : M.TEq sem Q Sp D₀ c c' p) : EquivS M sem Sp D₀ c c' p := by
  have h1 := h.le_trunc hW hM hE hI hsem k hQ hSp
  have h2 := h.symm.le_trunc hW hM hE hI hsem k hQ hSp
  rw [hc, hc'] at h1
  rw [hc, hc'] at h2
  exact ⟨h1, h2⟩

end Machine

end SSA
