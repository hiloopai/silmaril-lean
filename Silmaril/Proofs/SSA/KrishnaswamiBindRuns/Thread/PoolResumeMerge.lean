module

public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolResumeStep.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolResumeMerge.lean
   Revision 952b94c28e596adacb74fd2256af33d816556940. See docs/ssa/ssa-v2/comparisons/run-cong-bind.md. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_cont_out_none {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {σ₁ : Cfg 𝔸 S W Fml Z}
    {ρ₁ : Cfg 𝔸 S W Fml Y} (hP : PRel (Cont d) NoRes σ₁ ρ₁) (a : 𝔸) : ρ₁.out.val a = none := by
  rcases hP.out a with ⟨-, e⟩ | ⟨x, y, -, -, hx, -⟩
  · exact e
  · exact hx.elim

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_cont_out_none_left {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {σ₁ : Cfg 𝔸 S W Fml Z}
    {ρ₁ : Cfg 𝔸 S W Fml Y} (hP : PRel (Cont d) NoRes σ₁ ρ₁) (a : 𝔸) : σ₁.out.val a = none := by
  rcases hP.out a with ⟨e, -⟩ | ⟨x, y, -, -, hx, -⟩
  · exact e
  · exact hx.elim

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_cont_atBot {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {σ₁ : Cfg 𝔸 S W Fml Z}
    {ρ₁ ρ₁' : Cfg 𝔸 S W Fml Y} (hP : PRel (Cont d) NoRes σ₁ ρ₁)
    (hP' : PRel (Cont d') NoRes σ₁ ρ₁')
    (hnr : ∀ s y p, σ₁.pool.val s ≠ some (Tree.ret y, p)) (hb : ρ₁.AtBot) : ρ₁'.AtBot := by
  obtain ⟨s, p, hs⟩ := hb
  obtain ⟨a, ha, hbot⟩ := hP.thr' hs
  obtain ⟨c', hc', hb'⟩ := hP'.thr ha
  refine ⟨s, p, ?_⟩
  rw [hc']
  have hbot' : (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) = Tree.bind a d := hbot
  rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨α, κ, rfl⟩
  · rw [show c' = Tree.bind ⊥ d' from hb', Tree.bot_bind]
  · exact (hnr s x p ha).elim
  · rw [Tree.bind_node] at hbot'
    exact (Tree.bot_ne_node _ _ hbot').elim

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml Y} {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_rmerge_step (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {ρ₁ : Cfg 𝔸 S W Fml Y}
    (hP : PRel (Cont d') NoRes v.2.1 ρ₁) (hJ : JRel sem E u (v.1, ρ₁, v.2.2))
    (hnr : ∀ s y p, v.2.1.pool.val s ≠ some (Tree.ret y, p))
    (h : (W3r M sem E d).joined.step v v') :
    ∃ u' ρ₁', (sys M sem E).step u u' ∧ PRel (Cont d') NoRes v'.2.1 ρ₁' ∧
      JRel sem E u' (v'.1, ρ₁', v'.2.2) := by
  rcases h with ha | hb
  · cases ha with
    | @mk D₁ σ₁ σ₁' x s B N z hF hs hd =>
      obtain ⟨ρ₁', hsY, hP'⟩ := hs.rel hP (fun c c' p hc hc' hcb => by
        obtain ⟨c'', hc'', hb⟩ := hP.thr hc
        obtain rfl : c' = c'' := (Prod.mk.inj (Option.some.inj (hc'.symm.trans hc''))).1
        rw [show c' = Tree.bind c d' from hb]
        exact head_cont d' hcb fun y e => hnr s y p (e ▸ hc))
      have hY : (W3 M sem E).a (D₁, ρ₁, x) (D₁ ∪ N ∪ supp z.1, ρ₁', x) :=
        EStep.mk (hP.fitsAt hF) hsY hd
      obtain ⟨u', hu', hJ'⟩ := (merge_sim hW hM).step _ _ _ hJ (Or.inl hY)
      exact ⟨u', ρ₁', hu', hP', hJ'⟩
  · cases hb with
    | @mk D₁ σ₁ σ₁' x x' B N l z hF hmv hm hfit hd =>
      cases hmv with
      | @thr _ _ _ _ _ l₀ hl hb =>
        obtain ⟨l', ρ₁', hmY, hP', hl'⟩ := hm.rel hP
        obtain rfl := lrel_noRes_func hl hl'
        obtain ⟨z', hz'⟩ := hfit
        have hY : (W3 M sem E).b (D₁, ρ₁, x) (D₁ ∪ N ∪ supp z.1, ρ₁', x') :=
          EMove.mk (hP.fitsAt hF) hb hmY ⟨z', hP'.fitsAt hz'⟩ hd
        obtain ⟨u', hu', hJ'⟩ := (merge_sim hW hM).step _ _ _ hJ (Or.inr hY)
        exact ⟨u', ρ₁', hu', hP', hJ'⟩
      | @resume σ₂ g₁ g₁' q s y r o hs₂ hs₂' hside' =>
        obtain ⟨hso, -⟩ := hm.cont_inv
        rw [proof_cont_out_none_left hP s] at hso
        cases hso

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_rmerge_move (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {ρ₁ : Cfg 𝔸 S W Fml Y} {acc : Bool}
    (hP : PRel (Cont d') NoRes v.2.1 ρ₁) (hJ : JRel sem E u (v.1, ρ₁, v.2.2))
    (h : (W3r M sem E d).joined.move v acc v') :
    ∃ acc' u' ρ₁', (sys M sem E).move u acc' u' ∧ (acc = true → acc' = true) ∧
      PRel (Cont d') NoRes v'.2.1 ρ₁' ∧ JRel sem E u' (v'.1, ρ₁', v'.2.2) := by
  cases h with
  | @mk D₁ σ₁ σ₁' x x' B N l z hF hmv hm hfit hd =>
    obtain ⟨l₀, hl, hb⟩ := hmv
    obtain ⟨l', ρ₁', hmY, hP', hl'⟩ := hm.rel hP
    obtain rfl := lrel_noRes_func hl hl'
    obtain ⟨z', hz'⟩ := hfit
    have hY : (W3 M sem E).m (D₁, ρ₁, x) acc (D₁ ∪ N ∪ supp z.1, ρ₁', x') :=
      EMove.mk (hP.fitsAt hF) hb hmY ⟨z', hP'.fitsAt hz'⟩ hd
    obtain ⟨b', u', hu', hb', hJ'⟩ := (merge_sim hW hM).move _ _ _ _ hJ hY
    exact ⟨b', u', ρ₁', hu', hb', hP', hJ'⟩

end Pool

end SSA
