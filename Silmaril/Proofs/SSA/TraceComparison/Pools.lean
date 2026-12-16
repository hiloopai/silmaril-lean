module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeCut.Thms
public import Silmaril.SSA.Krishnaswami.Seg.SegAgree.Thms

/-! Compute the observations of Neel Krishnaswami's framed environment. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace Pool

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} {t : 𝔸} {f : Part 𝔸 W Fml}
  {D : Finset 𝔸} {σ τ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q} {g : Option (Part 𝔸 W Fml)}

namespace TraceProofs

private theorem pos {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (r : FrRel M sem E t f u v) : u.2.2 = v.2.2.1 := by
  cases r <;> rfl

theorem covers_iff (r : FrRel M sem E t f (D, σ, q) (D, τ, q, g)) :
    Covers M sem E D σ q q' ↔
      ∃ h, Covers M sem (E.framed sem t f) D τ (q, g) (q', h) := by
  constructor
  · rintro ⟨B, ρ, hr⟩
    obtain ⟨⟨C, υ, b, h⟩, hr', r'⟩ := frame_sim.reach r hr
    cases pos r'
    exact ⟨h, C, υ, hr'⟩
  · rintro ⟨h, B, ρ, hr⟩
    obtain ⟨⟨C, υ, b⟩, hr', r'⟩ := unframe_sim.reach r hr
    cases pos r'
    exact ⟨C, υ, hr'⟩

theorem divAt_iff (r : FrRel M sem E t f (D, σ, q) (D, τ, q, g)) :
    DivAt M sem E D σ q q' ↔
      ∃ h, DivAt M sem (E.framed sem t f) D τ (q, g) (q', h) := by
  constructor
  · rintro ⟨B, ρ, hr, hd⟩
    obtain ⟨⟨C, υ, b, h⟩, hr', r'⟩ := frame_sim.reach r hr
    cases pos r'
    exact ⟨h, C, υ, hr', frame_sim.div r' hd⟩
  · rintro ⟨h, B, ρ, hr, hd⟩
    obtain ⟨⟨C, υ, b⟩, hr', r'⟩ := unframe_sim.reach r hr
    cases pos r'
    exact ⟨C, υ, hr', unframe_sim.div r' hd⟩

theorem ends_iff (r : FrRel M sem E t f (D, σ, q) (D, τ, q, g)) :
    Ends M sem E D σ q σ' q' ↔
      Ends M sem (E.framed sem t f) D τ (q, g) σ' (q', none) ∨
      ∃ υ gf x p pf, Ends M sem (E.framed sem t f) D τ (q, g) υ (q', some gf) ∧
        υ.out.val t = some (x, p) ∧ Join p f pf ∧ σ' = υ.putOut t x pf := by
  constructor
  · rintro ⟨he, B, hr⟩
    obtain ⟨v, hr', r'⟩ := frame_sim.reach r hr
    cases r' with
    | thr =>
      simp only [Cfg.setThr, FMap.dom_insert] at he
      exact (Finset.insert_ne_empty _ _ he).elim
    | @out _ υ _ _ _ _ _ ht hj _ => exact .inr ⟨υ, _, _, _, _, ⟨he, B, hr'⟩, ht, hj, rfl⟩
    | done => exact .inl ⟨he, B, hr'⟩
  · rintro (⟨he, B, hr⟩ | ⟨υ, gf, x, p, pf, ⟨he, B, hr⟩, ht, hj, rfl⟩)
    · obtain ⟨u, hr', r'⟩ := unframe_sim.reach r hr
      cases r'
      exact ⟨he, B, hr'⟩
    · obtain ⟨u, hr', r'⟩ := unframe_sim.reach r hr
      cases r' with
      | thr ht' =>
        have hm := FMap.mem_dom_of_eq_some ht'
        rw [he] at hm
        exact (Finset.notMem_empty t hm).elim
      | out ht' hj' =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
        cases join_func hj hj'
        exact ⟨he, B, hr'⟩

theorem of_segFam (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hp : supp p.1 ⊆ D)
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D c p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D c' p)
    (hle : ∀ (H : SSA.Env 𝔸 W) [MulAction (FinPerm 𝔸) H.Q] (G : Finset 𝔸), H.Named G →
      ∀ q : H.FsQ, H.Fits p.1 q.1 →
        Seg.Obs.Le (M.segFam H G (Tree.fs 𝔸 (Tree.cut c)) (p.1, q))
          (M.segFam H G (Tree.fs 𝔸 (Tree.cut c')) (p.1, q))) :
    LeS M sem Sp D c c' p := by
  apply LeS.of_cut hW hE hI hsem hs.supports hs'.supports hs hs'
  have bound (a : Tree (thrSigF 𝔸 Fml S).R X) (h : Supports (↑D : Set 𝔸) a) :
      supp (Tree.fs 𝔸 (Tree.cut a)) ⊆ D := by
    apply supp_subset
    intro π hπ
    apply Subtype.ext
    change π • (Tree.fs 𝔸 (Tree.cut a)).1 = _
    rw [Tree.fs_val (Tree.supports_cut h)]
    exact Tree.supports_cut h π hπ
  have hr := Machine.refNom_of_le hE hI hW (bound c hs.supports) (bound c' hs'.supports) hp hle
  rwa [Tree.fs_val (Tree.supports_cut hs.supports), Tree.fs_val (Tree.supports_cut hs'.supports)] at hr

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem locksPrecise {g z : Part 𝔸 W Fml} (h : FitsAt sem σ g z) : LocksPrecise sem z := by
  intro ℓ cl hc
  rw [h.agree.cells ℓ] at hc
  cases he : σ.lk.val ℓ with
  | none => rw [he] at hc; cases hc
  | some e =>
    rw [he] at hc
    cases Option.some.inj hc
    exact h.good.precise ℓ e he

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem thread_locksPrecise {g p : Part 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    (h : Fits sem σ g) (ht : σ.pool.val t = some (c, p)) : LocksPrecise sem p := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨_, _, hj⟩ := hz.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  exact LocksPrecise.sub (Sub.of_join_left hj) (locksPrecise hz)

end TraceProofs
end Pool
end SSA
