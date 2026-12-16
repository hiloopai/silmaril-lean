module

public import Silmaril.Proofs.SSA.PoolTraces.Sequences
public import Silmaril.Proofs.SSA.PoolTraces.Forks

/-! Order the two open prefixes and preserve their typing when results
enter or leave the outbox.

Based on Neel Krishnaswami’s *ssa-v2*, `lean/SSA/Thread/`,
`PoolLoopCong3`. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Proofs

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {A : Type u} [Nominal 𝔸 A] {J : Inv 𝔸 W Fml X A} {Q : Post 𝔸 W Fml X}
  {Sp : Stops 𝔸 W Fml} {D s : Finset 𝔸} {p : Part 𝔸 W Fml}
  {c c' : A → Tr 𝔸 Fml S (X ⊕ A)} {a : A} {v v' : Tr 𝔸 Fml S (X ⊕ A)}

theorem toWindow (h : Layer M sem J Q Sp D v v' p) (hm : Monotone Sp) :
    (windows M sem J).ok Sp D v p :=
  weaken (left h) subset_rfl hm (fun _ _ _ _ _ => trivial) (fun _ _ h => hm h)

theorem orderLayer (L : Laws M sem) (h : Layer M sem J Q Sp D v v' p) (hm : Monotone Sp) :
    OpenLe (windows M sem J) Sp D v v' p := by
  induction h with
  | done hx hq =>
    have h := toWindow (Layer.done (J := J) (M := M) (sem := sem) hx hq) hm
    exact ⟨h, h, showsLeS_iff.2 fun _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨fun _ _ h => h, fun _ h => h, fun _ h => h, id⟩⟩
  | next ha hj hd hq hs =>
    have h := toWindow (Layer.next (M := M) (sem := sem) ha hj hd hq hs) hm
    exact ⟨h, h, showsLeS_iff.2 fun _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨fun _ _ h => h, fun _ h => h, fun _ h => h, id⟩⟩
  | fork hP hc hj hs hs' h₁ h₂ i₁ i₂ =>
    have h := Layer.fork hP hc hj hs hs' h₁ h₂
    exact OpenLe.fork L.hW L.hM L.hE L.hI L.hsem (toWindow h hm) (toWindow (right h) hm)
      (fun a ha pc pp hpc hj => i₁ a ha pc pp hpc hj (fun _ _ _ => subset_rfl))
      (fun a ha pc pp pp' hpc hj hj' => i₂ a ha pc pp pp' hpc hj hj' hm)
  | @seq Z _ Q Sp D p P b b' k k' hp hs hb hb' he hk hk' hc ih =>
    have h := Layer.seq hp hs hb hb (.inl rfl) hk hk' hc
    have o := OpenLe.bind_right L.hW L.hM L.hE L.hI L.hsem (fun _ _ h => hp h) (fun _ _ h => hs h)
      hk hk' subset_rfl hb (toWindow h hm) (toWindow (right h) hm)
      fun i z r hi hz hr => ih i z r hi (Tree.supports_ret_iff.1 hz) hr hm
    rcases he with rfl | he
    · exact o
    have hf := toWindow (right (Layer.seq hp hs hb hb' (.inr he) hk hk' hc)) hm
    refine ⟨o.safe, hf, showsLeS_iff.2 fun E _ D' q t T tok hd hSt hSp hF => ?_⟩
    let σ := Cfg.one T t (Tree.bind b k') p tok
    have eq : σ.setThr t (Tree.bind b' k') p = Cfg.one T t (Tree.bind b' k') p tok := by
      unfold σ Cfg.one Cfg.setThr
      congr 1
      exact FMap.ext_val (funext fun a => by simp only [FMap.val_insert, FMap.val_single]; split_ifs <;> rfl)
    refine (showsLeS_iff.1 o.shows E D' q t T tok hd hSt hSp hF).trans ?_
    rw [← eq]
    exact exchange L (Le.mono he hd).shows (hk'.mono (Finset.coe_subset.2 hd))
      (supports_mono hd (sup hf)) (FMap.val_single_self _ _)
      (hSt.known (supports_mono hd (sup o.safe'))) (checked_one o.safe' hd hSp (fits_one_iff.1 hF))
      (stopOk_empty _)

variable {σ τ : Cfg 𝔸 S W Fml X} {C : Discipline M sem X} {E : Env 𝔸 W Fml X}
  {g g' : Part 𝔸 W Fml} {t : 𝔸}

/-- Even a result waiting in an outbox must be safe to resume with its token. -/
structure Held (C : Discipline M sem X) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X)
    (g : Part 𝔸 W Fml) : Prop where
  checked : Checked C D σ g
  out : ∀ t x p, σ.out.val t = some (x, p) → C.ok (σ.stopPost sem t) D (Tree.ret x) p

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
private theorem tokenStep {s : 𝔸} {B N : Finset 𝔸} (h : Step M sem σ g s B N τ)
    (hd : Disjoint σ.pool.dom σ.out.dom) (ht : t ∈ σ.out.dom) :
    τ.tok.val t = σ.tok.val t := by
  have hn : t ≠ s := fun e => Finset.disjoint_left.1 hd (e ▸ h.mem_pool) ht
  cases h with
  | @fork _ _ _ _ _ _ _ _ a _ _ _ _ _ _ hao _ _ _ => exact FMap.val_insert_of_ne _ (fun (e : t = a) => hao (e ▸ ht)) _
  | stop _ _ _ _ => exact FMap.val_erase_of_ne _ hn
  | stopRest _ _ _ _ _ => exact FMap.val_erase_of_ne _ hn
  | _ => rfl

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem tokenMove {l} (h : Move sem σ g l τ g') (ht : t ∈ τ.out.dom) :
    τ.tok.val t = σ.tok.val t := by
  cases h with
  | cont _ _ _ => exact FMap.val_erase_of_ne _ (Finset.mem_erase.1 ht).1
  | _ => rfl

variable {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

theorem Held.estep (h : Held C u.1 u.2.1 (E.part u.2.2)) (hs : (sys M sem E).step u u') :
    Held C u'.1 u'.2.1 (E.part u'.2.2) := by
  refine ⟨Checked.estep hs h.checked, ?_⟩
  cases hs with
  | @mk D σ τ q s B N z hf hs hd =>
    intro t x p ho
    change τ.out.val t = some (x, p) at ho
    have hsub : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
    have old (he : σ.out.val t = some (x, p)) :
        C.ok (τ.stopPost sem t) (D ∪ N ∪ supp z.1) (Tree.ret x) p :=
      C.relax (h.out t x p he) hsub (fun _ _ _ => subset_rfl) fun _ _ _ _ ⟨a, ha, hx⟩ =>
        ⟨a, (tokenStep hs hf.out (FMap.mem_dom_of_eq_some he)).trans ha, hx⟩
    by_cases hr : ∃ y r, σ.pool.val s = some (Tree.ret y, r)
    · obtain ⟨y, r, hy⟩ := hr
      obtain ⟨_, _, rfl⟩ := hs.ret_inv hy
      by_cases e : t = s
      · subst t
        have he : (y, r) = (x, p) := by simpa [Cfg.putOut, Cfg.dropThr] using ho
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact C.relax (h.checked.safe _ _ _ hy) hsub (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
      · exact old (by simpa [Cfg.putOut, Cfg.dropThr, FMap.val_insert_of_ne _ e] using ho)
    · rw [hs.out_eq fun x p e => hr ⟨x, p, e⟩] at ho
      exact old ho

theorem Held.emove {b} (h : Held C u.1 u.2.1 (E.part u.2.2)) (hs : (sys M sem E).move u b u') :
    Held C u'.1 u'.2.1 (E.part u'.2.2) := by
  refine ⟨Checked.emove hs h.checked, ?_⟩
  cases hs with
  | mk _ _ hmv _ _ =>
    intro t x p ho
    exact C.relax (h.out _ _ _ (hmv.out_sub ho))
      (Finset.subset_union_left.trans Finset.subset_union_left) (fun _ _ _ => subset_rfl)
      fun _ _ _ _ ⟨a, ha, hx⟩ => ⟨a, (tokenMove hmv (FMap.mem_dom_of_eq_some ho)).trans ha, hx⟩

theorem Held.reach (hr : (sys M sem E).Reach u u') (h : Held C u.1 u.2.1 (E.part u.2.2)) :
    Held C u'.1 u'.2.1 (E.part u'.2.2) := by
  induction hr with
  | refl => exact h
  | tail _ ht ih =>
    rcases ht with hs | ⟨_, hm⟩
    · exact ih.estep hs
    · exact ih.emove hm

theorem Held.unret (h : Held C D σ g) (hu : Unret σ.out.dom σ τ) : Checked C D τ g := by
  obtain ⟨z, hf⟩ := h.checked.fits
  refine ⟨⟨z, hu.fitsAt hf⟩, fun t v p ht => ?_⟩
  have e : τ.stopPost sem t = σ.stopPost sem t := by unfold Cfg.stopPost; rw [hu.tok]
  rw [e]
  by_cases ho : t ∈ σ.out.dom
  · obtain ⟨y, r, hy, _, hr, _⟩ := hu.pend t ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr.symm.trans ht))
    exact h.out _ _ _ hy
  · exact h.checked.safe _ _ _ ((hu.same t ho).1.symm.trans ht)

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem cells {Z : Type u} [MulAction (FinPerm 𝔸) Z] {f : FMap 𝔸 Z}
    (hd : f.dom ⊆ D) (h : ∀ t z, f.val t = some z → Supports (↑D : Set 𝔸) z) :
    Supports (↑D : Set 𝔸) f := by
  intro π hp
  refine FMap.ext_val (funext fun t => ?_)
  cases he : f.val t with
  | some z =>
    have ht := hp t (hd (FMap.mem_dom_of_eq_some he))
    simpa only [ht, h t z he π hp] using FMap.smul_val_of_some π he
  | none =>
    apply FMap.not_mem_dom_iff.1
    intro hh
    have hi : π⁻¹ t ∈ f.dom := FMap.mem_smul_dom.1 (by rwa [FinPerm.apply_inv_self])
    have eq := hp (π⁻¹ t) (hd hi)
    rw [FinPerm.apply_inv_self] at eq
    exact FMap.not_mem_dom_iff.2 he (eq.symm ▸ hi)

theorem knownUnret (hk : Supports (↑D : Set 𝔸) σ) (hu : Unret σ.out.dom σ τ)
    (h : Checked C D τ g) : Supports (↑D : Set 𝔸) τ := by
  obtain ⟨hs, _, _, hr, ht⟩ := Cfg.supports_iff.1 hk
  have ho : τ.out.dom = ∅ := by rw [hu.out_dom, Finset.sdiff_self]
  refine Cfg.supports_iff.2 ⟨hu.tbl.symm ▸ hs, cells (by rw [hu.pool_dom]; exact Cfg.ids_subset hk) ?_,
    cells (by rw [ho]; exact Finset.empty_subset _) ?_, hu.rest.symm ▸ hr, hu.tok.symm ▸ ht⟩
  · rintro t ⟨v, p⟩ he
    refine supports_pair (C.advance (h.safe _ _ _ he)).sup (supports_iff_supp.2 ?_)
    by_cases e : t ∈ σ.out.dom
    · obtain ⟨_, _, hx, _, hy, _⟩ := hu.pend t e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hy.symm.trans he))
      exact (Cfg.supports_out hk hx).2.2
    · exact (Cfg.supports_thr hk ((hu.same t e).1.symm.trans he)).2.2
  · intro t z he
    exact (Finset.notMem_empty t (ho ▸ FMap.mem_dom_of_eq_some he)).elim

end SSA.Pool.PoolTraces.Proofs
