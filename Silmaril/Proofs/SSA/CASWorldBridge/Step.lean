module

public import Silmaril.SSA.CASWorldBridge.Defs

public section
namespace SSA.CASWorldBridge.Proofs

open Nom SepAlg RAV Pool
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W B F X : Type} [NomSepAlg A W] [NomSepAlg A B] [Nominal A F] [Nominal A X]
  {M : Machine A S W} {R : Over M B}
  {sem : F → Set (Part A W F)} {t : A} {g : Part A W F} {D E : Finset A}
  {s : St A S X} {V : Views A} {m : B} {σ : Cfg A S W F X} {τ : Tok A F}
variable {p : WSlot A → Part A B F} {f : F}
  {Q : Set (X × Part A W F)} {Sp : Set (Part A W F)}
variable {G : B} {c c' : St A S X × Views A} {n : B} {U : Finset A}

private theorem main_none (h : RInv R sem t g D c m σ) : σ.th.val t = none := by
  apply FMap.val_eq_none
  intro ht
  have he := (h.rel.corr.th t).mpr ht
  simp [St.mode, FMap.val_eq_none h.rel.corr.fresh] at he

/-- With a new fitting product, only the bound on run tokens needs rechecking. -/
private theorem reframe (h : RInv R sem t g D c m σ) {g' : Part A W F}
    (hf : FitsAt sem σ g' (R.erase m, τ)) (hd : τ.2.2.dom ⊆ D) :
    RInv R sem t g' D c m σ := by
  refine ⟨⟨h.rel.corr, ⟨τ, hf⟩, h.rel.safe, ?_⟩, h.cur⟩
  intro τ' hf'
  obtain rfl := (Prod.mk.inj (hf'.prod.func hf.prod)).2
  exact hd

/-- Reserve a run token for the main identifier in the logical environment.
An arbitrary witness returned by `forward9BA` must then leave it there.
Removing the reservation recovers the empty main stop post. -/
theorem step (f : F) (h : Framed R sem Q G t D c m σ τ)
    (hs : RPoolStep R.MR c m U c' n) (hd : Disjoint U D) :
    ∃ D' σ' τ', Framed R sem Q G t D' c' n σ' τ' := by
  let g : Part A W F := (R.erase G, emp)
  let υ : Tok A F := (τ.1, τ.2.1, τ.2.2.insert t ⟨f⟩)
  have add : Join ((R.erase m, τ) : Part A W F) (runTok W t f) (R.erase m, υ) :=
    join_runTok_of_not_mem f h.noRun
  obtain ⟨r, hr, hj⟩ := h.fits.prod.take Cfg.env_mem_slots
  obtain ⟨g', hg', hz⟩ := join_assoc (join_comm hj) add
  change Join g (runTok W t f) g' at hg'
  have fits : FitsAt sem σ g' (R.erase m, υ) := by
    refine ⟨?_, h.fits.agree.runIns (main_none h.inv) f, h.fits.good, h.fits.out⟩
    rw [σ.part_env g g']
    exact BigJoin.replace Cfg.env_mem_slots hr (join_comm hz)
  have bound : υ.2.2.dom ⊆ D := by
    rw [show υ.2.2 = τ.2.2.insert t ⟨f⟩ from rfl, FMap.dom_insert]
    exact Finset.insert_subset h.inv.rel.corr.main (h.inv.rel.runs τ h.fits)
  obtain ⟨D', σ', inv, keep⟩ := (reframe h.inv fits bound).forward9BA hs hd
  have post := keep.good (fun _ _ => Q) (fun _ _ _ _ => Set.Subset.rfl) ⟨⟨_, fits⟩, h.post.safe⟩
  obtain ⟨υ', fits'⟩ := inv.rel.whole
  let τ' : Tok A F := (υ'.1, υ'.2.1, υ'.2.2.erase t)
  obtain ⟨r', hr', hj'⟩ := fits'.prod.take Cfg.env_mem_slots
  obtain ⟨w, hw, hw'⟩ := join_assoc (join_comm hg') hj'
  have ew : w = (R.erase n, τ') := join_runTok_eq hw'
  rw [ew] at hw
  have finalFits : FitsAt sem σ' g (R.erase n, τ') := by
    refine ⟨?_, fits'.agree.runDel ?_, fits'.good, fits'.out⟩
    · rw [σ'.part_env g' g]
      exact BigJoin.replace Cfg.env_mem_slots hr' hw
    · intro q
      rw [main_none inv]
      simp
  have dom : τ'.2.2.dom = υ'.2.2.dom.erase t := FMap.dom_erase _ _
  refine ⟨D', σ', τ', reframe inv finalFits ?_, finalFits, ⟨⟨_, finalFits⟩, post.safe⟩,
    keep.main h.main, ?_, h.inv.step_sub hs h.frame ⟨emp, join_comm (join_emp _)⟩⟩
  · rw [dom]
    exact (Finset.erase_subset t υ'.2.2.dom).trans (inv.rel.runs υ' fits')
  · rw [dom]
    exact Finset.notMem_erase t υ'.2.2.dom

end SSA.CASWorldBridge.Proofs
