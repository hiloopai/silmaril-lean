module

public import Silmaril.Proofs.SSA.PoolBisim.Normalize
import Silmaril.SSA.Krishnaswami.Thread.PoolForget.Thms

/-!
# Single-thread comparison and independence of the resumption representative

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7, P8 and G4.
-/

@[expose] public section

universe u

namespace SSA.PoolBisim.Proofs
open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {K : Finset 𝔸}

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} {q : E.Q}
  {c d : Tree (thrSigF 𝔸 Fml S).R X} {σ τ : Cfg 𝔸 S W Fml X}
  (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))

omit [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem observations_subset : observations M sem E D σ q ⊆ observations M sem E D τ q ↔
    PoolLe M sem E D σ τ q := by
  constructor
  · intro h
    exact ⟨fun w r => h (a := .ends w r), fun r => h (a := .covers r),
      fun r => h (a := .divAt r), h (a := .infs)⟩
  · rintro h (_ | _ | _ | _)
    · exact h.ends _ _
    · exact h.covers _
    · exact h.divAt _
    · exact h.infs

private theorem one_swap (h : Replaces M sem p c d) :
    Swap M sem (Cfg.one T t c p o) (Cfg.one T t d p o) :=
  ⟨t, c, d, p, FMap.val_single_self _ _, h, by simp [Cfg.one, Cfg.setThr, fmap_single_insert]⟩

theorem replaces_of_safe (hb : M.Bisim c d)
    (hc : M.SafeD sem Q Sp D c p) (hd : M.SafeD sem Q Sp D d p) : Replaces M sem p d c :=
  Or.inr ⟨Or.inr ⟨D, hc.conseq (fun _ _ _ => trivial) (fun _ _ _ => trivial),
    hd.conseq (fun _ _ _ => trivial) (fun _ _ _ => trivial)⟩, hb⟩

include hW hM hE hI hsem

/-- A full typed comparison, using auxiliary runs without a length bound. -/
private theorem safe_le (hc : M.SafeD sem Q Sp D c p) (hd : M.SafeD sem Q Sp D d p)
    (h : Replaces M sem p d c) : LeS M sem Sp D c d p := by
  have hs : M.SafeD sem (fun _ => Set.univ) Sp D c p :=
    hc.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  have hs' : M.SafeD sem (fun _ => Set.univ) Sp D d p :=
    hd.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  refine ⟨hs, hs', showsLeS_iff.2 ?_⟩
  intro E _ D' q t T o hD hS ho hf
  exact poolLe_swap hW hM hE hI hsem
    (hS.known (hs.supports.mono (Finset.coe_subset.2 hD)))
    (hS.known (hs'.supports.mono (Finset.coe_subset.2 hD)))
    (fits_one_iff.1 hf) (Or.inl (good_one_of_safeD hs hD ho hf)) (one_swap h)

theorem ref_le (h : M.TRef sem Q Sp D c d p) : LeS M sem Sp D c d p :=
  safe_le hW hM hE hI hsem h.unfold.safe h.unfold.safe' (replaces_of_ref h)

theorem bisim_safe (hb : M.Bisim c d) (hc : M.SafeD sem Q Sp D c p) (hd : M.SafeD sem Q Sp D d p) :
    Pool.EquivS M sem Sp D c d p :=
  ⟨safe_le hW hM hE hI hsem hc hd (replaces_of_safe hb hc hd),
    safe_le hW hM hE hI hsem hd hc (replaces_of_safe hb.symm hd hc)⟩

theorem bisim_shows (hl : LocalEnabled M) (hc : Supports (↑D : Set 𝔸) c)
    (hd : Supports (↑D : Set 𝔸) d) (h : M.Bisim c d) : ShowsLeS M sem Sp D c d p := by
  apply showsLeS_iff.2
  intro E _ D' q t T o hD hS _ hf
  exact poolLe_swap hW hM hE hI hsem
    (hS.known (hc.mono (Finset.coe_subset.2 hD))) (hS.known (hd.mono (Finset.coe_subset.2 hD)))
    (fits_one_iff.1 hf) (Or.inr hl) (one_swap (Or.inr ⟨Or.inl hl, h⟩))

variable {m m' : FsTree 𝔸 (thrSigF 𝔸 Fml S) X}

omit hM hI in
/-- Forget the support used in the setoid comparison while preserving every
test carried out with any common support. -/
theorem toPool_eq_iff (hm : Supports (↑D : Set 𝔸) m.1) (hm' : Supports (↑D : Set 𝔸) m'.1) :
    toPool M sem m = toPool M sem m' ↔
      ∀ p, ShowsLe M sem D m.1 m'.1 p ∧ ShowsLe M sem D m'.1 m.1 p := by
  constructor
  · intro e p
    obtain ⟨G, h⟩ := Quotient.exact e
    have hG : G ⊆ D ∪ G := Finset.subset_union_right
    exact ⟨((h p).1.mono hG).forget hW hE hsem hm hm',
      ((h p).2.mono hG).forget hW hE hsem hm' hm⟩
  · exact fun h => Quotient.sound ⟨D, h⟩

/-- Bisimulation lies in the kernel of the open-pool interpretation. -/
theorem toPool_eq_of_bisim (hl : LocalEnabled M) (hb : M.Bisim m.1 m'.1) :
    toPool M sem m = toPool M sem m' := by
  obtain ⟨D, hm⟩ := m.2
  obtain ⟨G, hm'⟩ := m'.2
  have hc : Supports (↑(D ∪ G) : Set 𝔸) m.1 := hm.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have hd : Supports (↑(D ∪ G) : Set 𝔸) m'.1 := hm'.mono (Finset.coe_subset.2 Finset.subset_union_right)
  exact Quotient.sound ⟨D ∪ G, fun _ =>
    ⟨bisim_shows hW hM hE hI hsem hl hc hd hb, bisim_shows hW hM hE hI hsem hl hd hc hb.symm⟩⟩

theorem res_eq (hl : LocalEnabled M)
    (m : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) (hm : Supports (↑D : Set 𝔸) m.1)
    (hs : Start E D T t p o q) (hf : Fits sem (Cfg.one T t m.1 p o) (E.part q)) :
    resObservations sem ((M.toRes Fml hE hI hW).app m) E D T t p o q =
      observations M sem E D (Cfg.one T t m.1 p o) q := by
  ext v
  constructor
  · rintro ⟨m', he, hm', hv⟩
    have hh := bisim_shows hW hM hE hI hsem (Sp := fun _ => ∅) (p := p) hl hm' hm
      (Machine.toRes_eq_iff.1 he)
    exact observations_subset.2 (showsLeS_iff.1 hh E D q t T o subset_rfl hs (stopOk_empty o)
      (fits_one_iff.1 hf)) hv
  · exact fun hv => ⟨m, rfl, hm, hv⟩

theorem safe_res_eq
    (m : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) (hm : M.SafeD sem (fun _ => Set.univ) Sp D m.1 p)
    (hs : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t m.1 p o) (E.part q)) :
    safeResObservations sem Sp ((M.toRes Fml hE hI hW).app m) E D T t p o q =
      observations M sem E D (Cfg.one T t m.1 p o) q := by
  ext v
  constructor
  · rintro ⟨m', he, hm', hv⟩
    have ord := (bisim_safe hW hM hE hI hsem (Machine.toRes_eq_iff.1 he) hm' hm).1.shows
    exact observations_subset.2 (showsLeS_iff.1 ord E D q t T o subset_rfl hs ho (fits_one_iff.1 hf)) hv
  · exact fun hv => ⟨m, rfl, hm, hv⟩

end SSA.PoolBisim.Proofs
