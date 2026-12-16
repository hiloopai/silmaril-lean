module

public import Silmaril.SSA.QuotientIteration.Bounded.Defs
import Silmaril.SSA.QuotientIteration.Transport.Thms

public section

namespace Silmaril.SSA.QuotientIteration.Bounded.Proofs

open _root_.SSA Nom SepAlg PoolBisim
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {s d : Finset 𝔸} {m : FsTree 𝔸 (thrSigF 𝔸 F S) X}
    {a : X → FsTree 𝔸 (thrSigF 𝔸 F S) Y}
    {b : Y → FsTree 𝔸 (thrSigF 𝔸 F S) Z}

theorem returns_mono (h : Returns M sem s m) (hs : s ⊆ d) : Returns M sem d m :=
  fun D p hd => (h D p (hs.trans hd)).conseq
    (fun _ _ h => h.mono (Finset.coe_subset.mpr hs)) (fun _ => subset_rfl)

theorem bound_const (h : Returns M sem s m) : Bound M sem s (fun _ : Y => m) :=
  ⟨fun π hπ _ => (h s emp Finset.Subset.rfl).supports π hπ,
    fun _ _ hs _ => returns_mono h hs⟩

theorem bound_ret (s : Finset 𝔸) : Bound (X := X) M sem s FsTree.ret :=
  ⟨fun π _ x => Tree.smul_ret π x, fun _ _ _ hx _ _ hd =>
    Machine.safeD_ret (Tree.supports_ret_iff.mpr (hx.mono (Finset.coe_subset.mpr hd))) hx⟩

theorem bound_elim {c : Z → FsTree 𝔸 (thrSigF 𝔸 F S) Y}
    (ha : Bound M sem s a) (hc : Bound M sem s c) : Bound M sem s (Sum.elim a c) := by
  constructor
  · rintro π h (x | z)
    · exact ha.1 π h x
    · exact hc.1 π h z
  · rintro d (x | z) hs hx
    · exact ha.2 d x hs (fun π h => Sum.inl.inj (hx π h))
    · exact hc.2 d z hs (fun π h => Sum.inr.inj (hx π h))

theorem returns_bind (h : Returns M sem s m) (ha : Bound M sem s a) :
    Returns M sem s (FsTree.bind m a) := by
  intro D p hs
  rw [FsTree.bind_val m ⟨s, ha.1⟩]
  exact (h D p hs).bind ha.1 hs (fun G x r hG _ hx => ha.2 s x Finset.Subset.rfl hx G r (hs.trans hG))

theorem bound_param {c : X → Y → FsTree 𝔸 (thrSigF 𝔸 F S) Z}
    (hc : Bound M sem s (fun p : X × Y => c p.1 p.2)) (hs : s ⊆ d) {x : X}
    (hx : Supports (↑d : Set 𝔸) x) : Bound M sem d (c x) := by
  constructor
  · intro π hπ y
    have eq := hc.1 π (fun i hi => hπ i (hs hi)) (x, y)
    change π • (c x y).val = (c (π • x) (π • y)).val at eq
    rwa [hx π hπ] at eq
  · intro e y hd hy
    exact hc.2 e (x, y) (hs.trans hd)
      (fun π fix => Prod.ext (hx π (fun i hi => fix i (hd hi))) (hy π fix))

theorem bound_bind (ha : Bound M sem s a) {c : X → Y → FsTree 𝔸 (thrSigF 𝔸 F S) Z}
    (hc : Bound M sem s (fun p : X × Y => c p.1 p.2)) :
    ∃ u, Bound M sem u (fun x => FsTree.bind (a x) (c x)) := by
  obtain ⟨k, hk⟩ := FsTree.adm_bind (f := a) (g := c) ⟨s, ha.1⟩ ⟨s, hc.1⟩
  refine ⟨s ∪ k, hk.mono (by simp), fun d x hd hx => ?_⟩
  have hs := Finset.subset_union_left.trans hd
  exact returns_bind (ha.2 d x hs hx) (bound_param hc hs hx)

theorem bound_dagger {c : X → FsTree 𝔸 (thrSigF 𝔸 F S) (Y ⊕ X)}
    (hc : Bound M sem s c) : Bound M sem s (FsTree.dagger c) := by
  have adm : FsTree.Adm c := ⟨s, hc.1⟩
  refine ⟨by simpa only [FsTree.dagger_val adm] using hc.1.dagger, ?_⟩
  intro d x hs hx D p hd
  rw [FsTree.dagger_val adm]
  let I : Set (X × Part 𝔸 W F) := {v | Supports (↑d : Set 𝔸) v.1}
  apply Machine.SafeD.dagger (J := fun _ => I) (hc.1.mono (Finset.coe_subset.mpr hs)) _ hd
    (Tree.supports_ret_iff.mpr (hx.mono (Finset.coe_subset.mpr hd))) hx
  intro G x r hd _ hi
  apply (hc.2 d x hs hi G r hd).conseq _ (fun _ => subset_rfl)
  rintro _ ⟨y | x, w⟩ h
  · exact fun π fix => Sum.inl.inj (h π fix)
  · exact fun π fix => Sum.inr.inj (h π fix)

theorem dagger_of_bound (H : Hypotheses M sem) {f : Arrow M sem X (Y ⊕ X)} {g : Arrow M sem Z (Y ⊕ Z)}
    {c : Z → FsTree 𝔸 (thrSigF 𝔸 F S) (Y ⊕ Z)} (hc : Lift g.run c) (bd : Bound M sem s c)
    {t : Z → X} (ht : FsFun 𝔸 t) (sq : ∀ z, f.run (t z) = (Arrow.seq H g (Arrow.rename t ht)).run z)
    (z : Z) : (Arrow.dagger H f).run (t z) = (Arrow.dagger H g).run z := by
  let d := s ∪ supp z
  let I : Set (Z × Part 𝔸 W F) := {v | Supports (↑d : Set 𝔸) v.1}
  refine Arrow.dagger_of_preserved H f.rep_spec hc (s := d) (J₀ := I) ?_ ?_ ?_ sq z
    ((supp_supports z).mono (by simp [d]))
  · intro π fix i p hi
    rw [show π • i = i from hi π fix]
    exact hi
  · exact fun i _ hi => (supp_subset hi).trans (Finset.subset_union_left.trans Finset.subset_union_left)
  · intro D i p hd _ _ hi
    apply (bd.2 d i Finset.subset_union_left hi D p hd).conseq _ (fun _ => subset_rfl)
    rintro _ ⟨y | w, r⟩ h
    · trivial
    · exact fun π fix => Sum.inr.inj (h π fix)

theorem lift_discrete (H : Hypotheses M sem) (discrete : ∀ (π : FinPerm 𝔸) (y : Y), π • y = y)
    {f : X → PoolClass M sem Y} (ha : Lift f a) : ∃ s, Bound M sem s a := by
  obtain ⟨s, hs⟩ := ha.1
  refine ⟨s, hs, fun d x hd hx D p hD => ?_⟩
  have safe := safe_at H (ha.2 x).1 ((hs.apply_of hd hx).mono (Finset.coe_subset.mpr hD)) p
  exact safe.conseq (fun _ y _ π _ => discrete π y.1) (fun _ => subset_rfl)

end Silmaril.SSA.QuotientIteration.Bounded.Proofs
