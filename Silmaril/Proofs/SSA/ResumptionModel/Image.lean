module

public import Silmaril.SSA.ResumptionModel.Image.Defs

public section

namespace Silmaril.SSA.ResumptionModel.Proofs

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 Fml X Y Z P L J : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 P] [Nominal 𝔸 L]

private theorem restrict_kernel (f : Arrow 𝔸 X Y) (g : Arrow 𝔸 X Z)
    (h : ∀ a b, f a = f b → g a = g b) (o o' : Res 𝔸 (X × P))
    (e : mapExit f o = mapExit f o') : mapExit g o = mapExit g o' := by
  have rename (π : FinPerm 𝔸) (a b : X × P) (he : π • (f a.1, a.2) = (f b.1, b.2)) :
      π • (g a.1, a.2) = (g b.1, b.2) :=
    Prod.ext ((g.map_smul π _).symm.trans (h _ _ ((f.map_smul π _).trans (congrArg Prod.fst he))))
      (show π • a.2 = b.2 from congrArg Prod.snd he)
  obtain ⟨B, a, rfl, _⟩ := o.exists_rep_disjoint ∅
  obtain ⟨B', b, rfl, _⟩ := o'.exists_rep_disjoint ∅
  have hs : supp (𝔸 := 𝔸) (g a.1, a.2) ⊆ supp (𝔸 := 𝔸) (f a.1, a.2) :=
    supp_subset fun π hπ => rename π a a (supp_supports (f a.1, a.2) π hπ)
  obtain ⟨π, he, hn⟩ := Res.mk_eq_mk.mp e
  exact Res.mk_eq_mk.mpr ⟨π, rename π a b he, fun n hk => hn n (hs hk)⟩

private theorem map_kernel (f : Arrow 𝔸 X Y) (g : Arrow 𝔸 X Z)
    (h : ∀ a b, f a = f b → g a = g b) (o o' : Seg.NObs 𝔸 P L X)
    (e : mapObs f o = mapObs f o') : mapObs g o = mapObs g o' := by
  have sub (a b : Seg.NObs 𝔸 P L X) (he : mapObs f a = mapObs f b) :
      (mapObs g a).ex ⊆ (mapObs g b).ex := by
    rintro ⟨m, v⟩ ⟨w, hw, rfl⟩
    have hv : (m, mapExit f w) ∈ (mapObs f b).ex := by rw [← he]; exact ⟨w, hw, rfl⟩
    obtain ⟨v, hv, heq⟩ := hv
    exact ⟨v, hv, restrict_kernel f g h _ _ heq⟩
  have ht := congrArg Seg.Obs.inf e
  exact Seg.Obs.ext' (fun _ _ => ⟨fun x => sub o o' e x, fun x => sub o' o e.symm x⟩)
    (fun d => Set.ext_iff.mp (congrArg Seg.Obs.dead e) d) (iff_of_eq ht)

variable {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {W : Type u} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}

/-- Choose a distinguishing test for each pair and kernel that admits one. -/
theorem exists_separating (M : Machine 𝔸 S W) (Fml X : Type u) [Nominal 𝔸 Fml] [Nominal 𝔸 X] :
    ∃ (J : Type u) (e : J → Test 𝔸 W), Separates M Fml X e := by
  let T := Threads 𝔸 Fml S X
  let H := Head 𝔸 Fml X T
  let bad (v : T × T × (H → H → Prop)) (i : Test 𝔸 W) :=
    ∃ (Z : Type u) (_ : Nominal 𝔸 Z) (g : Arrow 𝔸 H Z),
      (∀ a b, v.2.2 a b → g a = g b) ∧ mapObs g (first M v.1 i) ≠ mapObs g (first M v.2.1 i)
  let J := {v // ∃ i, bad v i}
  let e := fun j : J => j.2.choose
  refine ⟨J, e, fun Y _ f a b h i => ?_⟩
  by_contra ne
  let q : Arrow 𝔸 H (Head 𝔸 Fml X Y) := Head.map f
  let j : J := ⟨(a, b, fun x y => q x = q y), i, _, inferInstance, q, fun _ _ k => k, ne⟩
  obtain ⟨Z, n, g, hg, hn⟩ := j.2.choose_spec
  exact hn (map_kernel q g hg _ _ (h j))

variable (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (e : J → Test 𝔸 W)

theorem quotient_commutes : Commutes (threadSystem Fml X e M)
    (classSystem Fml X hE hI hW e) (quotientMap hE hI hW) := by
  exact fun t => funext fun j => out_quotient hE hI hW t (e j)

/-- No homomorphism on the quotient can identify different classes. -/
theorem classSystem_simple (he : Separates M Fml X e)
    (B : System (unrestricted (testProfile S e) Fml X))
    (f : Arrow 𝔸 (Classes hE hI hW Fml X) B.Y)
    (hf : Commutes (classSystem Fml X hE hI hW e) B f) : Function.Injective f := by
  let A := threadSystem Fml X e M
  let q := quotientMap (Fml := Fml) (X := X) hE hI hW
  have hc (t : Threads 𝔸 Fml S X) : (A.next t).map (f.comp q) = B.next (f (q t)) :=
    (View.map_comp q f _).trans ((congrArg (View.map f)
      (quotient_commutes hE hI hW e t).symm).trans (hf (q t)).symm)
  intro x y h
  obtain ⟨a, rfl⟩ := Machine.toRes_surjective x
  obtain ⟨b, rfl⟩ := Machine.toRes_surjective y
  apply Machine.toRes_eq_iff.mpr
  refine bisim_of_kernel hE hI hW (f.comp q) ?_ h
  intro c d hcd
  apply he
  exact fun j => congrFun ((hc c).trans ((congrArg B.next hcd).trans (hc d).symm)) j

/-- The thread quotient embeds in a bounded final carrier. The embedding's
range is exactly the denotations of threads, and its kernel there is precisely bisimulation. -/
theorem exists_image (he : Separates M Fml X e) :
    ∃ B : System (unrestricted (testProfile S e) Fml X), IsFinal B ∧
      ∃ f : Arrow 𝔸 (Classes hE hI hW Fml X) B.Y,
        Commutes (classSystem Fml X hE hI hW e) B f ∧ Function.Injective f ∧
        Commutes (threadSystem Fml X e M) B (f.comp (quotientMap hE hI hW)) ∧
        Set.range f = Set.range (f.comp (quotientMap hE hI hW)) ∧
        ∀ a b : Threads 𝔸 Fml S X,
          f (quotientMap hE hI hW a) = f (quotientMap hE hI hW b) ↔ M.Bisim a.1 b.1 := by
  obtain ⟨B, hB⟩ := exists_final (unrestricted (testProfile S e) Fml X)
  obtain ⟨f, hf, _⟩ := hB (classSystem Fml X hE hI hW e)
  have hi := classSystem_simple hE hI hW e he B f hf
  let q := quotientMap (Fml := Fml) (X := X) hE hI hW
  refine ⟨B, hB, f, hf, hi, ?_, ?_, ?_⟩
  · intro a
    exact (hf (q a)).trans ((congrArg (View.map f) (quotient_commutes hE hI hW e a)).trans
      (View.map_comp _ _ _).symm)
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := Machine.toRes_surjective x
      exact ⟨a, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨q x, rfl⟩
  · exact fun _ _ => hi.eq_iff.trans Machine.toRes_eq_iff

end Silmaril.SSA.ResumptionModel.Proofs
