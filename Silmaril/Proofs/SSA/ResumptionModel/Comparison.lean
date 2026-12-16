module

public import Silmaril.SSA.ResumptionModel.Comparison.Defs

/-! The comparison uses Krishnaswami's lifting and reflection of runs through a pure bind. -/

public section

namespace Silmaril.SSA.ResumptionModel.Proofs

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 Fml X Y : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {W : Type u} [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)

private theorem end_eq {a b : Tree.End 𝔸 Fml S X} (h : EndBisim M.Bisim a b) :
    Head.map (quotientMap hE hI hW) (project a) =
      Head.map (quotientMap hE hI hW) (project b) := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨t, t', k, v, f, g, rfl, rfl, hf, hg, hfg⟩
  · rfl
  · apply Subtype.ext
    change (readEnd (.inr t)).map _ = (readEnd (.inr t')).map _
    rw [readEnd_node hf, readEnd_node hg]
    apply congrArg (RawHead.op k v)
    funext r
    apply Machine.toRes_eq_iff.mpr
    obtain ⟨s, hs⟩ := Tree.fs_sub_of_fs hf r
    obtain ⟨s', hs'⟩ := Tree.fs_sub_of_fs hg r
    rw [Tree.fs_val hs, Tree.fs_val hs']
    exact hfg r

private noncomputable def decode :
    Arrow 𝔸 (M.EndCls Fml hE hI hW X) (Head 𝔸 Fml X (Classes hE hI hW Fml X)) where
  toFun := Quotient.lift (fun a => Head.map (quotientMap hE hI hW) (project a))
    (fun _ _ h => h.elim (fun e => by rw [e]) (end_eq hE hI hW))
  map_smul' π q := by
    obtain ⟨e, rfl⟩ := Quotient.exists_rep q
    exact ((Head.map (quotientMap hE hI hW)).comp project).map_smul π e

private theorem pushed (t : Threads 𝔸 Fml S X) (i : Test 𝔸 W) :
    mapObs (Head.map (quotientMap hE hI hW)) (first M t i) =
      mapObs (decode hE hI hW) (M.segFam i.env i.names (M.cutCls Fml hE hI hW t) i.pos) := by
  let q : Arrow 𝔸 (Tree.End 𝔸 Fml S X) (M.EndCls Fml hE hI hW X) :=
    ⟨M.endCls Fml hE hI hW, fun _ _ => rfl⟩
  change _ = mapObs _ (M.segFam _ _ (mapTree q (cutTree t)) _)
  rw [segFam_map hE hI hW i.named, first, ← mapObs_comp, ← mapObs_comp]
  rfl

/-- The commuting square for the actual projection of threads onto their classes. -/
theorem out_quotient (t : Threads 𝔸 Fml S X) (i : Test 𝔸 W) :
    out hE hI hW (quotientMap hE hI hW t) i =
      mapObs (Head.map (quotientMap hE hI hW)) (first M t i) := by
  let q := quotientMap hE hI hW t
  let r := Classical.choose (Machine.toRes_surjective q)
  have hr : M.Bisim r.1 t.1 := Machine.toRes_eq_iff.mp (Classical.choose_spec (Machine.toRes_surjective q))
  change mapObs _ (first M r i) = _
  rw [pushed, pushed, (Machine.bisim_iff_segFam_cutCls r t).mp hr
    i.pos.1 i.env i.names i.named i.pos.2 i.fits]

private def kernel (f : Arrow 𝔸 (Threads 𝔸 Fml S X) Y)
    (s t : Tree (thrSigF 𝔸 Fml S).R X) : Prop :=
  ∃ a b : Threads 𝔸 Fml S X, s = a.1 ∧ t = b.1 ∧ f a = f b

private def valid (e : Tree.End 𝔸 Fml S X) :=
  ∀ t, e = Sum.inr t → ∃ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
    (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X),
    t.1 = SSA.Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ

private theorem end_rel (f : Arrow 𝔸 (Threads 𝔸 Fml S X) Y)
    {a b : Tree.End 𝔸 Fml S X} (ha : valid a) (hb : valid b)
    (h : Head.map f (project a) = Head.map f (project b)) : EndBisim (kernel f) a b := by
  have e : (readEnd a).map f = (readEnd b).map f := congrArg Subtype.val h
  cases a with
  | inl x =>
    cases b with
    | inl y => exact Or.inl ⟨x, rfl, congrArg Sum.inl (RawHead.ret.inj e).symm⟩
    | inr b =>
      obtain ⟨k, v, g, hg⟩ := hb _ rfl
      rw [readEnd_node hg] at e
      cases e
  | inr a =>
    obtain ⟨k, v, g, hg⟩ := ha _ rfl
    rw [readEnd_node hg] at e
    cases b with
    | inl y => cases e
    | inr b =>
      obtain ⟨k', v', g', hg'⟩ := hb _ rfl
      rw [readEnd_node hg'] at e
      obtain ⟨rfl, hv, hn⟩ := RawHead.op.inj e
      obtain rfl := eq_of_heq hv
      refine Or.inr ⟨a, b, k, v, g, g', rfl, rfl, hg, hg', fun r => ?_⟩
      obtain ⟨_, hs⟩ := Tree.fs_sub_of_fs hg r
      obtain ⟨_, hs'⟩ := Tree.fs_sub_of_fs hg' r
      exact ⟨Tree.fs 𝔸 (g r), Tree.fs 𝔸 (g' r), (Tree.fs_val hs).symm,
        (Tree.fs_val hs').symm, congrFun (eq_of_heq hn) r⟩

include hE hI hW in
private theorem bisimStep (f : Arrow 𝔸 (Threads 𝔸 Fml S X) Y) (a b : Threads 𝔸 Fml S X)
    (hf : ∀ i, mapObs (Head.map f) (first M a i) = mapObs (Head.map f) (first M b i)) :
    M.BisimF (kernel f) a.1 b.1 := by
  refine ⟨a.2, b.2, fun D w ha hb hw => ?_⟩
  let g := (Head.map f).comp (project (S := S) (X := X))
  have hg := supports_map (S := S) g (↑D : Set 𝔸)
  have hsa : Supports (↑D : Set 𝔸) (mapTree g (cutTree a)).1 := by
    simpa only [mapTree, cutTree, Set.union_self] using Tree.supports_bind (Tree.supports_cut ha) hg
  have hsb : Supports (↑D : Set 𝔸) (mapTree g (cutTree b)).1 := by
    simpa only [mapTree, cutTree, Set.union_self] using Tree.supports_bind (Tree.supports_cut hb) hg
  have H := (Machine.agreeNom_iff_segFam_of_supports.{u,u} hE hI hW hsa hsb hw).mpr
    (fun E _ G hN q fit => by
      change M.segFam E G (mapTree g (cutTree a)) (w, q) = M.segFam E G (mapTree g (cutTree b)) (w, q)
      rw [segFam_map hE hI hW hN, segFam_map hE hI hW hN, show g = (Head.map f).comp project from rfl,
        mapObs_comp, mapObs_comp]
      exact hf ⟨E, G, hN, (w, q), fit⟩)
  have P := (Machine.agreeNom_iff_relNom hE hI hW hsa hsb hw).mp H
  refine (Machine.RelNom.of_bind_ret hE hI hW (Tree.supports_cut ha) (Tree.supports_cut hb)
    hw hg hg P).mono_exits ?_
  rintro E _ D' q _ _ _ _ B N e h₁ q₁ B' e' ex ex' ⟨_, he⟩
  exact end_rel f (ex.cut_end rfl a.2) (ex'.cut_end rfl b.2) he

include hE hI hW in
/-- Every equivariant identification stable under the full family of tests is a bisimulation. -/
theorem bisim_of_kernel (f : Arrow 𝔸 (Threads 𝔸 Fml S X) Y)
    (hf : ∀ s t, f s = f t → ∀ i, mapObs (Head.map f) (first M s i) =
      mapObs (Head.map f) (first M t i)) {s t : Threads 𝔸 Fml S X} (h : f s = f t) :
    M.Bisim s.1 t.1 := by
  refine ⟨kernel f, ⟨s, t, rfl, rfl, h⟩, ?_⟩
  rintro _ _ ⟨a, b, rfl, rfl, hab⟩
  exact bisimStep hE hI hW f a b (hf a b hab)

/-- Joint injectivity over the fitting tests. -/
theorem out_injective : Function.Injective (out (X := X) (Fml := Fml) hE hI hW) := by
  intro s t he
  obtain ⟨a, rfl⟩ := Machine.toRes_surjective s
  obtain ⟨b, rfl⟩ := Machine.toRes_surjective t
  apply Machine.toRes_eq_iff.mpr
  apply Machine.Bisim.fold
  let q := quotientMap (X := X) (Fml := Fml) hE hI hW
  have hs := bisimStep hE hI hW q a b (fun i =>
    (out_quotient hE hI hW a i).symm.trans ((congrFun he i).trans (out_quotient hE hI hW b i)))
  refine hs.mono ?_
  rintro _ _ ⟨c, d, rfl, rfl, h⟩
  exact Machine.toRes_eq_iff.mp h

end Silmaril.SSA.ResumptionModel.Proofs
