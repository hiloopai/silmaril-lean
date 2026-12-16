module

public import Silmaril.SSA.Krishnaswami.Thread.BisimLaws.Thms
public import Silmaril.SSA.Krishnaswami.Par.RelNomIter.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/BisimIter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

namespace Machine

variable {M : Machine 𝔸 S W} {f : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}
  {g : Z → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {t : Z → X} {s₀ : Finset 𝔸}

/-- `id + t`, as a continuation. -/
private abbrev unifT (t : Z → X) : Y ⊕ Z → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X) :=
  Sum.elim (fun y => Tree.ret (Sum.inl y)) fun z' => Tree.ret (Sum.inr (t z'))

omit [Infinite 𝔸] in
private theorem funSupports_unifT (ht : FunSupports (↑s₀ : Set 𝔸) t) :
    FunSupports (↑s₀ : Set 𝔸) (unifT (𝔸 := 𝔸) (Fml := Fml) (S := S) (Y := Y) t) := fun π hπ w => by
  cases w with
  | inl y =>
    show π • (Tree.ret (Sum.inl y) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)) = Tree.ret (Sum.inl (π • y))
    rw [Tree.smul_ret, Sum.smul_inl]
  | inr z' =>
    show π • (Tree.ret (Sum.inr (t z')) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)) =
      Tree.ret (Sum.inr (t (π • z')))
    rw [Tree.smul_ret, Sum.smul_inr, ht π hπ]

omit [Infinite 𝔸] in
private theorem funSupports_resume_comp (hf : FunSupports (↑s₀ : Set 𝔸) f)
    (ht : FunSupports (↑s₀ : Set 𝔸) t) :
    FunSupports (↑s₀ : Set 𝔸) (Sum.elim Tree.ret fun z => Tree.dagger f (t z)) := fun π hπ w => by
  cases w with
  | inl y => exact hf.resume π hπ (Sum.inl y)
  | inr z' =>
    show π • Tree.dagger f (t z') = Tree.dagger f (t (π • z'))
    rw [hf.dagger π hπ, ht π hπ]

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem bind_unifT (e : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)) :
    Tree.bind (Tree.bind e (unifT t)) (Sum.elim Tree.ret (Tree.dagger f)) =
      Tree.bind e (Sum.elim Tree.ret fun z => Tree.dagger f (t z)) := by
  rw [Tree.bind_assoc]
  congr 1
  funext w
  cases w with
  | inl y => exact Tree.ret_bind _ _
  | inr z' => exact Tree.ret_bind _ _

omit [Infinite 𝔸] in
private theorem supports_of_inl {s : Set 𝔸} {x : X} (h : Supports s (Sum.inl x : X ⊕ Y)) :
    Supports s x := fun π hπ => by
  have := h π hπ
  rw [Sum.smul_inl] at this
  exact Sum.inl.inj this

omit [Infinite 𝔸] in
private theorem supports_of_inr {s : Set 𝔸} {y : Y} (h : Supports s (Sum.inr y : X ⊕ Y)) :
    Supports s y := fun π hπ => by
  have := h π hπ
  rw [Sum.smul_inr] at this
  exact Sum.inr.inj this

omit [Infinite 𝔸] in
private theorem fs_bind {c : Tree (thrSigF 𝔸 Fml S).R X} {d : X → Tree (thrSigF 𝔸 Fml S).R Y}
    (hc : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑s₀ : Set 𝔸) d) :
    ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) (Tree.bind c d) := by
  obtain ⟨s, hs⟩ := hc
  refine ⟨s ∪ s₀, ?_⟩
  rw [Finset.coe_union]
  exact Tree.supports_bind hs hd

/-- The pairs `e ; [ret, f† ∘ t]` and `e ; [ret, g†]`: the rest of a round of `g`, with the loop
of `f` or the loop of `g` after it. -/
private def UnifBase (f : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X))
    (g : Z → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)) (t : Z → X)
    (m b : Tree (thrSigF 𝔸 Fml S).R Y) : Prop :=
  ∃ e : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z), (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) e) ∧
    m = Tree.bind e (Sum.elim Tree.ret fun z => Tree.dagger f (t z)) ∧
    b = Tree.bind e (Sum.elim Tree.ret (Tree.dagger g))

/-- The relation of the coinduction: `UnifBase` up to `~` on the left. -/
private def UnifRel (M : Machine 𝔸 S W) (f : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X))
    (g : Z → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)) (t : Z → X)
    (a b : Tree (thrSigF 𝔸 Fml S).R Y) : Prop :=
  ∃ m, M.Bisim a m ∧ UnifBase f g t m b

/-- A round of the two loops of first segments, at states `t z` and `z`: they agree, with ends
that leave the loop related up to `UnifRel` and ends that go round at states `t z'` and `z'`. -/
private theorem unif_body (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hf : FunSupports (↑s₀ : Set 𝔸) f) (hg : FunSupports (↑s₀ : Set 𝔸) g)
    (ht : FunSupports (↑s₀ : Set 𝔸) t)
    (h : ∀ z, M.Bisim (f (t z)) (Tree.bind (g z) (unifT t)))
    {G : Finset 𝔸} {z : Z} {h₀ : W} (hsG : s₀ ⊆ G) (hz : Supports (↑G : Set 𝔸) z)
    (hh : supp h₀ ⊆ G) :
    M.RelNom (sumRel (fun _ e e' _ => EndBisim (UnifRel M f g t) e e')
        (fun G x z h => x = t z ∧ s₀ ⊆ G ∧ Supports (↑G : Set 𝔸) z ∧ supp h ⊆ G)) G
      (Tree.bind (Tree.cut (f (t z))) (Tree.cutLoop f))
      (Tree.bind (Tree.cut (g z)) (Tree.cutLoop g)) h₀ := by
  have hLf := hf.resume
  have hT := funSupports_unifT (Fml := Fml) (S := S) (Y := Y) ht
  have hsG' := Finset.coe_subset.2 hsG
  have hfz : Supports (↑G : Set 𝔸) (f (t z)) := hf.apply_of hsG (ht.apply_of hsG hz)
  have hgz : Supports (↑G : Set 𝔸) (g z) := hg.apply_of hsG hz
  have hgT : Supports (↑G : Set 𝔸) (Tree.bind (g z) (unifT t)) := by
    have := Tree.supports_bind hgz (hT.mono hsG')
    rwa [Set.union_self] at this
  have hround : Supports (↑G : Set 𝔸) (Tree.bind (Tree.cut (g z)) (Tree.cutLoop g)) := by
    have := Tree.supports_bind (Tree.supports_cut hgz) ((Tree.funSupports_cutLoop hg).mono hsG')
    rwa [Set.union_self] at this
  have A := (h z).unfold.seg G h₀ hfz hgT hh
  have hcT : Supports (↑G : Set 𝔸) (Tree.cut (Tree.bind (g z) (unifT t))) := Tree.supports_cut hgT
  rw [Tree.cut_bind hgz] at A hcT
  -- the round of `f` at `t z`, and the round of `g z ; (id + t)` with the ends of `f` after it
  have B₁ : M.RelNom (sumRel (fun _ e e' _ => EndBisim M.Bisim e e') (fun _ x x' _ => x = x')) G
      (Tree.bind (Tree.cut (f (t z))) (Tree.cutLoop f))
      (Tree.bind (Tree.bind (Tree.cut (g z)) (Tree.cutThen (unifT t))) (Tree.cutLoop f)) h₀ := by
    refine RelNom.bind hE hI hW (Tree.supports_cut hfz) hcT hh
      ((Tree.funSupports_cutLoop hf).mono hsG') ((Tree.funSupports_cutLoop hf).mono hsG') A ?_
    intro E _ D₃ q _ _ _ _ B N e h₃ q₃ B' e' _ _ hee
    rcases hee with ⟨w, rfl, rfl⟩ | ⟨u, u', k₀, v, κ, κ', rfl, rfl, hu, hu', hn⟩
    · cases w with
      | inl y =>
        show M.RelNom _ _ (Tree.ret (Sum.inl (Sum.inl y))) (Tree.ret (Sum.inl (Sum.inl y))) h₃
        exact RelNom.ret fun _ _ => Or.inl ⟨y, rfl, rfl⟩
      | inr x =>
        show M.RelNom _ _ (Tree.ret (Sum.inr x)) (Tree.ret (Sum.inr x)) h₃
        exact RelNom.ret fun _ _ => rfl
    · show M.RelNom _ _
        (Tree.ret (Sum.inl (Sum.inr (Tree.fs 𝔸 (Tree.bind u.1
          (Sum.elim Tree.ret (Tree.dagger f)))))))
        (Tree.ret (Sum.inl (Sum.inr (Tree.fs 𝔸 (Tree.bind u'.1
          (Sum.elim Tree.ret (Tree.dagger f))))))) h₃
      exact RelNom.ret fun _ _ => Or.inr ⟨_, _, k₀, v, _, _, rfl, rfl, Tree.fs_bind_node hLf hu,
        Tree.fs_bind_node hLf hu', fun r => Bisim.bind hE hI hW hLf hLf (hn r) fun w =>
          Bisim.refl ⟨_, hLf.apply w⟩⟩
  -- the round of `g z ; (id + t)` with the ends of `f` after it, and the round of `g` at `z`
  have C₁ : M.RelNom (sumRel (fun _ e e' _ => EndBisim (UnifBase f g t) e e')
        (fun _ x z' _ => x = t z')) G
      (Tree.bind (Tree.bind (Tree.cut (g z)) (Tree.cutThen (unifT t))) (Tree.cutLoop f))
      (Tree.bind (Tree.cut (g z)) (Tree.cutLoop g)) h₀ := by
    rw [Tree.bind_assoc]
    have hK : FunSupports (↑G : Set 𝔸) fun e : Tree.End 𝔸 Fml S (Y ⊕ Z) =>
        Tree.bind (Tree.cutThen (unifT t) e) (Tree.cutLoop f) := by
      have := ((Tree.funSupports_cutThen hT).mono hsG').bind
        ((Tree.funSupports_cutLoop hf).mono hsG')
      rwa [Set.union_self] at this
    refine RelNom.bind (ρ := fun _ e e' _ => e = e') hE hI hW (Tree.supports_cut hgz)
      (Tree.supports_cut hgz) hh hK ((Tree.funSupports_cutLoop hg).mono hsG')
      (RelNom.refl fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) ?_
    intro E _ D₃ q _ _ _ _ B N e h₃ q₃ B' e' ex _ hee
    subst hee
    cases e with
    | inl w =>
      cases w with
      | inl y =>
        show M.RelNom _ _ (Tree.bind (Tree.cut (Tree.ret (Sum.inl y))) (Tree.cutLoop f))
          (Tree.ret (Sum.inl (Sum.inl y))) h₃
        rw [Tree.cut_ret, Tree.ret_bind]
        exact RelNom.ret fun _ _ => Or.inl ⟨y, rfl, rfl⟩
      | inr z' =>
        show M.RelNom _ _ (Tree.bind (Tree.cut (Tree.ret (Sum.inr (t z')))) (Tree.cutLoop f))
          (Tree.ret (Sum.inr z')) h₃
        rw [Tree.cut_ret, Tree.ret_bind]
        exact RelNom.ret fun _ _ => rfl
    | inr t₀ =>
      obtain ⟨k₀, v, κ₀, ht₀⟩ := AExits.cut_end ex rfl ⟨_, hgz⟩ t₀ rfl
      show M.RelNom _ _
        (Tree.bind (Tree.ret (Sum.inr (Tree.fs 𝔸 (Tree.bind t₀.1 (unifT t))))) (Tree.cutLoop f))
        (Tree.ret (Sum.inl (Sum.inr (Tree.fs 𝔸 (Tree.bind t₀.1
          (Sum.elim Tree.ret (Tree.dagger g))))))) h₃
      rw [Tree.ret_bind]
      have e1 := Tree.fs_bind_node hT ht₀
      show M.RelNom _ _
        (Tree.ret (Sum.inl (Sum.inr (Tree.fs 𝔸 (Tree.bind (Tree.fs 𝔸 (Tree.bind t₀.1 (unifT t))).1
          (Sum.elim Tree.ret (Tree.dagger f)))))))
        (Tree.ret (Sum.inl (Sum.inr (Tree.fs 𝔸 (Tree.bind t₀.1
          (Sum.elim Tree.ret (Tree.dagger g))))))) h₃
      exact RelNom.ret fun _ _ => Or.inr ⟨_, _, k₀, v, _, _, rfl, rfl, Tree.fs_bind_node hLf e1,
        Tree.fs_bind_node hg.resume ht₀, fun r => ⟨κ₀ r, Tree.fs_sub_of_fs ht₀ r, bind_unifT _, rfl⟩⟩
  -- the two, end by end
  refine (B₁.trans C₁).mono_exits ?_
  intro E _ D₃ q hD₃ hN hq _ B N w h₃ q₃ B'' w'' _ ex'' hrel
  obtain ⟨G₁, G₂, w', -, r₁, r₂⟩ := hrel
  have kn : AKnown E D₃ (Tree.bind (Tree.cut (g z)) (Tree.cutLoop g)) h₀ q :=
    ⟨hN, hround.mono (Finset.coe_subset.2 hD₃), hh.trans hD₃, hq⟩
  have kn'' := ex''.known hI hW kn
  have hDG : D₃ ⊆ D₃ ∪ N ∪ (B ∪ B'') := Finset.subset_union_left.trans Finset.subset_union_left
  cases w with
  | inl e =>
    cases w' with
    | inl e' =>
      cases w'' with
      | inl e'' => exact EndBisim.comp r₁ r₂
      | inr z'' => exact False.elim r₂
    | inr x' => exact False.elim r₁
  | inr x =>
    cases w' with
    | inl e' => exact False.elim r₁
    | inr x' =>
      cases w'' with
      | inl e'' => exact False.elim r₂
      | inr z'' =>
        have e₁ : x = x' := r₁
        have e₂ : x' = t z'' := r₂
        exact ⟨e₁.trans e₂, hsG.trans (hD₃.trans hDG),
          (supports_of_inr (Tree.supports_ret_iff.1 kn''.tree)).mono
            (Finset.coe_subset.2 ends_sub_right), kn''.part.trans ends_sub_right⟩

/-- The first segments of the two loops, at states `t z` and `z`, agree, with ends related up to
`UnifRel`. -/
private theorem unif_loop (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hf : FunSupports (↑s₀ : Set 𝔸) f) (hg : FunSupports (↑s₀ : Set 𝔸) g)
    (ht : FunSupports (↑s₀ : Set 𝔸) t)
    (h : ∀ z, M.Bisim (f (t z)) (Tree.bind (g z) (unifT t)))
    {G : Finset 𝔸} {z : Z} {h₀ : W} (hsG : s₀ ⊆ G) (hz : Supports (↑G : Set 𝔸) z)
    (hh : supp h₀ ⊆ G) :
    M.RelNom (fun _ e e' _ => EndBisim (UnifRel M f g t) e e') G
      (Tree.cut (Tree.dagger f (t z))) (Tree.cut (Tree.dagger g z)) h₀ := by
  rw [Tree.cut_dagger f (fun x => ⟨_, hf.apply x⟩) (t z),
    Tree.cut_dagger g (fun x => ⟨_, hg.apply x⟩) z]
  refine RelNom.dagger hE hI hW (Tree.funSupports_cutRound hf) (Tree.funSupports_cutRound hg)
    (ι := fun G x z h => x = t z ∧ s₀ ⊆ G ∧ Supports (↑G : Set 𝔸) z ∧ supp h ⊆ G) ?_ ?_
    ⟨rfl, hsG, hz, hh⟩
  · rintro G x z h₁ ⟨rfl, hsG, hz, hh⟩
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset hsG
      (supp_subset (ht.apply_of hsG hz))) (supp_subset hz)) hh
  · rintro G x z h₁ ⟨rfl, hsG, hz, hh⟩
    exact unif_body hE hI hW hf hg ht h hsG hz hh

theorem Bisim.proof_unif (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hf : FunSupports (↑s₀ : Set 𝔸) f) (hg : FunSupports (↑s₀ : Set 𝔸) g)
    (ht : FunSupports (↑s₀ : Set 𝔸) t)
    (h : ∀ z, M.Bisim (f (t z)) (Tree.bind (g z)
      (Sum.elim (fun y => Tree.ret (Sum.inl y)) fun z' => Tree.ret (Sum.inr (t z')))))
    (z : Z) : M.Bisim (Tree.dagger f (t z)) (Tree.dagger g z) := by
  have hLg := hg.resume
  have hLft := funSupports_resume_comp hf ht
  refine Bisim.coind_perm hE hI hW (UnifRel M f g t) ?_
    ⟨_, Bisim.refl ⟨_, hf.dagger.apply (t z)⟩, Tree.ret (Sum.inr z),
      ⟨supp (Sum.inr z : Y ⊕ Z), Tree.supports_ret_iff.2 (supp_supports _)⟩,
      by rw [Tree.ret_bind]; rfl, by rw [Tree.ret_bind]; rfl⟩
  rintro a b ⟨m, ham, e, ⟨se, hse⟩, rfl, rfl⟩
  have hF := ham.unfold
  obtain ⟨sa, hsa⟩ := hF.fs
  refine ⟨hF.fs, fs_bind ⟨se, hse⟩ hLg, fun h₀ => ⟨sa ∪ se ∪ s₀ ∪ supp h₀, ?_⟩⟩
  have ka : sa ⊆ sa ∪ se ∪ s₀ ∪ supp h₀ := fun a ha => by
    simp only [Finset.mem_union]
    tauto
  have ke : se ⊆ sa ∪ se ∪ s₀ ∪ supp h₀ := fun a ha => by
    simp only [Finset.mem_union]
    tauto
  have ks : s₀ ⊆ sa ∪ se ∪ s₀ ∪ supp h₀ := fun a ha => by
    simp only [Finset.mem_union]
    tauto
  have hh : supp h₀ ⊆ sa ∪ se ∪ s₀ ∪ supp h₀ := Finset.subset_union_right
  have ks' := Finset.coe_subset.2 ks
  have heD := hse.mono (Finset.coe_subset.2 ke)
  have hmD : Supports (↑(sa ∪ se ∪ s₀ ∪ supp h₀) : Set 𝔸)
      (Tree.bind e (Sum.elim Tree.ret fun z => Tree.dagger f (t z))) := by
    have := Tree.supports_bind heD (hLft.mono ks')
    rwa [Set.union_self] at this
  have seg₁ := hF.seg _ h₀ (hsa.mono (Finset.coe_subset.2 ka)) hmD hh
  have seg₂ : M.RelNom (fun _ w w' _ => EndBisim (UnifRel M f g t) w w') (sa ∪ se ∪ s₀ ∪ supp h₀)
      (Tree.cut (Tree.bind e (Sum.elim Tree.ret fun z => Tree.dagger f (t z))))
      (Tree.cut (Tree.bind e (Sum.elim Tree.ret (Tree.dagger g)))) h₀ := by
    rw [Tree.cut_bind heD, Tree.cut_bind heD]
    refine RelNom.bind (ρ := fun _ e e' _ => e = e') hE hI hW (Tree.supports_cut heD)
      (Tree.supports_cut heD) hh ((Tree.funSupports_cutThen hLft).mono ks')
      ((Tree.funSupports_cutThen hLg).mono ks')
      (RelNom.refl fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) ?_
    intro E _ D₂ q hD₂ hN hq _ B N e₀ h₁ q₁ B' e₀' ex _ hee
    subst hee
    have kn : AKnown E D₂ (Tree.cut e) h₀ q :=
      ⟨hN, (Tree.supports_cut heD).mono (Finset.coe_subset.2 hD₂), hh.trans hD₂, hq⟩
    have kn' := ex.known hI hW kn
    have hDG : D₂ ⊆ D₂ ∪ N ∪ (B ∪ B') := Finset.subset_union_left.trans Finset.subset_union_left
    cases e₀ with
    | inl w =>
      cases w with
      | inl y =>
        show M.RelNom _ _ (Tree.cut (Tree.ret y)) (Tree.cut (Tree.ret y)) h₁
        rw [Tree.cut_ret]
        exact RelNom.ret fun _ _ => Or.inl ⟨y, rfl, rfl⟩
      | inr z' =>
        show M.RelNom _ _ (Tree.cut (Tree.dagger f (t z'))) (Tree.cut (Tree.dagger g z')) h₁
        exact unif_loop hE hI hW hf hg ht h (ks.trans (hD₂.trans hDG))
          ((supports_of_inr (supports_of_inl (Tree.supports_ret_iff.1 kn'.tree))).mono
            (Finset.coe_subset.2 ends_sub_left)) (kn'.part.trans ends_sub_left)
    | inr t₀ =>
      obtain ⟨k₀, v, κ₀, ht₀⟩ := AExits.cut_end ex rfl ⟨_, heD⟩ t₀ rfl
      exact RelNom.ret fun _ _ => Or.inr ⟨_, _, k₀, v, _, _, rfl, rfl,
        Tree.fs_bind_node hLft ht₀, Tree.fs_bind_node hLg ht₀, fun r =>
          ⟨_, Bisim.refl (fs_bind (Tree.fs_sub_of_fs ht₀ r) hLft), κ₀ r, Tree.fs_sub_of_fs ht₀ r, rfl, rfl⟩⟩
  refine (seg₁.trans seg₂).mono subset_rfl ?_
  rintro G w w'' h' ⟨G₁, G₂, w', -, ra, rb⟩
  exact (ra.comp rb).mono fun a b ⟨m, h1, m', h2, h3⟩ =>
    Or.inl ⟨m', h1.trans hE hI hW h2, h3⟩

theorem Bisim.proof_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {f g : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}
    (hf : FunSupports (↑s₀ : Set 𝔸) f) (hg : FunSupports (↑s₀ : Set 𝔸) g)
    (h : ∀ x, M.Bisim (f x) (g x)) (x : X) : M.Bisim (Tree.dagger f x) (Tree.dagger g x) := by
  refine Bisim.proof_unif (t := id) hE hI hW hf hg (fun _ _ _ => rfl) (fun z => ?_) x
  have e : (Sum.elim (fun y => Tree.ret (Sum.inl y)) fun z' => Tree.ret (Sum.inr (id z')) :
      Y ⊕ X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)) = Tree.ret := by
    funext w
    cases w <;> rfl
  rw [e, Tree.bind_ret]
  exact h z

end Machine

end SSA
