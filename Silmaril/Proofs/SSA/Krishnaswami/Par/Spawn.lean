module

public import Silmaril.SSA.Krishnaswami.Par.Spawn.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Spawn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

attribute [local instance] instNominalPUnit

section Map

variable {U Z V : Type u} [Nominal 𝔸 U] [Nominal 𝔸 Z] [Nominal 𝔸 V]

theorem PUntil.proof_known (hI : M.NoInvent) {D : Finset 𝔸} {t t' : Tree S.R U} {d : Tree S.R Z}
    {w w₁ : W} {B₁ : Finset 𝔸} {z : Z} (h : M.PUntil D t d w B₁ t' z w₁) :
    Known D t d w → Known (D ∪ B₁) t' (Tree.ret z : Tree S.R Z) w₁ := by
  induction h with
  | done D t z w =>
    intro g
    rw [Finset.union_empty]
    exact g
  | left hs _ _ _ ih =>
    intro g
    rw [← Finset.union_assoc]
    exact ih (g.left hI hs)
  | right hs _ _ ih =>
    intro g
    rw [← Finset.union_assoc]
    exact ih (g.right hI hs)

theorem PUntil.proof_map {f : Z → V} (hf : ∀ (π : FinPerm 𝔸) (z : Z), π • f z = f (π • z))
    {D : Finset 𝔸} {t t' : Tree S.R U} {d : Tree S.R Z} {w w₁ : W} {B₁ : Finset 𝔸} {z : Z}
    (h : M.PUntil D t d w B₁ t' z w₁) :
    M.PUntil D t (Tree.bind d fun z => Tree.ret (f z)) w B₁ t' (f z) w₁ := by
  have hfs : ∀ s : Set 𝔸, FunSupports s fun z : Z => (Tree.ret (f z) : Tree S.R V) :=
    fun s π _ z => by rw [Tree.smul_ret, hf]
  induction h with
  | done D t z w =>
    rw [Tree.ret_bind]
    exact PUntil.done D t (f z) w
  | @left D t t₁ t' d w w₁ w' B B' z hs hd hdis _ ih =>
    refine PUntil.left hs (fun v hv => ?_) hdis ih
    rcases Tree.cases d with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at hv
      exact Tree.bot_ne_ret v hv
    · exact hd y rfl
    · rw [Tree.bind_node] at hv
      exact Tree.ret_ne_node v _ _ hv.symm
  | right hs hdis _ ih => exact PUntil.right (hs.bind (hfs _) hdis) hdis ih

theorem PUntil.proof_of_map (hI : M.NoInvent) {f : Z → V} {D : Finset 𝔸} {t t' : Tree S.R U}
    {e : Tree S.R V} {w w₁ : W} {B₁ : Finset 𝔸} {v : V} (h : M.PUntil D t e w B₁ t' v w₁) :
    ∀ d : Tree S.R Z, e = (Tree.bind d fun z => Tree.ret (f z)) → Known D t d w →
      ∃ z, v = f z ∧ M.PUntil D t d w B₁ t' z w₁ := by
  induction h with
  | done D t v w =>
    intro d he g
    rcases Tree.cases d with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at he
      exact (Tree.bot_ne_ret v he.symm).elim
    · rw [Tree.ret_bind] at he
      exact ⟨y, Tree.ret_inj he, PUntil.done D t y w⟩
    · rw [Tree.bind_node] at he
      exact (Tree.ret_ne_node v _ _ he).elim
  | @left D t t₁ t' e w w₁ w' B B' v hs hd hdis _ ih =>
    intro d he g
    obtain ⟨z, rfl, hu⟩ := ih d he (g.left hI hs)
    refine ⟨z, rfl, PUntil.left hs (fun y hy => ?_) hdis hu⟩
    subst hy
    rw [Tree.ret_bind] at he
    exact hd _ he
  | @right D t t' e e₁ w w₁ w' B B' v hs hdis _ ih =>
    intro d he g
    subst he
    rcases Tree.cases d with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at hs
      exact (M.not_step_bot hs).elim
    · rw [Tree.ret_bind] at hs
      exact (M.not_step_ret hs).elim
    · obtain ⟨b, rfl, hs'⟩ := Step.of_bind_node g.s₂ hs hdis
      obtain ⟨z, rfl, hu⟩ := ih (κ b) rfl (g.right hI hs')
      exact ⟨z, rfl, PUntil.right hs' hdis hu⟩

theorem PDivUntil.proof_map {f : Z → V} (hf : ∀ (π : FinPerm 𝔸) (z : Z), π • f z = f (π • z))
    {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w : W} (h : M.PDivUntil D t d w) :
    M.PDivUntil D t (Tree.bind d fun z => Tree.ret (f z)) w := by
  have hfs : ∀ s : Set 𝔸, FunSupports s fun z : Z => (Tree.ret (f z) : Tree S.R V) :=
    fun s π _ z => by rw [Tree.smul_ret, hf]
  refine ⟨fun D t e w => ∃ d : Tree S.R Z, e = (Tree.bind d fun z => Tree.ret (f z)) ∧
    M.PDivUntil D t d w, ⟨d, rfl, h⟩, ?_⟩
  rintro D t e w ⟨d, rfl, h⟩
  obtain ⟨hd, hcase⟩ := h.unfold
  refine ⟨fun v hv => ?_, ?_⟩
  · rcases Tree.cases d with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at hv
      exact Tree.bot_ne_ret v hv
    · exact hd y rfl
    · rw [Tree.bind_node] at hv
      exact Tree.ret_ne_node v _ _ hv.symm
  · rcases hcase with h0 | rfl | ⟨B, t', d', w', hp, hdis, h'⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl (Tree.bot_bind _))
    · cases hp with
      | left hs => exact Or.inr (Or.inr ⟨B, t', _, w', PStep.left hs, hdis, d, rfl, h'⟩)
      | right hs =>
        exact Or.inr (Or.inr ⟨B, t, _, w', PStep.right (hs.bind (hfs _) hdis), hdis, d', rfl, h'⟩)

theorem PDivUntil.proof_of_map (hI : M.NoInvent) {f : Z → V} {D : Finset 𝔸} {t : Tree S.R U}
    {d : Tree S.R Z} {w : W} (h : M.PDivUntil D t (Tree.bind d fun z => Tree.ret (f z)) w)
    (g : Known D t d w) : M.PDivUntil D t d w := by
  refine ⟨fun D t d w => Known D t d w ∧
    M.PDivUntil D t (Tree.bind d fun z => Tree.ret (f z)) w, ⟨g, h⟩, ?_⟩
  rintro D t d w ⟨g, h⟩
  obtain ⟨hd, hcase⟩ := h.unfold
  refine ⟨fun y hy => hd (f y) (by rw [hy, Tree.ret_bind]), ?_⟩
  rcases hcase with h0 | h0 | ⟨B, t', e', w', hp, hdis, h'⟩
  · exact Or.inl h0
  · rcases Tree.cases d with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · rw [Tree.ret_bind] at h0
      exact (Tree.bot_ne_ret _ h0.symm).elim
    · rw [Tree.bind_node] at h0
      exact (Tree.bot_ne_node _ _ h0.symm).elim
  · cases hp with
    | left hs => exact Or.inr (Or.inr ⟨B, t', d, w', PStep.left hs, hdis, g.left hI hs, h'⟩)
    | right hs =>
      rcases Tree.cases d with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
      · rw [Tree.bot_bind] at hs
        exact (M.not_step_bot hs).elim
      · rw [Tree.ret_bind] at hs
        exact (M.not_step_ret hs).elim
      · obtain ⟨b, rfl, hs'⟩ := Step.of_bind_node g.s₂ hs hdis
        exact Or.inr (Or.inr ⟨B, t, κ b, w', PStep.right hs', hdis, g.right hI hs', h'⟩)

theorem PReaches.proof_of_map (hI : M.NoInvent) {f : Z → V} {D : Finset 𝔸} {t e₁ : Tree S.R U}
    {e e₂ : Tree S.R V} {w w' : W} (h : M.PReaches D t e w e₁ e₂ w') :
    ∀ d : Tree S.R Z, e = (Tree.bind d fun z => Tree.ret (f z)) → Known D t d w →
      ∃ d' : Tree S.R Z, e₂ = (Tree.bind d' fun z => Tree.ret (f z)) ∧
        M.PReaches D t d w e₁ d' w' := by
  induction h with
  | refl D c₁ c₂ w => exact fun d he _ => ⟨d, he, PReaches.refl D c₁ d w⟩
  | step hp hdis _ ih =>
    intro d he g
    subst he
    cases hp with
    | left hs =>
      obtain ⟨d', e, hr⟩ := ih d rfl (g.left hI hs)
      exact ⟨d', e, PReaches.step (PStep.left hs) hdis hr⟩
    | right hs =>
      rcases Tree.cases d with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
      · rw [Tree.bot_bind] at hs
        exact (M.not_step_bot hs).elim
      · rw [Tree.ret_bind] at hs
        exact (M.not_step_ret hs).elim
      · obtain ⟨b, rfl, hs'⟩ := Step.of_bind_node g.s₂ hs hdis
        obtain ⟨d', e, hr⟩ := ih (κ b) rfl (g.right hI hs')
        exact ⟨d', e, PReaches.step (PStep.right hs') hdis hr⟩

end Map

theorem Known.proof_map {U Z V : Type u} [Nominal 𝔸 U] [Nominal 𝔸 Z] [Nominal 𝔸 V] {f : Z → V}
    (hf : ∀ (π : FinPerm 𝔸) (z : Z), π • f z = f (π • z)) {D : Finset 𝔸} {t : Tree S.R U}
    {d : Tree S.R Z} {w : W} (g : Known D t d w) :
    Known D t (Tree.bind d fun z => Tree.ret (f z)) w :=
  ⟨g.s₁, by
    have := Tree.supports_bind (t := (∅ : Set 𝔸)) g.s₂
      (d := fun z : Z => (Tree.ret (f z) : Tree S.R V)) (fun π _ z => by rw [Tree.smul_ret, hf])
    rwa [Set.union_empty] at this, g.sw⟩

namespace Sched

variable (𝒮 : M.Sched)

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] in
theorem proof_close_lift (c : Tree S.R X) : close (lift 𝔸 c) = c := by
  unfold close lift
  rw [Tree.bind_assoc]
  have : (fun x : X => Tree.bind (Tree.ret (x, Tree.fs 𝔸 (Tree.ret PUnit.unit)) :
      Tree S.R (X × Th 𝔸 S)) fun p => Tree.bind p.2.1 fun _ => Tree.ret p.1) = Tree.ret := by
    funext x
    rw [Tree.ret_bind]
    show Tree.bind (Tree.fs 𝔸 (Tree.ret PUnit.unit)).1 _ = _
    rw [fs_ret_val, Tree.ret_bind]
  rw [this, Tree.bind_ret]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_fs_val_self (t : Th 𝔸 S) : Tree.fs 𝔸 t.1 = t := by
  obtain ⟨s, hs⟩ := t.2
  exact Subtype.ext (Tree.fs_val hs)

theorem proof_join2_ret_left (t : Tree S.R PUnit.{u + 1}) : 𝒮.join2 (Tree.ret PUnit.unit) t = t := by
  unfold join2
  rw [inter_ret_left, Tree.bind_assoc]
  have : (fun y : PUnit.{u + 1} => Tree.bind
      (Tree.ret (PUnit.unit, y) : Tree S.R (PUnit.{u + 1} × PUnit.{u + 1}))
      fun _ => (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1})) = Tree.ret := by
    funext y
    rw [Tree.ret_bind]
  rw [this, Tree.bind_ret]

theorem proof_join2_ret_right (t : Tree S.R PUnit.{u + 1}) : 𝒮.join2 t (Tree.ret PUnit.unit) = t := by
  unfold join2
  rw [inter_ret_right, Tree.bind_assoc]
  have : (fun x : PUnit.{u + 1} => Tree.bind
      (Tree.ret (x, PUnit.unit) : Tree S.R (PUnit.{u + 1} × PUnit.{u + 1}))
      fun _ => (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1})) = Tree.ret := by
    funext y
    rw [Tree.ret_bind]
  rw [this, Tree.bind_ret]

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem proof_seqS_lift (c : Tree S.R X) (k : X → Tree S.R (Y × Th 𝔸 S)) :
    𝒮.seqS (lift 𝔸 c) k = Tree.bind c k := by
  unfold seqS lift
  rw [Tree.bind_assoc]
  congr 1
  funext x
  rw [Tree.ret_bind]
  show Tree.bind (𝒮.race (Tree.fs 𝔸 (Tree.ret PUnit.unit)).1 (k x)) 𝒮.after = k x
  rw [fs_ret_val, race_ret_left, Tree.bind_assoc]
  have : (fun z : Y × Th 𝔸 S => Tree.bind
      (Tree.ret (z, Tree.fs 𝔸 (Tree.ret PUnit.unit)) : Tree S.R ((Y × Th 𝔸 S) × Th 𝔸 S))
      𝒮.after) = Tree.ret := by
    funext z
    rw [Tree.ret_bind]
    show Tree.ret (z.1, Tree.fs 𝔸 (𝒮.join2 (Tree.fs 𝔸 (Tree.ret PUnit.unit)).1 z.2.1)) =
      Tree.ret z
    rw [fs_ret_val, proof_join2_ret_left, proof_fs_val_self]
  rw [this, Tree.bind_ret]

omit [Nominal 𝔸 X] in
theorem proof_seqS_ret_lift (c : Tree S.R (X × Th 𝔸 S)) :
    𝒮.seqS c (fun x => lift 𝔸 (Tree.ret x)) = c := by
  unfold seqS
  have : (fun p : X × Th 𝔸 S =>
      Tree.bind (𝒮.race p.2.1 (lift 𝔸 (Tree.ret p.1))) 𝒮.after) = Tree.ret := by
    funext p
    unfold lift
    rw [Tree.ret_bind, race_ret, Tree.ret_bind]
    show Tree.ret (p.1, Tree.fs 𝔸 (𝒮.join2 (Tree.fs 𝔸 p.2.1).1
      (Tree.fs 𝔸 (Tree.ret PUnit.unit)).1)) = Tree.ret p
    rw [fs_ret_val, proof_fs_val_self, proof_join2_ret_right, proof_fs_val_self]
  rw [this, Tree.bind_ret]

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem proof_iterS_fix (c : X → Tree S.R ((Y ⊕ X) × Th 𝔸 S)) (p : X × Th 𝔸 S) :
    𝒮.iterS c p = Tree.bind (𝒮.seqS (Tree.ret p) c) fun q =>
      match q.1 with
      | Sum.inl y => Tree.ret (y, q.2)
      | Sum.inr x => 𝒮.iterS c (x, q.2) := by
  unfold iterS
  rw [Tree.dagger_fix, Tree.bind_assoc]
  congr 1
  funext q
  rw [Tree.ret_bind]
  rcases q with ⟨y | x, r⟩ <;> rfl

theorem proof_smul_join2 (π : FinPerm 𝔸) (t₁ t₂ : Tree S.R PUnit.{u + 1}) :
    π • 𝒮.join2 t₁ t₂ = 𝒮.join2 (π • t₁) (π • t₂) := by
  unfold join2
  rw [Tree.smul_bind, 𝒮.smul_inter]
  congr 1
  funext x
  rw [Tree.smul_ret]

theorem proof_smul_rest (π : FinPerm 𝔸) (q : (Y × Th 𝔸 S) × Th 𝔸 S) :
    π • (𝒮.rest q : Tree S.R Y) = 𝒮.rest (π • q) := by
  unfold rest
  rw [Tree.smul_bind, ← FsTree.smul_val, Tree.smul_fs, 𝒮.proof_smul_join2]
  congr 1
  funext x
  rw [Tree.smul_ret]
  rfl

omit [Nominal 𝔸 Y] in
theorem proof_close_spawn_eq {D : Finset 𝔸} {t : Tree S.R PUnit.{u + 1}}
    (hs : Supports (↑D : Set 𝔸) t) (d : Tree S.R Y) :
    close (𝒮.seqS (spawnR 𝔸 t) fun _ => lift 𝔸 d) =
      Tree.bind (𝒮.race t (lift 𝔸 d)) 𝒮.rest := by
  unfold close seqS spawnR
  rw [Tree.ret_bind]
  show Tree.bind (Tree.bind (𝒮.race (Tree.fs 𝔸 t).1 (lift 𝔸 d)) 𝒮.after) _ = _
  rw [Tree.fs_val hs, Tree.bind_assoc]
  congr 1
  funext q
  unfold after
  rw [Tree.ret_bind]
  rfl

omit [Nominal 𝔸 Y] in
theorem proof_rest_eq {D : Finset 𝔸} {t' : Tree S.R PUnit.{u + 1}} (hs : Supports (↑D : Set 𝔸) t')
    (y : Y) :
    𝒮.rest ((y, Tree.fs 𝔸 (Tree.ret PUnit.unit)), Tree.fs 𝔸 t') =
      Tree.bind (𝒮.inter t' (Tree.ret PUnit.unit)) fun _ => (Tree.ret y : Tree S.R Y) := by
  have hj : Supports (↑D : Set 𝔸) (𝒮.join2 t' (Tree.ret PUnit.unit)) := fun π hπ => by
    rw [𝒮.proof_smul_join2, hs π hπ, Tree.smul_ret]
  show Tree.bind (Tree.fs 𝔸 (𝒮.join2 (Tree.fs 𝔸 t').1
    (Tree.fs 𝔸 (Tree.ret PUnit.unit)).1)).1 _ = _
  rw [Tree.fs_val hs, fs_ret_val, Tree.fs_val hj]
  unfold join2
  rw [Tree.bind_assoc]
  congr 1
  funext x
  rw [Tree.ret_bind]

theorem proof_exitsD_close_spawn (hI : M.NoInvent) {D : Finset 𝔸} {t : Tree S.R PUnit.{u + 1}}
    {d : Tree S.R Y} {w w' : W} (g : Known D t d w) {B : Finset 𝔸} {y : Y} :
    M.ExitsD D (close (𝒮.seqS (spawnR 𝔸 t) fun _ => lift 𝔸 d)) w B y w' ↔
      M.PExits D t d w B PUnit.unit y w' := by
  have hf : ∀ (π : FinPerm 𝔸) (z : Y),
      π • ((z, Tree.fs 𝔸 (Tree.ret PUnit.unit)) : Y × Th 𝔸 S) =
        (π • z, Tree.fs 𝔸 (Tree.ret PUnit.unit)) := fun π z => by
    show (π • z, π • Tree.fs 𝔸 (Tree.ret PUnit.unit)) = _
    rw [Tree.smul_fs, Tree.smul_ret]
  have gl : Known D t (lift 𝔸 d : Tree S.R (Y × Th 𝔸 S)) w := g.proof_map hf
  rw [𝒮.proof_close_spawn_eq g.s₁, pExits_iff_until]
  constructor
  · intro h
    obtain ⟨B₁, q, w₁, B₂, hrace, hrest, rfl⟩ :=
      ExitsD.of_bind hI h _ rfl (gl.race 𝒮) g.sw
    obtain ⟨⟨y', r₂⟩, r₁⟩ := q
    obtain ⟨t', rfl, hu⟩ := (𝒮.exitsD_race_iff hI gl).1 hrace
    obtain ⟨z, hz, hu'⟩ := PUntil.proof_of_map hI hu d rfl g
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
    have gk0 := hu'.proof_known hI g
    have gk : Known (D ∪ B₁) t' (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1}) w₁ :=
      ⟨gk0.s₁, fun π _ => Tree.smul_ret π _, gk0.sw⟩
    rw [𝒮.proof_rest_eq gk.s₁] at hrest
    obtain ⟨B₃, v, w₂, B₄, hin, hret, rfl⟩ := ExitsD.of_bind hI hrest _ rfl
      (Known.inter gk 𝒮) gk.sw
    obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.1 hret.exits
    obtain ⟨u, u'⟩ := v
    have hp := (𝒮.exitsD_inter_iff hI gk).1 hin
    exact ⟨B₁, B₃, t', w₁, hu', (hp.of_ret_right _ rfl).2, by rw [Finset.union_empty]⟩
  · rintro ⟨B₁, B₂, t', w₁, hu, he, rfl⟩
    have gk0 := hu.proof_known hI g
    have gk : Known (D ∪ B₁) t' (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1}) w₁ :=
      ⟨gk0.s₁, fun π _ => Tree.smul_ret π _, gk0.sw⟩
    have hrace := (𝒮.exitsD_race_iff hI gl).2 ⟨t', rfl, hu.proof_map hf⟩
    refine hrace.bind (fun π _ q => 𝒮.proof_smul_rest π q) ?_
    rw [𝒮.proof_rest_eq gk.s₁]
    have hy : supp (𝔸 := 𝔸) y ⊆ D ∪ B₁ := supp_subset fun π hπ =>
      Tree.ret_inj (R := S.R) ((Tree.smul_ret π y).symm.trans (gk0.s₂ π hπ))
    have hin := (𝒮.exitsD_inter_iff hI gk).2 (he.pExits_left PUnit.unit)
    have := hin.bind (d := fun _ => (Tree.ret y : Tree S.R Y)) (fun π hπ _ => by
      rw [Tree.smul_ret, smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hy ha))])
      (ExitsD.ret _ y w')
    rwa [Finset.union_empty] at this

theorem proof_divD_close_spawn (hI : M.NoInvent) {D : Finset 𝔸} {t : Tree S.R PUnit.{u + 1}}
    {d : Tree S.R Y} {w : W} (g : Known D t d w) :
    M.DivD D (close (𝒮.seqS (spawnR 𝔸 t) fun _ => lift 𝔸 d)) w ↔ M.PDiv D t d w := by
  have hf : ∀ (π : FinPerm 𝔸) (z : Y),
      π • ((z, Tree.fs 𝔸 (Tree.ret PUnit.unit)) : Y × Th 𝔸 S) =
        (π • z, Tree.fs 𝔸 (Tree.ret PUnit.unit)) := fun π z => by
    show (π • z, π • Tree.fs 𝔸 (Tree.ret PUnit.unit)) = _
    rw [Tree.smul_fs, Tree.smul_ret]
  have gl : Known D t (lift 𝔸 d : Tree S.R (Y × Th 𝔸 S)) w := g.proof_map hf
  have hrs : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (𝒮.rest (Y := Y)) :=
    fun π _ q => 𝒮.proof_smul_rest π q
  rw [𝒮.proof_close_spawn_eq g.s₁, pDiv_iff_until]
  constructor
  · intro h
    rcases DivD.of_bind hI h (gl.race 𝒮) g.sw with h1 | ⟨B₁, q, w₁, hrace, hrest⟩
    · exact Or.inl (((𝒮.divD_race_iff hI gl).1 h1).proof_of_map hI g)
    · obtain ⟨⟨y', r₂⟩, r₁⟩ := q
      obtain ⟨t', rfl, hu⟩ := (𝒮.exitsD_race_iff hI gl).1 hrace
      obtain ⟨z, hz, hu'⟩ := PUntil.proof_of_map hI hu d rfl g
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
      have gk0 := hu'.proof_known hI g
      have gk : Known (D ∪ B₁) t' (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1}) w₁ :=
        ⟨gk0.s₁, fun π _ => Tree.smul_ret π _, gk0.sw⟩
      rw [𝒮.proof_rest_eq gk.s₁] at hrest
      rcases DivD.of_bind hI hrest (Known.inter gk 𝒮) gk.sw with h2 | ⟨B₃, v, w₂, -, hret⟩
      · exact Or.inr ⟨B₁, t', y', w₁, hu', ((𝒮.divD_inter_iff hI gk).1 h2).of_ret_right⟩
      · exact (M.not_diverges_ret hret.diverges).elim
  · rintro (h | ⟨B₁, t', z, w₁, hu, hd⟩)
    · exact DivD.bind_left hrs ((𝒮.divD_race_iff hI gl).2 (h.proof_map hf)) (Finset.empty_subset _)
    · have gk0 := hu.proof_known hI g
      have gk : Known (D ∪ B₁) t' (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1}) w₁ :=
        ⟨gk0.s₁, fun π _ => Tree.smul_ret π _, gk0.sw⟩
      have hrace := (𝒮.exitsD_race_iff hI gl).2 ⟨t', rfl, hu.proof_map hf⟩
      refine DivD.bind_right hrs hrace (Finset.empty_subset _) ?_
      rw [𝒮.proof_rest_eq gk.s₁]
      have hy : supp (𝔸 := 𝔸) z ⊆ D ∪ B₁ := supp_subset fun π hπ =>
        Tree.ret_inj (R := S.R) ((Tree.smul_ret π z).symm.trans (gk0.s₂ π hπ))
      exact DivD.bind_left (sd := D ∪ B₁) (d := fun _ => (Tree.ret z : Tree S.R Y))
        (fun π hπ _ => by
          rw [Tree.smul_ret, smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hy ha))])
        ((𝒮.divD_inter_iff hI gk).2 (hd.pDiv_left _)) subset_rfl

theorem proof_diverges_close_spawn (hE : M.Equivariant) (hI : M.NoInvent) {D : Finset 𝔸}
    {t : Tree S.R PUnit.{u + 1}} {d : Tree S.R Y} {w : W} (g : Known D t d w) :
    M.Diverges (close (𝒮.seqS (spawnR 𝔸 t) fun _ => lift 𝔸 d)) w ↔ M.PDiv D t d w := by
  have hf : ∀ (π : FinPerm 𝔸) (z : Y),
      π • ((z, Tree.fs 𝔸 (Tree.ret PUnit.unit)) : Y × Th 𝔸 S) =
        (π • z, Tree.fs 𝔸 (Tree.ret PUnit.unit)) := fun π z => by
    show (π • z, π • Tree.fs 𝔸 (Tree.ret PUnit.unit)) = _
    rw [Tree.smul_fs, Tree.smul_ret]
  have gl : Known D t (lift 𝔸 d : Tree S.R (Y × Th 𝔸 S)) w := g.proof_map hf
  have hrs : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (𝒮.rest (Y := Y)) :=
    fun π _ q => 𝒮.proof_smul_rest π q
  have hsup : Supports (↑D : Set 𝔸) (close (𝒮.seqS (spawnR 𝔸 t) fun _ => lift 𝔸 d)) := by
    rw [𝒮.proof_close_spawn_eq g.s₁]
    have := Tree.supports_bind (gl.race 𝒮) hrs
    rwa [Finset.coe_empty, Set.union_empty] at this
  exact ⟨fun h => (𝒮.proof_divD_close_spawn hI g).1 (h.divD hE hI hsup D),
    fun h => ((𝒮.proof_divD_close_spawn hI g).2 h).diverges⟩

theorem proof_not_faults_close_spawn (hE : M.Equivariant) (hI : M.NoInvent) {D : Finset 𝔸}
    {t : Tree S.R PUnit.{u + 1}} {d : Tree S.R Y} {w : W} (g : Known D t d w)
    (hsafe : ∀ e₁ e₂ w', M.PReaches D t d w e₁ e₂ w' →
      (∀ a κ, e₁ = Tree.node a κ → M.step a w' ≠ none) ∧
      (∀ a κ, e₂ = Tree.node a κ → M.step a w' ≠ none)) :
    ¬ M.Faults (close (𝒮.seqS (spawnR 𝔸 t) fun _ => lift 𝔸 d)) w := by
  have hf : ∀ (π : FinPerm 𝔸) (z : Y),
      π • ((z, Tree.fs 𝔸 (Tree.ret PUnit.unit)) : Y × Th 𝔸 S) =
        (π • z, Tree.fs 𝔸 (Tree.ret PUnit.unit)) := fun π z => by
    show (π • z, π • Tree.fs 𝔸 (Tree.ret PUnit.unit)) = _
    rw [Tree.smul_fs, Tree.smul_ret]
  have gl : Known D t (lift 𝔸 d : Tree S.R (Y × Th 𝔸 S)) w := g.proof_map hf
  have hP : ∀ (π : FinPerm 𝔸) (a : S.Act) (w : W),
      M.step a w = none → M.step (π • a) (π • w) = none := fun π a w h => hE.fault π a w h
  rw [𝒮.proof_close_spawn_eq g.s₁]
  intro hfa
  rcases Halts.of_bind hE hP (gl.race 𝒮) ((faults_iff_halts M _ _).1 hfa) D with
    h1 | ⟨B₀, q₀, w₀, hex, -, h2⟩
  · refine 𝒮.not_faults_race hE hI gl (fun e₁ e₂ w' hr _ => ?_) h1
    obtain ⟨d', rfl, hr'⟩ := hr.proof_of_map hI d rfl g
    refine ⟨(hsafe _ _ _ hr').1, fun a κ e => ?_⟩
    rcases Tree.cases d' with rfl | ⟨y, rfl⟩ | ⟨a', κ', rfl⟩
    · rw [Tree.bot_bind] at e
      exact (Tree.bot_ne_node _ _ e).elim
    · rw [Tree.ret_bind] at e
      exact (Tree.ret_ne_node _ _ _ e).elim
    · rw [Tree.bind_node] at e
      obtain rfl := Tree.node_act_inj e
      exact (hsafe _ _ _ hr').2 a' κ' rfl
  · obtain ⟨B₁, q, w₁, hrace, heq⟩ := hex.exitsD hE D
    have hrs : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (𝒮.rest (Y := Y)) :=
      fun π _ q => 𝒮.proof_smul_rest π q
    have h2' := Halts.transport hE hP hrs heq (Finset.disjoint_empty_right _)
      (Finset.disjoint_empty_right _) h2
    obtain ⟨⟨y', r₂⟩, r₁⟩ := q
    obtain ⟨t', rfl, hu⟩ := (𝒮.exitsD_race_iff hI gl).1 hrace
    obtain ⟨z, hz, hu'⟩ := PUntil.proof_of_map hI hu d rfl g
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
    have gk0 := hu'.proof_known hI g
    have gk : Known (D ∪ B₁) t' (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1}) w₁ :=
      ⟨gk0.s₁, fun π _ => Tree.smul_ret π _, gk0.sw⟩
    rw [𝒮.proof_rest_eq gk.s₁] at h2'
    rcases Halts.of_bind hE hP (Known.inter gk 𝒮) h2' ∅ with h3 | ⟨_, v, w₂, -, -, h4⟩
    · refine 𝒮.not_faults_inter hE hI gk (fun e₁ e₂ w' hr => ?_) h3
      obtain ⟨rfl, hr'⟩ := hr.ret_right PUnit.unit rfl y'
      exact ⟨(hsafe _ _ _ (hu'.pReaches hr')).1, fun a κ e => (Tree.ret_ne_node _ _ _ e).elim⟩
    · exact M.not_faults_ret h4

end Sched

end Machine

end SSA
