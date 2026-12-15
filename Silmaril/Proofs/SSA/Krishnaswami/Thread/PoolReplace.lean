module

public import Silmaril.SSA.Krishnaswami.Thread.PoolReplace.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolReplace.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem proof_replace_start {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p g : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) (hfit : Fits sem σ g) :
    ∃ g₁, BigJoin ((((σ.dropThr t).dropTok t).withTbl Tbl.nil).part g)
        (((σ.dropThr t).dropTok t).withTbl Tbl.nil).slots g₁ ∧
      Fits sem (Cfg.one σ.toTbl t c p (σ.tok.val t)) g₁ ∧
      ∀ c', Split (σ.setThr t c' p) (Cfg.one σ.toTbl t c' p (σ.tok.val t))
          (((σ.dropThr t).dropTok t).withTbl Tbl.nil) ∧
        Fits sem (σ.setThr t c' p) g := by
  obtain ⟨z, hF⟩ := hfit
  have hsp := Split.start ht fun hm =>
    Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some ht) hm
  obtain ⟨g₁, hside⟩ := hsp.side_exists hF.prod
  have hF₁ := hsp.fitsAt_left hside hF
  refine ⟨g₁, hside, ⟨z, hF₁⟩, fun c' => ?_⟩
  have hsp' : Split (σ.setThr t c' p) (Cfg.one σ.toTbl t c' p (σ.tok.val t))
      (((σ.dropThr t).dropTok t).withTbl Tbl.nil) := by
    have h := Split.start (σ := σ.setThr t c' p) (t := t) (c := c') (p := p)
      (FMap.val_insert_self _ _ _) fun hm =>
        Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some ht) hm
    have e : (σ.setThr t c' p).dropThr t = σ.dropThr t := by
      simp [Cfg.setThr, Cfg.dropThr, fmap_erase_insert_self]
    rw [e] at h
    exact h
  refine ⟨hsp', z, hsp'.fitsAt_of_left hside ?_ (fitsAt_one_iff.1 hF₁)⟩
  have e : (σ.setThr t c' p).pool.dom = σ.pool.dom := by
    simp [Cfg.setThr, FMap.dom_insert, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some ht)]
  rw [e]
  exact hF.out

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

section Beside

variable {E : Env 𝔸 W Fml X} {F : E.Q → Prop}
  {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}

omit [Nominal 𝔸 X] in
theorem proof_reach_beside_iff :
    (sys M sem (E.beside M sem F)).Reach v v' ↔ (W3 M sem E).joined.Reach v v' := by
  rw [sys_beside]
  exact Sys3.reach_apart_iff

omit [Nominal 𝔸 X] in
theorem proof_div_beside_iff :
    (sys M sem (E.beside M sem F)).Div v ↔ ((W3 M sem E).apart fun v => F v.2.2.2.2).Div v := by
  rw [sys_beside]
  exact Iff.rfl

omit [Nominal 𝔸 X] in
theorem proof_inf_beside_iff :
    (sys M sem (E.beside M sem F)).Inf v ↔ ((W3 M sem E).apart fun v => F v.2.2.2.2).Inf v := by
  rw [sys_beside]
  exact Iff.rfl

omit [Nominal 𝔸 X] in
theorem proof_w3_keep (F : E.Q → Prop)
    (s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q))
    (hs : F s.2.2.2.2) (h : (W3 M sem E).a s s' ∨ (W3 M sem E).b s s') : F s'.2.2.2.2 := by
  rcases h with ha | hb
  · have ha' : EStep M sem (fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1) s s' := ha
    cases ha' with
    | mk _ _ _ => exact hs
  · have hb' : EMove sem (fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1) (BsThr M sem E)
        s s' := hb
    cases hb' with
    | mk _ hm _ _ _ =>
      cases hm with
      | mk _ _ => exact hs

omit [Nominal 𝔸 X] in
theorem proof_w3_move {acc : Bool}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (h : (W3 M sem E).m s acc s') : ∃ B N l, E.move s.2.2.2.2 B N l acc s'.2.2.2.2 := by
  have h' : EMove sem (fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
      (fun x B N l x' => BsEnv sem E x B N l acc x') s s' := h
  cases h' with
  | mk _ hm _ _ _ =>
    cases hm with
    | env hmE _ _ _ => exact ⟨_, _, _, hmE⟩
    | take hmE _ _ _ => exact ⟨_, _, _, hmE⟩

end Beside

section Core

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D s : Finset 𝔸} {t : 𝔸}
  {T : Tbl 𝔸 W Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q} {u u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {o : Option Fml}

theorem proof_replace_reach (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hN : E.Named D) (htD : t ∈ D)
    (hT : Supports (↑D : Set 𝔸) T) (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) x)
    (ho : ∀ Q, o = some Q → supp Q ⊆ D)
    (hSp : StopOk sem Sp o) (hJ : JRel sem E u (D, Cfg.one T t c p o, x))
    (hD : u.1 = D)
    (hG : Good M sem u.1 u.2.1 (E.part u.2.2)) (hJ₂ : JRel sem E u₂ (D, Cfg.one T t c' p o, x))
    (hfit : Fits sem (Cfg.one T t c p o) x.2.1) {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach u u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ u₂'.2.2 = u'.2.2 := by
  obtain ⟨v', hr₁, hJ', -, -⟩ := (split_sim hW).reach
    (R := fun u v => JRel sem E u v ∧ u.1 = v.1 ∧ Good M sem u.1 u.2.1 (E.part u.2.2))
    ⟨hJ, hD, hG⟩ hr
  obtain ⟨D₁, σ₁', x'⟩ := v'
  have hc : Covers M sem (E.beside M sem fun _ => False) D (Cfg.one T t c p o) x x' :=
    ⟨D₁, σ₁', proof_reach_beside_iff.2 hr₁⟩
  obtain ⟨D₂, σ₁'', hr₂⟩ := h.covers (E.beside M sem fun _ => False) D x t T o hsD
    ⟨hN.beside hW hM hE hI hsem fun _ _ _ h => h, htD, hT, hp, ho, hx⟩ hSp hfit x' hc
  obtain ⟨u₂', hr₃, hJ₃⟩ := (merge_sim hW hM).reach (R := fun v u => JRel sem E u v) hJ₂
    (proof_reach_beside_iff.1 hr₂)
  refine ⟨u₂', hr₃, ?_⟩
  cases hJ'
  cases hJ₃
  rfl

theorem proof_replace_ends (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hN : E.Named D) (htD : t ∈ D)
    (hT : Supports (↑D : Set 𝔸) T) (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) x)
    (ho : ∀ Q, o = some Q → supp Q ⊆ D)
    (hSp : StopOk sem Sp o) (hJ : JRel sem E u (D, Cfg.one T t c p o, x))
    (hD : u.1 = D)
    (hG : Good M sem u.1 u.2.1 (E.part u.2.2)) (hJ₂ : JRel sem E u₂ (D, Cfg.one T t c' p o, x))
    (hfit : Fits sem (Cfg.one T t c p o) x.2.1) {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml X} {q' : E.Q}
    (hr : (sys M sem E).Reach u (D', σ', q')) (he : σ'.pool.dom = ∅) :
    ∃ D'', (sys M sem E).Reach u₂ (D'', σ', q') := by
  obtain ⟨v', hr₁, hJ', -, -⟩ := (split_sim hW).reach
    (R := fun u v => JRel sem E u v ∧ u.1 = v.1 ∧ Good M sem u.1 u.2.1 (E.part u.2.2))
    ⟨hJ, hD, hG⟩ hr
  cases hJ' with
  | @mk _ D₁ _ σ₁' σ₂' g₁' _ hsp' hside' hfit' hsub' hids' =>
    have he₁ : σ₁'.pool.dom = ∅ := Finset.subset_empty.1 (he ▸ hsp'.pool_sub_left)
    have hends : Ends M sem (E.beside M sem fun _ => False) D (Cfg.one T t c p o) x σ₁'
        (σ₂', g₁', q') := ⟨he₁, D₁, proof_reach_beside_iff.2 hr₁⟩
    obtain ⟨-, D₂, hr₂⟩ := h.ends (E.beside M sem fun _ => False) D x t T o hsD
      ⟨hN.beside hW hM hE hI hsem fun _ _ _ h => h, htD, hT, hp, ho, hx⟩ hSp hfit _ _ hends
    obtain ⟨u₂', hr₃, hJ₃⟩ := (merge_sim hW hM).reach (R := fun v u => JRel sem E u v) hJ₂
      (proof_reach_beside_iff.1 hr₂)
    cases hJ₃ with
    | @mk D₃ _ σ'' _ _ _ _ hsp'' _ _ _ _ =>
      obtain rfl := hsp''.func hsp'
      exact ⟨D₃, hr₃⟩

theorem proof_replace_infs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hN : E.Named D) (htD : t ∈ D)
    (hT : Supports (↑D : Set 𝔸) T) (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) x)
    (ho : ∀ Q, o = some Q → supp Q ⊆ D)
    (hSp : StopOk sem Sp o) (hJ : JRel sem E u (D, Cfg.one T t c p o, x))
    (hD : u.1 = D)
    (hG : Good M sem u.1 u.2.1 (E.part u.2.2)) (hJ₂ : JRel sem E u₂ (D, Cfg.one T t c' p o, x))
    (hfit : Fits sem (Cfg.one T t c p o) x.2.1) (hi : (sys M sem E).Inf u) :
    (sys M sem E).Inf u₂ := by
  have h₁ : (W3 M sem E).joined.Inf (D, Cfg.one T t c p o, x) := (split_sim hW).inf
    (R := fun u v => JRel sem E u v ∧ u.1 = v.1 ∧ Good M sem u.1 u.2.1 (E.part u.2.2))
    ⟨hJ, hD, hG⟩ hi
  have h₂ : Infs M sem (E.beside M sem fun _ => False) D (Cfg.one T t c p o) x :=
    proof_inf_beside_iff.2 (Sys3.inf_apart_false_iff.2 h₁)
  have h₃ := proof_inf_beside_iff.1 (h.infs (E.beside M sem fun _ => False) D x t T o hsD
    ⟨hN.beside hW hM hE hI hsem fun _ _ _ h => h, htD, hT, hp, ho, hx⟩ hSp hfit h₂)
  exact (merge_sim hW hM).inf (R := fun v u => JRel sem E u v) hJ₂
    (Sys3.inf_apart_false_iff.1 h₃)

theorem proof_replace_div (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hN : E.Named D) (htD : t ∈ D)
    (hT : Supports (↑D : Set 𝔸) T) (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) x)
    (ho : ∀ Q, o = some Q → supp Q ⊆ D)
    (hSp : StopOk sem Sp o) (hJ : JRel sem E u (D, Cfg.one T t c p o, x))
    (hD : u.1 = D)
    (hG : Good M sem u.1 u.2.1 (E.part u.2.2)) (hJ₂ : JRel sem E u₂ (D, Cfg.one T t c' p o, x))
    (hfit : Fits sem (Cfg.one T t c p o) x.2.1) (F : E.Q → Prop)
    (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u') (hFu : F u'.2.2)
    (hd : (sys M sem E).Div u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ F u₂'.2.2 ∧ (sys M sem E).Div u₂' := by
  obtain ⟨v', hr₁, hJ', hD', hG'⟩ := (split_sim hW).reach
    (R := fun u v => JRel sem E u v ∧ u.1 = v.1 ∧ Good M sem u.1 u.2.1 (E.part u.2.2))
    ⟨hJ, hD, hG⟩ hr
  have hd₁ : (W3 M sem E).joined.Div v' := (split_sim hW).div
    (R := fun u v => JRel sem E u v ∧ u.1 = v.1 ∧ Good M sem u.1 u.2.1 (E.part u.2.2))
    ⟨hJ', hD', hG'⟩ hd
  have hFv' : F v'.2.2.2.2 := by
    cases hJ'
    exact hFu
  have hkeep := proof_w3_keep (M := M) (sem := sem) F
  have hkeepS : ∀ s s', (W3 M sem E).joined.SReach s s' → F s.2.2.2.2 → F s'.2.2.2.2 := by
    intro s s' hs hF
    induction hs with
    | refl => exact hF
    | tail _ ht ih => exact hkeep _ _ ih ht
  have hnomark : ∀ s s', ¬ (W3 M sem E).m s true s' := fun s s' hm => by
    obtain ⟨B, N, l, hmE⟩ := proof_w3_move hm
    exact hmk _ _ _ _ _ hmE
  have hstuck' : ∀ s acc s', F s.2.2.2.2 → ¬ (W3 M sem E).m s acc s' := fun s acc s' hF hm => by
    obtain ⟨B, N, l, hmE⟩ := proof_w3_move hm
    exact hstuck _ hF _ _ _ _ _ hmE
  rcases Sys3.div_cases (fun v => F v.2.2.2.2) hd₁ with ⟨s', hs, hdiv⟩ | ⟨s', hs, hbot⟩ | hinf
  · -- the pool of `t` diverges
    have hFs := hkeepS _ _ hs hFv'
    obtain ⟨D₁, σ₁', x'⟩ := s'
    have hda : DivAt M sem (E.beside M sem F) D (Cfg.one T t c p o) x x' :=
      ⟨D₁, σ₁', proof_reach_beside_iff.2 (hr₁.trans hs.reach), proof_div_beside_iff.2 hdiv⟩
    obtain ⟨D₂, σ₁'', hr₂, hd₂⟩ := h.divAt (E.beside M sem F) D x t T o hsD
      ⟨hN.beside hW hM hE hI hsem hFπ, htD, hT, hp, ho, hx⟩ hSp hfit x' hda
    obtain ⟨u₂', hr₃, hJ₃⟩ := (merge_sim hW hM).reach (R := fun v u => JRel sem E u v) hJ₂
      (proof_reach_beside_iff.1 hr₂)
    refine ⟨u₂', hr₃, ?_, (merge_sim hW hM).div (R := fun v u => JRel sem E u v) hJ₃
      (Sys3.div_joined_of_apart (proof_div_beside_iff.1 hd₂))⟩
    cases hJ₃
    exact hFs
  · -- a thread beside it is at `⊥`
    have hFs := hkeepS _ _ hs hFv'
    obtain ⟨D₁, σ₁', x'⟩ := s'
    have hc : Covers M sem (E.beside M sem F) D (Cfg.one T t c p o) x x' :=
      ⟨D₁, σ₁', proof_reach_beside_iff.2 (hr₁.trans hs.reach)⟩
    obtain ⟨D₂, σ₁'', hr₂⟩ := h.covers (E.beside M sem F) D x t T o hsD
      ⟨hN.beside hW hM hE hI hsem hFπ, htD, hT, hp, ho, hx⟩ hSp hfit x' hc
    obtain ⟨u₂', hr₃, hJ₃⟩ := (merge_sim hW hM).reach (R := fun v u => JRel sem E u v) hJ₂
      (proof_reach_beside_iff.1 hr₂)
    refine ⟨u₂', hr₃, ?_, Sys.Div.of_bot ?_⟩
    · cases hJ₃
      exact hFs
    · cases hJ₃ with
      | mk hsp _ _ _ _ => exact hsp.atBot_iff.2 (Or.inr hbot)
  · -- the threads beside it step for ever
    have hi : ((W3 M sem E).apart fun v => F v.2.2.2.2).Inf v' :=
      Sys3.inf_apart_of_infB hkeep hFv' hinf
    have hi₀ : Infs M sem (E.beside M sem F) D (Cfg.one T t c p o) x :=
      proof_inf_beside_iff.2 (Sys.Inf.of_reach (Sys3.reach_apart_iff.2 hr₁) hi)
    have hi₂ := proof_inf_beside_iff.1 (h.infs (E.beside M sem F) D x t T o hsD
      ⟨hN.beside hW hM hE hI hsem hFπ, htD, hT, hp, ho, hx⟩ hSp hfit hi₀)
    obtain ⟨s₁, hr₂, hFs₁, hi₃⟩ := Sys3.inf_apart_reach hnomark hi₂
    have hd₃ : (W3 M sem E).joined.Div s₁ := Sys3.div_of_inf_apart hkeep hstuck' hFs₁ hi₃
    obtain ⟨u₂', hr₃, hJ₃⟩ := (merge_sim hW hM).reach (R := fun v u => JRel sem E u v) hJ₂ hr₂
    refine ⟨u₂', hr₃, ?_, (merge_sim hW hM).div (R := fun v u => JRel sem E u v) hJ₃ hd₃⟩
    cases hJ₃
    exact hFs₁

end Core

section Halt

variable {E : Env 𝔸 W Fml X}

theorem Env.Named.proof_halt [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {H : E.Q → Prop}
    (hN : E.Named G) (hH : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, H q → H (π • q)) :
    (E.halt H).Named G where
  part π hπ x := hN.part π hπ x.1
  move π hπ x B N l acc x' hm := by
    obtain ⟨h1, h2, ⟨acc₀, h3⟩, h4⟩ := hm
    exact ⟨h1, h2, ⟨acc₀, hN.move π hπ _ _ _ _ _ _ h3⟩, fun e => hH π hπ _ (h4 e)⟩
  known x B N l acc x' hm := by
    obtain ⟨-, -, ⟨acc₀, h3⟩, -⟩ := hm
    exact hN.known _ _ _ _ _ _ h3
  made s x B N l acc x' hGs hx hm := by
    obtain ⟨-, -, ⟨acc₀, h3⟩, -⟩ := hm
    obtain ⟨h1, h2⟩ := hN.made s x.1 B N l acc₀ x'.1 hGs
      (fun π hπ => congrArg Prod.fst (hx π hπ)) h3
    exact ⟨fun π hπ => Prod.ext (h1 π hπ) rfl, h2⟩
  fresh x B N l acc x' hm := by
    obtain ⟨-, -, ⟨acc₀, h3⟩, -⟩ := hm
    exact hN.fresh _ _ _ _ _ _ h3

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_halt_reach {H : E.Q → Prop} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach u u') (hq : H u'.2.2) :
    ∃ b, (b = true → H u.2.2) ∧
      (sys M sem (E.halt H)).Reach (u.1, u.2.1, (u.2.2, b)) (u'.1, u'.2.1, (u'.2.2, true)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨true, fun _ => hq, Sys.Reach.refl _⟩
  | head h₁ _ ih =>
    obtain ⟨b₁, hb₁, hr⟩ := ih
    rcases h₁ with hs | ⟨acc, hm⟩
    · cases hs with
      | @mk D σ σ' q s B N z hF hs hd =>
        exact ⟨b₁, hb₁, Sys.Reach.trans
          (Sys.Reach.step (S := sys M sem (E.halt H))
            (EStep.mk (part := (E.halt H).part) (q := (q, b₁)) hF hs hd)) hr⟩
    · cases hm with
      | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
        exact ⟨false, (fun e => Bool.noConfusion e), Sys.Reach.trans
          (Sys.Reach.move (S := sys M sem (E.halt H)) (b := false)
            (EMove.mk (part := (E.halt H).part) (q := (q, false)) (q' := (q', b₁)) hF
              ⟨rfl, rfl, ⟨acc, hmE⟩, hb₁⟩ hmv hfit hd)) hr⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_halt_div {H : E.Q → Prop} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (b : Bool)
    (h : (sys M sem E).Div u) : (sys M sem (E.halt H)).Div (u.1, u.2.1, (u.2.2, b)) := by
  refine Sys.div_of (U := sys M sem E) (V := sys M sem (E.halt H))
    (R := fun u v => v = (u.1, u.2.1, (u.2.2, b))) ?_ ?_ rfl h
  · rintro u _ u' rfl hs
    cases hs with
    | @mk D σ σ' q s B N z hF hs hd =>
      exact ⟨_, EStep.mk (part := (E.halt H).part) (q := (q, b)) hF hs hd, rfl⟩
  · rintro u _ rfl hb
    exact hb

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_halt_sim (H : E.Q → Prop) :
    Sys.Sim (sys M sem (E.halt H)) (sys M sem E) (fun v u => u = (v.1, v.2.1, v.2.2.1)) where
  step := by
    rintro v _ v' rfl hs
    cases hs with
    | @mk D σ σ' q s B N z hF hs hd => exact ⟨_, EStep.mk hF hs hd, rfl⟩
  move := by
    rintro v _ acc v' rfl hm
    cases hm with
    | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
      obtain ⟨-, rfl, ⟨acc₀, hmE'⟩, -⟩ := hmE
      exact ⟨acc₀, _, EMove.mk hF hmE' hmv hfit hd, (fun e => Bool.noConfusion e), rfl⟩
  bot := by
    rintro v _ rfl hb
    exact hb

end Halt

section Replace

variable {E : Env 𝔸 W Fml X} {D s : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

theorem Good.proof_setThr {g : Part 𝔸 W Fml} (hG : Good M sem D σ g) (ht : σ.pool.val t = some (c, p))
    (hc' : M.SafeD sem (fun _ => Set.univ) Sp s c' p) (hsD : s ⊆ D)
    (hSp : StopOk sem Sp (σ.tok.val t)) : Good M sem D (σ.setThr t c' p) g := by
  obtain ⟨g₁, -, -, hrest⟩ := proof_replace_start ht hG.fits
  refine ⟨(hrest c').2, fun s c₁ p₁ hs => ?_⟩
  by_cases hst : s = t
  · subst hst
    rw [show (σ.setThr s c' p).pool.val s = some (c', p) from FMap.val_insert_self _ _ _] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact hc'.weaken hsD (fun _ _ _ => Set.Subset.rfl)
      (fun D₁ _ _ _ hq => StopOk.stopPost (σ := σ.setThr s c' p) hSp D₁ hq)
  · rw [show (σ.setThr t c' p).pool.val s = σ.pool.val s from
      FMap.val_insert_of_ne _ hst _] at hs
    exact hG.safe s c₁ p₁ hs

variable [MulAction (FinPerm 𝔸) E.Q]

theorem Known.proof_setThr {q : E.Q} (hK : Known E D σ q) (ht : σ.pool.val t = some (c, p))
    (hc' : Supports (↑D : Set 𝔸) c') : Known E D (σ.setThr t c' p) q := by
  obtain ⟨htD, -, hp⟩ := Cfg.supports_thr hK.pool ht
  exact ⟨hK.env, Cfg.supports_setThr hK.pool (Finset.mem_coe.2 htD) hc' (supports_iff_supp.2 hp),
    hK.state⟩

theorem LeS.proof_replace (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : LeS M sem Sp s c c' p) (hsD : s ⊆ D) (ht : σ.pool.val t = some (c, p)) {q : E.Q}
    (hK : Known E D σ q) (hG : Good M sem D σ (E.part q)) (hSp : StopOk sem Sp (σ.tok.val t)) :
    (∀ σ' q', Ends M sem E D σ q σ' q' → Ends M sem E D (σ.setThr t c' p) q σ' q') ∧
    (∀ q', Covers M sem E D σ q q' → Covers M sem E D (σ.setThr t c' p) q q') ∧
    (∀ q', DivAt M sem E D σ q q' → DivAt M sem E D (σ.setThr t c' p) q q') ∧
    (Infs M sem E D σ q → Infs M sem E D (σ.setThr t c' p) q) := by
  obtain ⟨g₁, hside, hfit₁, hrest⟩ := proof_replace_start ht hG.fits
  have hids : σ.pool.dom ∪ σ.out.dom ⊆ D := Cfg.ids_subset hK.pool
  obtain ⟨htD, -, hp⟩ := Cfg.supports_thr hK.pool ht
  have hT : Supports (↑D : Set 𝔸) σ.toTbl := Cfg.supports_tbl hK.pool
  have hσ₂ : Supports (↑D : Set 𝔸) (((σ.dropThr t).dropTok t).withTbl Tbl.nil) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr hK.pool (Finset.mem_coe.2 htD)) (Finset.mem_coe.2 htD))
      Tbl.supports_nil
  have ho : ∀ Q, σ.tok.val t = some Q → supp Q ⊆ D := fun Q hQ =>
    (Cfg.supports_tok hK.pool hQ).2
  have hg₁ : Supports (↑D : Set 𝔸) g₁ := Cfg.supports_prod hσ₂
    (supports_iff_supp.2 (hK.env.supp_part (Finset.Subset.refl _) hK.state)) hside
  have hx : Supports (↑D : Set 𝔸) (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q) :=
    supports_pair hσ₂ (supports_pair hg₁ hK.state)
  have hids' : (((σ.dropThr t).dropTok t).withTbl Tbl.nil).pool.dom ∪ (((σ.dropThr t).dropTok t).withTbl Tbl.nil).out.dom
      ⊆ D := Cfg.ids_subset hσ₂
  have hto : t ∉ σ.out.dom := by
    obtain ⟨z, hF⟩ := hG.fits
    exact fun hm => Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some ht) hm
  have hJ : JRel sem E (D, σ, q)
      (D, Cfg.one σ.toTbl t c p (σ.tok.val t), (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)) :=
    JRel.mk (Split.start ht hto) hside hG.fits (Finset.Subset.refl _) hids'
  have hJ₂ : JRel sem E (D, σ.setThr t c' p, q)
      (D, Cfg.one σ.toTbl t c' p (σ.tok.val t), (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)) :=
    JRel.mk (hrest c').1 hside (hrest c').2 (Finset.Subset.refl _) hids'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro σ' q' ⟨he, D', hr⟩
    obtain ⟨D'', hr'⟩ := proof_replace_ends hW hM hE hI hsem h.shows hsD hK.env htD hT hp hx ho hSp hJ rfl
      hG hJ₂ hfit₁ hr he
    exact ⟨he, D'', hr'⟩
  · rintro q' ⟨D', σ', hr⟩
    obtain ⟨⟨D'', σ'', q''⟩, hr', rfl⟩ := proof_replace_reach hW hM hE hI hsem h.shows hsD hK.env htD hT
      hp hx ho hSp hJ rfl hG hJ₂ hfit₁ hr
    exact ⟨D'', σ'', hr'⟩
  · rintro q' ⟨D', σ', hr, hd⟩
    -- beside `E`, which may halt at `q'`, renamed
    let H : E.Q → Prop := fun q₁ => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ q₁ = π • q'
    have hH : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q₁, H q₁ → H (π • q₁) := by
      rintro π hπ _ ⟨ρ, hρ, rfl⟩
      exact ⟨π * ρ, fun a ha => by
        rw [FinPerm.mul_apply, hρ a ha, hπ a ha], (mul_smul π ρ q').symm⟩
    have hHq' : H q' := ⟨1, fun _ _ => rfl, (one_smul _ q').symm⟩
    obtain ⟨b, hb, hr₀⟩ := proof_halt_reach (H := H) hr hHq'
    have hd₀ : (sys M sem (E.halt H)).Div (D', σ', (q', true)) := proof_halt_div true hd
    have hJh : JRel sem (E.halt H) (D, σ, (q, b))
        (D, Cfg.one σ.toTbl t c p (σ.tok.val t), (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, (q, b))) :=
      JRel.mk (E := E.halt H) (q := (q, b)) (Split.start ht hto) hside hG.fits
        (Finset.Subset.refl _) hids'
    have hJh₂ : JRel sem (E.halt H) (D, σ.setThr t c' p, (q, b))
        (D, Cfg.one σ.toTbl t c' p (σ.tok.val t), (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, (q, b))) :=
      JRel.mk (E := E.halt H) (q := (q, b)) (hrest c').1 hside (hrest c').2
        (Finset.Subset.refl _) hids'
    have hqb : Supports (X := (E.halt H).Q) (↑D : Set 𝔸) (q, b) := fun π hπ =>
      Prod.ext (hK.state π hπ) rfl
    have hxh : Supports (↑D : Set 𝔸)
        ((((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, (q, b)) :
          Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × (E.halt H).Q) :=
      supports_pair hσ₂ (supports_pair hg₁ hqb)
    obtain ⟨⟨D'', σ'', q''⟩, hr', hF', hd'⟩ := proof_replace_div (E := E.halt H) hW hM hE hI hsem h.shows
      hsD (hK.env.proof_halt hH) htD hT hp hxh ho hSp hJh rfl hG hJh₂ hfit₁
      (fun x => x.2 = true ∧ H x.1)
      (fun π hπ x hx => ⟨hx.1, hH π hπ _ hx.2⟩)
      (fun _ _ _ _ _ hm => Bool.noConfusion hm.2.1)
      (fun x hx _ _ _ _ _ hm => Bool.noConfusion (hx.1.symm.trans hm.1))
      hr₀ ⟨rfl, hHq'⟩ hd₀
    obtain ⟨q₁, b₁⟩ := q''
    obtain ⟨rfl, π, hπ, rfl⟩ : b₁ = true ∧ H q₁ := hF'
    obtain ⟨_, hr'', rfl⟩ := (proof_halt_sim H).reach
      (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hr'
    exact DivAt.rename hE hsem
      (hK.proof_setThr ht (h.safe'.supports.mono (Finset.coe_subset.2 hsD))) hπ
      ⟨D'', σ'', hr'', (proof_halt_sim H).div (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hd'⟩
  · exact proof_replace_infs hW hM hE hI hsem h.shows hsD hK.env htD hT hp hx ho hSp hJ rfl hG hJ₂ hfit₁

theorem EquivS.proof_replace (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : EquivS M sem Sp s c c' p) (hsD : s ⊆ D)
    (ht : σ.pool.val t = some (c, p)) {q : E.Q} (hK : Known E D σ q)
    (hG : Good M sem D σ (E.part q)) (hSp : StopOk sem Sp (σ.tok.val t)) :
    (∀ σ' q', Ends M sem E D σ q σ' q' ↔ Ends M sem E D (σ.setThr t c' p) q σ' q') ∧
    (∀ q', Covers M sem E D σ q q' ↔ Covers M sem E D (σ.setThr t c' p) q q') ∧
    (∀ q', DivAt M sem E D σ q q' ↔ DivAt M sem E D (σ.setThr t c' p) q q') ∧
    (Infs M sem E D σ q ↔ Infs M sem E D (σ.setThr t c' p) q) := by
  have h₁ := h.1.proof_replace hW hM hE hI hsem hsD ht hK hG hSp
  have ht' : (σ.setThr t c' p).pool.val t = some (c', p) := FMap.val_insert_self _ _ _
  have hK' : Known E D (σ.setThr t c' p) q :=
    hK.proof_setThr ht (h.1.safe'.supports.mono (Finset.coe_subset.2 hsD))
  have h₂ := h.2.proof_replace (E := E) hW hM hE hI hsem hsD ht' hK'
    (hG.proof_setThr ht h.1.safe' hsD hSp) hSp
  rw [Cfg.setThr_setThr, Cfg.setThr_self ht] at h₂
  exact ⟨fun σ' q' => ⟨h₁.1 σ' q', h₂.1 σ' q'⟩, fun q' => ⟨h₁.2.1 q', h₂.2.1 q'⟩,
    fun q' => ⟨h₁.2.2.1 q', h₂.2.2.1 q'⟩, ⟨h₁.2.2.2, h₂.2.2.2⟩⟩

end Replace

end Pool

end SSA
