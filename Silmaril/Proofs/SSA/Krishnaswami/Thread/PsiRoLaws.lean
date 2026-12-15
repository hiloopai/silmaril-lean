module

public import Silmaril.SSA.Krishnaswami.Thread.PsiRoLaws.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PsiRoLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

section Supp

variable {s : Finset 𝔸}

omit [Infinite 𝔸] in
theorem proof_funSupports_bind_snd {c : Tree S.R Y} {r : X → Y → Tree S.R Z}
    (hc : Supports (↑s : Set 𝔸) c)
    (hr : FunSupports (↑s : Set 𝔸) (fun p : X × Y => r p.1 p.2)) :
    FunSupports (↑s : Set 𝔸) (fun x => Tree.bind c (r x)) := fun π hπ x => by
  rw [Tree.smul_bind, hc π hπ]
  congr 1
  funext y
  have h1 : π • r x (π⁻¹ • y) = r (π • x) (π • π⁻¹ • y) := hr π hπ (x, π⁻¹ • y)
  rwa [smul_inv_smul] at h1

omit [Infinite 𝔸] in
theorem proof_funSupports_bind_fst {c : Tree S.R X} {r : X → Y → Tree S.R Z}
    (hc : Supports (↑s : Set 𝔸) c)
    (hr : FunSupports (↑s : Set 𝔸) (fun p : X × Y => r p.1 p.2)) :
    FunSupports (↑s : Set 𝔸) (fun y => Tree.bind c fun x => r x y) := fun π hπ y => by
  rw [Tree.smul_bind, hc π hπ]
  congr 1
  funext x
  have h1 : π • r (π⁻¹ • x) y = r (π • π⁻¹ • x) (π • y) := hr π hπ (π⁻¹ • x, y)
  rwa [smul_inv_smul] at h1

end Supp

section Replace

variable {s : Finset 𝔸} {c : Tree S.R X} {k : X → Tree S.R Y} {h : W}

theorem AgreeNom.proof_bind_ret_left (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hh : supp h ⊆ s) (hk : FunSupports (↑s : Set 𝔸) k) {x : X}
    (hx : M.AgreeNom s c (Tree.ret x) h) : M.AgreeNom s (Tree.bind c k) (k x) h := by
  have := AgreeNom.bind hE hI hW hc (supports_ret_of_supp (hx.supp_ret hI hW hc hh)) hh hk hk hx
    fun x h' _ => AgreeNom.refl _ _ _
  rwa [Tree.ret_bind] at this

theorem AgreeNom.proof_bind_bot_left (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hh : supp h ⊆ s) (hk : FunSupports (↑s : Set 𝔸) k)
    (h0 : M.AgreeNom s c ⊥ h) : M.AgreeNom s (Tree.bind c k) ⊥ h := by
  have := AgreeNom.bind hE hI hW hc (fun π _ => Tree.smul_bot π) hh hk hk h0
    fun x h' _ => AgreeNom.refl _ _ _
  rwa [Tree.bot_bind] at this

end Replace

theorem AgreeNom.proof_diverges_of_bot {s : Finset 𝔸} {c : Tree S.R X} {h : W}
    (h0 : M.AgreeNom s c ⊥ h) : M.Diverges c h := by
  obtain ⟨B, N, c', h', r, hdv⟩ := aDivAt_iff.1
    ((h0.divAt (Env.triv 𝔸 W) s PUnit.unit subset_rfl (Env.triv_named s)
      (Env.triv_supports _ _) (Env.triv_fits _ _) PUnit.unit).2
      (ADiv.divAt (ADiv.bot (M := M) (E := Env.triv 𝔸 W) (X := X) s h PUnit.unit)))
  exact r.reaches_triv.diverges hdv.diverges_triv

section Duplicate

variable {s : Finset 𝔸} {c : Tree S.R X} {r : X → X → Tree S.R Y} {h : W}

theorem RoAt.proof_duplicate (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hr : FunSupports (↑s : Set 𝔸) (fun p : X × X => r p.1 p.2))
    (hh : supp h ⊆ s) (hro : M.RoAt s c h) :
    M.AgreeNom s (Tree.bind c fun x => Tree.bind c fun y => r x y) (Tree.bind c fun x => r x x)
      h := by
  have hk₁ : FunSupports (↑s : Set 𝔸) (fun x => Tree.bind c (r x)) := proof_funSupports_bind_snd hc hr
  have hk₂ : FunSupports (↑s : Set 𝔸) (fun x => r x x) := funSupports_diag hr
  rcases hro with h0 | ⟨x, hx⟩
  · exact (h0.proof_bind_bot_left hE hI hW hc hh hk₁).trans (h0.proof_bind_bot_left hE hI hW hc hh hk₂).symm
  · have hsx : supp x ⊆ s := hx.supp_ret hI hW hc hh
    exact ((hx.proof_bind_ret_left hE hI hW hc hh hk₁).trans
      (hx.proof_bind_ret_left hE hI hW hc hh (funSupports_left hr hsx))).trans
      (hx.proof_bind_ret_left hE hI hW hc hh hk₂).symm

end Duplicate

section Commute

variable {s : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {r : X → Y → Tree S.R Z} {h : W}

theorem RoAt.proof_commute (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc₁ : Supports (↑s : Set 𝔸) c₁) (hc₂ : Supports (↑s : Set 𝔸) c₂)
    (hr : FunSupports (↑s : Set 𝔸) (fun p : X × Y => r p.1 p.2)) (hh : supp h ⊆ s)
    (h₁ : M.RoAt s c₁ h) (h₂ : M.RoAt s c₂ h) :
    M.AgreeNom s (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y)
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) h := by
  have hk₁ : FunSupports (↑s : Set 𝔸) (fun x => Tree.bind c₂ (r x)) := proof_funSupports_bind_snd hc₂ hr
  have hk₂ : FunSupports (↑s : Set 𝔸) (fun y => Tree.bind c₁ fun x => r x y) :=
    proof_funSupports_bind_fst hc₁ hr
  rcases h₁ with b₁ | ⟨x₁, a₁⟩
  · -- the first tree agrees with `⊥`: so do both sides
    refine (b₁.proof_bind_bot_left hE hI hW hc₁ hh hk₁).trans (AgreeNom.symm ?_)
    rcases h₂ with b₂ | ⟨x₂, a₂⟩
    · exact b₂.proof_bind_bot_left hE hI hW hc₂ hh hk₂
    · exact (a₂.proof_bind_ret_left hE hI hW hc₂ hh hk₂).trans
        (b₁.proof_bind_bot_left hE hI hW hc₁ hh (funSupports_right hr (a₂.supp_ret hI hW hc₂ hh)))
  · have hs₁ : supp x₁ ⊆ s := a₁.supp_ret hI hW hc₁ hh
    have e₁ := a₁.proof_bind_ret_left hE hI hW hc₁ hh hk₁
    rcases h₂ with b₂ | ⟨x₂, a₂⟩
    · -- the second tree agrees with `⊥`: so do both sides
      exact (e₁.trans (b₂.proof_bind_bot_left hE hI hW hc₂ hh (funSupports_left hr hs₁))).trans
        (b₂.proof_bind_bot_left hE hI hW hc₂ hh hk₂).symm
    · -- both agree with a `ret`: both sides agree with `r x₁ x₂`
      have hs₂ : supp x₂ ⊆ s := a₂.supp_ret hI hW hc₂ hh
      exact (e₁.trans (a₂.proof_bind_ret_left hE hI hW hc₂ hh (funSupports_left hr hs₁))).trans
        ((a₂.proof_bind_ret_left hE hI hW hc₂ hh hk₂).trans
          (a₁.proof_bind_ret_left hE hI hW hc₁ hh (funSupports_right hr hs₂))).symm

end Commute

section Det

variable {s : Finset 𝔸} {c c' : Tree S.R X} {h : W}

theorem RefNom.proof_outcome_of_det (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {D₀ : Finset 𝔸}
    (href : M.RefNom s c c' h) (hdet : psiDet M X D₀ c' h)
    {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {q q'' : E.Q} (hs : s ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) {N : Finset 𝔸}
    {o : Res 𝔸 (X × W)} (e : M.AExitsTo E D c h q N q'' o)
    {E' : Env 𝔸 W} {D' : Finset 𝔸} {r r'' : E'.Q} {N' : Finset 𝔸} {o' : Res 𝔸 (X × W)}
    (e' : M.AExitsTo E' D' c' h r N' r'' o') : o = o' :=
  psiDet_along_unique hW hP hdet (href.exits E D q hs hN hq hf N q'' o e) e'

theorem RefNom.proof_exits_iff_of_det (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {D₀ : Finset 𝔸}
    (href : M.RefNom s c c' h) (hdet : psiDet M X D₀ c' h)
    {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {q q'' : E.Q} (hs : s ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) {N : Finset 𝔸}
    (hcov : ∃ o₂, M.AExitsTo E D c h q N q'' o₂) (o : Res 𝔸 (X × W)) :
    M.AExitsTo E D c h q N q'' o ↔ M.AExitsTo E D c' h q N q'' o := by
  refine ⟨href.exits E D q hs hN hq hf N q'' o, fun e' => ?_⟩
  obtain ⟨o₂, e⟩ := hcov
  obtain rfl := href.proof_outcome_of_det hW hP hdet hs hN hq hf e e'
  exact e

end Det

namespace DetCounter

theorem proof_step_node {a : S.Act} {κ : S.R a → Tree S.R X} {w w₁ : W} {B : Finset 𝔸}
    {c₁ : Tree S.R X} (hs : M.Step (Tree.node a κ) w B c₁ w₁) :
    ∃ O b, M.step a w = some O ∧ Res.mk B (b, w₁) ∈ O ∧ c₁ = κ b := by
  obtain ⟨a', κ', O, b, hc, hst, hmem, -, -, -, rfl⟩ := hs
  obtain rfl := Tree.node_act_inj hc
  obtain rfl := Tree.node_inj hc
  exact ⟨O, b, hst, hmem, rfl⟩

theorem proof_reaches_cases {c c₁ : Tree S.R X} {w w₁ : W} (hr : M.Reaches c w c₁ w₁) :
    (c₁ = c ∧ w₁ = w) ∨ ∃ B c' w', M.Step c w B c' w' ∧ M.Reaches c' w' c₁ w₁ := by
  cases hr with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | step hs hr => exact Or.inr ⟨_, _, _, hs, hr⟩

theorem proof_exits_cases {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (he : M.Exits c w B x w') :
    (c = Tree.ret x ∧ w' = w) ∨ ∃ B₁ B₂ c₁ w₁, M.Step c w B₁ c₁ w₁ ∧ M.Exits c₁ w₁ B₂ x w' := by
  cases he with
  | ret => exact Or.inl ⟨rfl, rfl⟩
  | step hs he => exact Or.inr ⟨_, _, _, _, hs, he⟩

theorem proof_join_held {g w : Tok.{u}} (hj : Join Tok.held g w) : g = Tok.absent ∧ w = Tok.held := by
  rcases hj with ⟨h, -⟩ | ⟨rfl, rfl⟩
  · cases h
  · exact ⟨rfl, rfl⟩

theorem proof_join_absent {h w : Tok.{u}} (hj : Join h Tok.absent w) : w = h :=
  join_func hj (join_emp h)

theorem proof_join_to_absent {h g : Tok.{u}} (hj : Join h g Tok.absent) :
    h = Tok.absent ∧ g = Tok.absent := by
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem proof_supp_tok (w : Tok.{u}) : supp (𝔸 := 𝔸) w = ∅ :=
  Finset.subset_empty.1 (supp_subset (t := ∅) fun _ _ => rfl)

theorem proof_supp_out (p : PUnit.{u + 1} × Tok.{u}) : supp (𝔸 := 𝔸) p = ∅ :=
  Finset.subset_empty.1 (supp_subset (t := ∅) fun _ _ => rfl)

theorem proof_smul_res (π : FinPerm 𝔸) (o : Res 𝔸 (PUnit.{u + 1} × Tok.{u})) : π • o = o := by
  induction o using Res.ind with
  | h B x =>
    show Res.mk (B.map π.toEmbedding) x = Res.mk B x
    exact Res.mk_congr fun a ha => by rw [proof_supp_out] at ha; simp at ha

theorem proof_mk_snd {B B' : Finset 𝔸} {x x' : PUnit.{u + 1} × Tok.{u}}
    (h : Res.mk B x = Res.mk B' x') : x.2 = x'.2 := by
  obtain ⟨π, h1, -⟩ := Res.mk_eq_mk.1 h
  exact congrArg Prod.snd h1

theorem proof_step_free {w : Tok.{u}} {O : Set (Res 𝔸 (PUnit.{u + 1} × Tok.{u}))}
    {o : Res 𝔸 (PUnit.{u + 1} × Tok.{u})} (hst : (mach 𝔸).step aFree w = some O) (ho : o ∈ O) :
    w = Tok.held ∧ o = Res.mk ∅ (PUnit.unit, Tok.absent) := by
  cases w with
  | absent => cases hst
  | held =>
    obtain rfl : _ = O := Option.some.inj hst
    exact ⟨rfl, ho⟩

theorem proof_step_take {w : Tok.{u}} {O : Set (Res 𝔸 (PUnit.{u + 1} × Tok.{u}))}
    {o : Res 𝔸 (PUnit.{u + 1} × Tok.{u})} (hst : (mach 𝔸).step aTake w = some O) (ho : o ∈ O) :
    w = Tok.absent ∧ o = Res.mk ∅ (PUnit.unit, Tok.held) := by
  cases w with
  | absent =>
    obtain rfl : _ = O := Option.some.inj hst
    exact ⟨rfl, ho⟩
  | held =>
    obtain rfl : _ = O := Option.some.inj hst
    exact ho.elim

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_smul_takeT (π : FinPerm 𝔸) : π • takeT.{u} = takeT := by
  rw [takeT, Tree.smul_node]
  exact congrArg (Tree.node aTake) (funext fun _ => Tree.smul_ret π _)

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_smul_freeTake (π : FinPerm 𝔸) : π • freeTake.{u} = freeTake := by
  rw [freeTake, Tree.smul_node]
  exact congrArg (Tree.node aFree) (funext fun _ => proof_smul_takeT π)

theorem proof_freeTake_step : (mach 𝔸).Step freeTake Tok.held ∅ takeT Tok.absent :=
  ⟨aFree, fun _ => takeT, _, PUnit.unit, rfl, rfl, rfl, Finset.empty_subset _,
    ⟨∅, fun π _ => proof_smul_freeTake π, Finset.disjoint_empty_left _⟩,
    Finset.disjoint_empty_left _, rfl⟩

theorem proof_takeT_step : (mach 𝔸).Step takeT Tok.absent ∅ (Tree.ret PUnit.unit) Tok.held :=
  ⟨aTake, fun _ => Tree.ret PUnit.unit, _, PUnit.unit, rfl, rfl, rfl, Finset.empty_subset _,
    ⟨∅, fun π _ => proof_smul_takeT π, Finset.disjoint_empty_left _⟩,
    Finset.disjoint_empty_left _, rfl⟩

theorem proof_step_freeTake {w w₁ : Tok.{u}} {B : Finset 𝔸} {c₁ : Tree sig.{u}.R PUnit.{u + 1}}
    (hs : (mach 𝔸).Step freeTake w B c₁ w₁) : w = Tok.held ∧ c₁ = takeT ∧ w₁ = Tok.absent := by
  obtain ⟨O, b, hst, hmem, rfl⟩ := proof_step_node (a := aFree) (κ := fun _ => takeT) hs
  obtain ⟨rfl, ho⟩ := proof_step_free hst hmem
  exact ⟨rfl, rfl, proof_mk_snd ho⟩

theorem proof_step_takeT {w w₁ : Tok.{u}} {B : Finset 𝔸} {c₁ : Tree sig.{u}.R PUnit.{u + 1}}
    (hs : (mach 𝔸).Step takeT w B c₁ w₁) :
    w = Tok.absent ∧ c₁ = Tree.ret PUnit.unit ∧ w₁ = Tok.held := by
  obtain ⟨O, b, hst, hmem, rfl⟩ := proof_step_node (a := aTake) (κ := fun _ => Tree.ret PUnit.unit) hs
  obtain ⟨rfl, ho⟩ := proof_step_take hst hmem
  exact ⟨rfl, rfl, proof_mk_snd ho⟩

theorem proof_mach_equivariant : (mach 𝔸).Equivariant := by
  intro π a w
  show (mach 𝔸).step a w = ((mach 𝔸).step a w).map fun O => (π • ·) '' O
  have himg : ∀ O : Set (Res 𝔸 (PUnit.{u + 1} × Tok.{u})), (fun o => π • o) '' O = O :=
    fun O => by simp [proof_smul_res]
  cases (mach 𝔸).step a w with
  | none => rfl
  | some O => exact congrArg some (himg O).symm

theorem proof_mach_persAct (a : sig.{u}.Act) : (mach 𝔸).PersAct a := by
  obtain ⟨k, v⟩ := a
  -- an action with an outcome in a frame: the frame is empty
  have hg : ∀ {h g w : Tok.{u}} {O : Set (Res 𝔸 (sig.{u}.Ret k × Tok.{u}))}
      {o : Res 𝔸 (sig.{u}.Ret k × Tok.{u})}, (mach 𝔸).step ⟨k, v⟩ h ≠ none → Join h g w →
      (mach 𝔸).step ⟨k, v⟩ w = some O → o ∈ O → g = Tok.absent := by
    intro h g w O o hne hj hst ho
    cases k with
    | free =>
      cases h with
      | absent => exact absurd rfl hne
      | held => exact (proof_join_held hj).1
    | take =>
      obtain ⟨rfl, -⟩ := proof_step_take hst ho
      exact (proof_join_to_absent hj).2
  refine ⟨?_, ?_, ?_⟩
  · intro h g w hne hj
    cases k with
    | free =>
      cases h with
      | absent => exact absurd rfl hne
      | held =>
        obtain ⟨-, rfl⟩ := proof_join_held hj
        exact hne
    | take => cases w <;> intro h0 <;> cases h0
  · intro h g w O B b w' hne hj hst hmem _ _ _
    obtain rfl := hg hne hj hst hmem
    exact ⟨w', join_emp w'⟩
  · intro h g w O B b w' h' g₂ w₂ w₂' hne hj hst hmem _ _ _ hj' hj₂ hj₂' _
    obtain rfl := hg hne hj hst hmem
    obtain rfl := proof_join_absent hj
    obtain rfl := proof_join_absent hj'
    have hg₂ : g₂ = Tok.absent := by
      cases k with
      | free =>
        obtain ⟨rfl, -⟩ := proof_step_free hst hmem
        exact (proof_join_held hj₂).1
      | take =>
        obtain ⟨-, ho⟩ := proof_step_take hst hmem
        obtain rfl : w' = Tok.held := proof_mk_snd ho
        exact (proof_join_held hj₂').1
    subst hg₂
    obtain rfl := proof_join_absent hj₂
    obtain rfl := proof_join_absent hj₂'
    exact ⟨O, hst, hmem⟩

theorem proof_oneOut_freeTake : (mach 𝔸).OneOut freeTake Tok.held := by
  refine ⟨?_, Or.inr ⟨Res.mk (∅ ∪ (∅ ∪ ∅)) (PUnit.unit, Tok.held),
    ⟨_, _, _, Exits.step proof_freeTake_step (Exits.step proof_takeT_step (Exits.ret _ _)), rfl⟩, ?_, ?_⟩⟩
  · rintro ⟨c₁, w₁, a, κ, hr, rfl, hst⟩
    rcases proof_reaches_cases hr with ⟨h1, rfl⟩ | ⟨B, c', w', hs, hr⟩
    · obtain rfl := Tree.node_act_inj (h1 : Tree.node a κ = Tree.node aFree fun _ => takeT)
      cases hst
    · obtain ⟨-, rfl, rfl⟩ := proof_step_freeTake hs
      rcases proof_reaches_cases hr with ⟨h1, rfl⟩ | ⟨B, c', w', hs, hr⟩
      · obtain rfl := Tree.node_act_inj
          (h1 : Tree.node a κ = Tree.node aTake fun _ => Tree.ret PUnit.unit)
        cases hst
      · obtain ⟨-, rfl, rfl⟩ := proof_step_takeT hs
        rcases proof_reaches_cases hr with ⟨h1, rfl⟩ | ⟨B, c', w', hs, hr⟩
        · exact Tree.ret_ne_node _ _ _ h1.symm
        · exact (mach 𝔸).not_step_ret hs
  · intro hd
    rcases hd.unfold with h0 | ⟨B, c', w', hs, hd⟩
    · exact Tree.bot_ne_node _ _ h0.symm
    obtain ⟨-, rfl, rfl⟩ := proof_step_freeTake hs
    rcases hd.unfold with h0 | ⟨B, c', w', hs, hd⟩
    · exact Tree.bot_ne_node _ _ h0.symm
    obtain ⟨-, rfl, rfl⟩ := proof_step_takeT hs
    exact (mach 𝔸).not_diverges_ret hd
  · rintro o ⟨B, x, w', he, rfl⟩
    rcases proof_exits_cases he with ⟨h1, -⟩ | ⟨B₁, B₂, c₁, w₁, hs, he⟩
    · exact absurd h1.symm (Tree.ret_ne_node _ _ _)
    obtain ⟨-, rfl, rfl⟩ := proof_step_freeTake hs
    rcases proof_exits_cases he with ⟨h1, -⟩ | ⟨B₁, B₂, c₁, w₁, hs, he⟩
    · exact absurd h1.symm (Tree.ret_ne_node _ _ _)
    obtain ⟨-, rfl, rfl⟩ := proof_step_takeT hs
    rcases proof_exits_cases he with ⟨-, rfl⟩ | ⟨B₁, B₂, c₁, w₁, hs, he⟩
    · exact Res.mk_congr (x := (PUnit.unit, Tok.held)) fun a ha => by
        rw [proof_supp_out] at ha; simp at ha
    · exact absurd hs (mach 𝔸).not_step_ret

theorem proof_refNom_ret_freeTake (s : Finset 𝔸) :
    (mach 𝔸).RefNom s (Tree.ret PUnit.unit) freeTake Tok.held := by
  have key : ∀ (E : Env 𝔸 Tok.{u}) (q : E.Q), E.Fits Tok.held q →
      Join Tok.absent (E.frame q) Tok.absent ∧ Join Tok.held (E.frame q) Tok.held := by
    rintro E q ⟨w, hw⟩
    obtain ⟨hg, -⟩ := proof_join_held hw
    exact ⟨Or.inr ⟨hg, rfl⟩, Or.inr ⟨hg, rfl⟩⟩
  constructor
  · rintro E _ D q - - - hf N q'' o ⟨B, x, h', e, rfl⟩
    obtain ⟨j₀, j₁⟩ := key E q hf
    have e' : (mach 𝔸).AExits E (D ∪ ∅ ∪ ∅) (Tree.ret PUnit.unit) Tok.held q B N x h' q'' := by
      rwa [Finset.union_empty, Finset.union_empty]
    refine ⟨∅ ∪ (∅ ∪ B), x, h', AExits.step j₁ proof_freeTake_step j₀ (Finset.disjoint_empty_left _)
      (AExits.step j₀ proof_takeT_step j₁ (Finset.disjoint_empty_left _) e'), ?_⟩
    rw [Finset.empty_union, Finset.empty_union]
  · rintro E _ D q - - - hf q' hc
    obtain ⟨j₀, j₁⟩ := key E q hf
    obtain ⟨B, N, c₁, h₁, r⟩ := aCovers_iff.1 hc
    have r' : (mach 𝔸).ARuns E (D ∪ ∅ ∪ ∅) (Tree.ret PUnit.unit) Tok.held q B N c₁ h₁ q' := by
      rwa [Finset.union_empty, Finset.union_empty]
    exact (ARuns.step j₁ proof_freeTake_step j₀ (Finset.disjoint_empty_left _)
      (ARuns.step j₀ proof_takeT_step j₁ (Finset.disjoint_empty_left _) r')).covers
  · rintro E _ D q - - - hf q' hd
    obtain ⟨B, N, c₁, h₁, r, hdv⟩ := aDivAt_iff.1 hd
    obtain ⟨rfl, -, -⟩ := r.of_ret
    exact (ADiv.not_ret hdv).elim
  · rintro E _ D q - - - hf hi
    obtain ⟨j₀, j₁⟩ := key E q hf
    have r₀ : (mach 𝔸).ARuns E D freeTake Tok.held q (∅ ∪ (∅ ∪ ∅)) ∅ (Tree.ret PUnit.unit)
        Tok.held q :=
      ARuns.step j₁ proof_freeTake_step j₀ (Finset.disjoint_empty_left _)
        (ARuns.step j₀ proof_takeT_step j₁ (Finset.disjoint_empty_left _) (ARuns.refl _ _ _ _))
    exact r₀.infs (by simpa using hi)

omit [Infinite 𝔸] in
theorem proof_env_named (G : Finset 𝔸) : (env 𝔸).Named G where
  frame _ _ _ := rfl
  move := by
    rintro π - q N acc q' ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, Finset.map_empty _, rfl⟩
  made _ _ _ _ _ _ _ _ := fun _ _ => rfl

theorem proof_inv_step {c c' : Tree sig.{u}.R PUnit.{u + 1}} {h h' w w' q : Tok.{u}} {B : Finset 𝔸}
    (hI : Inv c h q) (hj : Join h q w) (hs : (mach 𝔸).Step c w B c' w') (hj' : Join h' q w') :
    Inv c' h' q := by
  rcases hI with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨-, rfl, rfl⟩ := proof_step_freeTake hs
    exact Or.inr (Or.inl ⟨rfl, (proof_join_to_absent hj').1⟩)
  · obtain ⟨rfl, rfl, rfl⟩ := proof_step_takeT hs
    obtain ⟨-, rfl⟩ := proof_join_to_absent hj
    exact Or.inr (Or.inr ⟨rfl, (proof_join_absent hj').symm, rfl⟩)
  · exact ((mach 𝔸).not_step_ret hs).elim

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_inv_move {c : Tree sig.{u}.R PUnit.{u + 1}} {h w q q' : Tok.{u}} {N : Finset 𝔸}
    {acc : Bool} (hI : Inv c h q) (hm : (env 𝔸).move q N acc q') (hj : Join h q' w) :
    Inv c h q' := by
  obtain ⟨-, -, rfl⟩ := hm
  obtain ⟨rfl, -⟩ := proof_join_held (join_comm hj)
  rcases hI with ⟨-, h1, -⟩ | ⟨rfl, -⟩ | ⟨-, h1, -⟩
  · cases h1
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · cases h1

theorem proof_inv_exits {D B N : Finset 𝔸} {c : Tree sig.{u}.R PUnit.{u + 1}} {h h' : Tok.{u}}
    {q q'' : (env 𝔸).Q} {x : PUnit.{u + 1}}
    (e : (mach 𝔸).AExits (env 𝔸) D c h q B N x h' q'') : Inv c h q → q'' ≠ Tok.held := by
  induction e with
  | ret D x h q =>
    rintro (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, rfl⟩)
    · exact absurd h1 (Tree.ret_ne_node _ _ _)
    · exact absurd h1 (Tree.ret_ne_node _ _ _)
    · exact fun h0 => nomatch h0
  | step hj hs hj' _ _ ih => exact fun hI => ih (proof_inv_step hI hj hs hj')
  | move hm hj _ _ _ ih => exact fun hI => ih (proof_inv_move hI hm hj)

theorem proof_inv_runs {D B N : Finset 𝔸} {c c₁ : Tree sig.{u}.R PUnit.{u + 1}} {h h₁ : Tok.{u}}
    {q q₁ : (env 𝔸).Q} (r : (mach 𝔸).ARuns (env 𝔸) D c h q B N c₁ h₁ q₁) :
    Inv c h q → Inv c₁ h₁ q₁ := by
  induction r with
  | refl D c h q => exact id
  | step hj hs hj' _ _ ih => exact fun hI => ih (proof_inv_step hI hj hs hj')
  | move hm hj _ _ _ ih => exact fun hI => ih (proof_inv_move hI hm hj)

theorem proof_runs_freeTake (D : Finset 𝔸) :
    (mach 𝔸).ARuns (env 𝔸) D freeTake Tok.held Tok.absent (∅ ∪ ∅) (∅ ∪ ∅) takeT
      Tok.absent Tok.held :=
  ARuns.step (E := env 𝔸) (q := Tok.absent) (Or.inr ⟨rfl, rfl⟩) proof_freeTake_step
    (Or.inr ⟨rfl, rfl⟩) (Finset.disjoint_empty_left _)
    (ARuns.move (E := env 𝔸) (q := Tok.absent) (q' := Tok.held) (N := ∅) (acc := true)
      ⟨rfl, rfl, rfl⟩ (Or.inl ⟨rfl, rfl⟩) (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) (ARuns.refl _ _ _ _))

theorem proof_not_agreeNom_ret_freeTake (s : Finset 𝔸) :
    ¬ (mach 𝔸).AgreeNom s (Tree.ret PUnit.unit) freeTake Tok.held := by
  intro hag
  have h2 := (hag.covers (env 𝔸) s Tok.absent subset_rfl (proof_env_named s) (fun _ _ => rfl)
    ⟨Tok.held, Or.inr ⟨rfl, rfl⟩⟩ Tok.held).2 (proof_runs_freeTake s).covers
  obtain ⟨B, N, c₁, h₁, r⟩ := aCovers_iff.1 h2
  obtain ⟨rfl, -, -⟩ := r.of_ret
  rcases proof_inv_runs r (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) with ⟨-, -, h1⟩ | ⟨h1, -⟩ | ⟨-, -, h1⟩
  · cases h1
  · exact Tree.ret_ne_node _ _ _ h1
  · cases h1

theorem proof_not_psiNb_freeTake (D : Finset 𝔸) : ¬ (mach 𝔸).psiNb PUnit D freeTake Tok.held := by
  intro hnb
  have hrun := proof_runs_freeTake D
  have hD : D ∪ supp (𝔸 := 𝔸) Tok.held ⊆ D := by rw [proof_supp_tok, Finset.union_empty]
  have hI : Inv freeTake Tok.held Tok.absent := Or.inl ⟨rfl, rfl, rfl⟩
  rcases (hnb Tok.absent Tok.held (Or.inr ⟨rfl, rfl⟩)).2 (env 𝔸) D Tok.absent Tok.held hD
    (proof_env_named D) (fun _ _ => rfl) ⟨Tok.held, Or.inr ⟨rfl, rfl⟩⟩ _ _ _ _ hrun with
    ⟨B, N, x, h', e⟩ | ⟨B, N, c₁, h₁, r, hd⟩
  · exact proof_inv_exits e hI rfl
  · rcases proof_inv_runs r hI with ⟨-, -, h1⟩ | ⟨rfl, rfl⟩ | ⟨-, -, h1⟩
    · cases h1
    · rcases hd.unfold with h0 | ⟨w, B', c', w', h', hj, hs, -⟩
      · exact Tree.bot_ne_node _ _ h0.symm
      · obtain ⟨rfl, -⟩ := proof_step_takeT hs
        obtain ⟨-, hg⟩ := proof_join_to_absent hj
        cases hg
    · cases h1

end DetCounter

end Machine

end SSA
