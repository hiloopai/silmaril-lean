module

public import Silmaril.SSA.Krishnaswami.Thread.PsiRoLaws.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PsiRoLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PsiRoLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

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
/-- A tree, then a continuation of two arguments: in the first argument. -/
theorem funSupports_bind_snd {c : Tree S.R Y} {r : X → Y → Tree S.R Z}
    (hc : Supports (↑s : Set 𝔸) c)
    (hr : FunSupports (↑s : Set 𝔸) (fun p : X × Y => r p.1 p.2)) :
    FunSupports (↑s : Set 𝔸) (fun x => Tree.bind c (r x)) :=
  proof_funSupports_bind_snd hc hr

omit [Infinite 𝔸] in
/-- A tree, then a continuation of two arguments: in the second argument. -/
theorem funSupports_bind_fst {c : Tree S.R X} {r : X → Y → Tree S.R Z}
    (hc : Supports (↑s : Set 𝔸) c)
    (hr : FunSupports (↑s : Set 𝔸) (fun p : X × Y => r p.1 p.2)) :
    FunSupports (↑s : Set 𝔸) (fun y => Tree.bind c fun x => r x y) :=
  proof_funSupports_bind_fst hc hr

end Supp

/-! ## A tree that agrees with `ret` or with `⊥`, before `;` -/

section Replace

variable {s : Finset 𝔸} {c : Tree S.R X} {k : X → Tree S.R Y} {h : W}

/-- A tree that agrees with `ret x` can be replaced by it before `;`. -/
theorem AgreeNom.bind_ret_left (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hh : supp h ⊆ s) (hk : FunSupports (↑s : Set 𝔸) k) {x : X}
    (hx : M.AgreeNom s c (Tree.ret x) h) : M.AgreeNom s (Tree.bind c k) (k x) h :=
  AgreeNom.proof_bind_ret_left hE hI hW hc hh hk hx

/-- A tree that agrees with `⊥` can be replaced by it before `;`: the sequence agrees with `⊥`. -/
theorem AgreeNom.bind_bot_left (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hh : supp h ⊆ s) (hk : FunSupports (↑s : Set 𝔸) k)
    (h0 : M.AgreeNom s c ⊥ h) : M.AgreeNom s (Tree.bind c k) ⊥ h :=
  AgreeNom.proof_bind_bot_left hE hI hW hc hh hk h0

end Replace

/-- `Ψ_ro` at a part gives the two alternatives there. -/
theorem psiRo.roAt {D : Finset 𝔸} {c : Tree S.R X} {h : W} (hΨ : M.psiRo X D c h) :
    M.RoAt (D ∪ supp h) c h :=
  (hΨ emp h (join_emp h)).2

/-- A tree that agrees with `⊥` along frames diverges from the part alone. -/
theorem AgreeNom.diverges_of_bot {s : Finset 𝔸} {c : Tree S.R X} {h : W}
    (h0 : M.AgreeNom s c ⊥ h) : M.Diverges c h :=
  AgreeNom.proof_diverges_of_bot h0

/-- A read-only tree that does not diverge from its part alone agrees with one `ret`. -/
theorem RoAt.ret_of_total {s : Finset 𝔸} {c : Tree S.R X} {h : W} (hro : M.RoAt s c h)
    (htot : ¬ M.Diverges c h) : ∃ x : X, M.AgreeNom s c (Tree.ret x) h :=
  hro.resolve_left fun h0 => htot h0.diverges_of_bot

/-! ## `discard` -/

section Discard

variable {s : Finset 𝔸} {c : Tree S.R X} {d : Tree S.R Y} {h : W}

/-- `discard`, from the agreement with a `ret`: `c ; d ≈_∥ d`. -/
theorem AgreeNom.discard (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hd : Supports (↑s : Set 𝔸) d) (hh : supp h ⊆ s) {x : X}
    (hx : M.AgreeNom s c (Tree.ret x) h) : M.AgreeNom s (Tree.bind c fun _ => d) d h :=
  hx.bind_ret_left hE hI hW hc hh (funSupports_const hd)

/-- `discard`: a read-only tree that does not diverge from its part alone, and whose result is not
used, can be removed. -/
theorem psiRo_discard (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {D : Finset 𝔸} (hc : Supports (↑D : Set 𝔸) c) (hd : Supports (↑D : Set 𝔸) d)
    (hΨ : M.psiRo X D c h) (htot : ¬ M.Diverges c h) :
    M.AgreeNom (D ∪ supp h) (Tree.bind c fun _ => d) d h := by
  obtain ⟨x, hx⟩ := hΨ.roAt.ret_of_total htot
  exact hx.discard hE hI hW (hc.mono (Finset.coe_subset.2 Finset.subset_union_left))
    (hd.mono (Finset.coe_subset.2 Finset.subset_union_left)) Finset.subset_union_right

/-- `discard`, in every frame. -/
theorem psiRo_discard_frame (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {D : Finset 𝔸} (hc : Supports (↑D : Set 𝔸) c) (hd : Supports (↑D : Set 𝔸) d)
    (hΨ : M.psiRo X D c h) {g w : W} (hj : Join h g w) (htot : ¬ M.Diverges c w) :
    M.AgreeNom (D ∪ supp w) (Tree.bind c fun _ => d) d w :=
  psiRo_discard hE hI hW hc hd (psiRo_frame hΨ hj) htot

end Discard

/-! ## `duplicate` -/

section Duplicate

variable {s : Finset 𝔸} {c : Tree S.R X} {r : X → X → Tree S.R Y} {h : W}

/-- `duplicate`, from the two alternatives: a tree that agrees with `⊥` or with one `ret` returns the
same result when it is run again. -/
theorem RoAt.duplicate (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hr : FunSupports (↑s : Set 𝔸) (fun p : X × X => r p.1 p.2))
    (hh : supp h ⊆ s) (hro : M.RoAt s c h) :
    M.AgreeNom s (Tree.bind c fun x => Tree.bind c fun y => r x y) (Tree.bind c fun x => r x x)
      h :=
  RoAt.proof_duplicate hE hI hW hc hr hh hro

/-- `duplicate`: a read-only tree returns the same result when it is run again. -/
theorem psiRo_duplicate (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {D : Finset 𝔸} (hc : Supports (↑D : Set 𝔸) c)
    (hr : FunSupports (↑D : Set 𝔸) (fun p : X × X => r p.1 p.2)) (hΨ : M.psiRo X D c h) :
    M.AgreeNom (D ∪ supp h) (Tree.bind c fun x => Tree.bind c fun y => r x y)
      (Tree.bind c fun x => r x x) h :=
  hΨ.roAt.duplicate hE hI hW (hc.mono (Finset.coe_subset.2 Finset.subset_union_left))
    (hr.mono (Finset.coe_subset.2 Finset.subset_union_left)) Finset.subset_union_right

/-- `duplicate`, in every frame. -/
theorem psiRo_duplicate_frame (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {D : Finset 𝔸} (hc : Supports (↑D : Set 𝔸) c)
    (hr : FunSupports (↑D : Set 𝔸) (fun p : X × X => r p.1 p.2)) (hΨ : M.psiRo X D c h)
    {g w : W} (hj : Join h g w) :
    M.AgreeNom (D ∪ supp w) (Tree.bind c fun x => Tree.bind c fun y => r x y)
      (Tree.bind c fun x => r x x) w :=
  psiRo_duplicate hE hI hW hc hr (psiRo_frame hΨ hj)

end Duplicate

/-! ## `commute-ro` -/

section Commute

variable {s : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {r : X → Y → Tree S.R Z} {h : W}

/-- `commute-ro`, from the two alternatives of each tree: two trees that each agree with `⊥` or with
one `ret`, at one part, run in either order. -/
theorem RoAt.commute (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc₁ : Supports (↑s : Set 𝔸) c₁) (hc₂ : Supports (↑s : Set 𝔸) c₂)
    (hr : FunSupports (↑s : Set 𝔸) (fun p : X × Y => r p.1 p.2)) (hh : supp h ⊆ s)
    (h₁ : M.RoAt s c₁ h) (h₂ : M.RoAt s c₂ h) :
    M.AgreeNom s (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y)
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) h :=
  RoAt.proof_commute hE hI hW hc₁ hc₂ hr hh h₁ h₂

/-- `commute-ro`: two read-only trees, on one part, run in either order. -/
theorem psiRo_commute (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {D : Finset 𝔸} (hc₁ : Supports (↑D : Set 𝔸) c₁) (hc₂ : Supports (↑D : Set 𝔸) c₂)
    (hr : FunSupports (↑D : Set 𝔸) (fun p : X × Y => r p.1 p.2)) (h₁ : M.psiRo X D c₁ h)
    (h₂ : M.psiRo Y D c₂ h) :
    M.AgreeNom (D ∪ supp h) (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y)
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) h :=
  h₁.roAt.commute hE hI hW (hc₁.mono (Finset.coe_subset.2 Finset.subset_union_left))
    (hc₂.mono (Finset.coe_subset.2 Finset.subset_union_left))
    (hr.mono (Finset.coe_subset.2 Finset.subset_union_left)) Finset.subset_union_right h₂.roAt

/-- `commute-ro`, in every frame. -/
theorem psiRo_commute_frame (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {D : Finset 𝔸} (hc₁ : Supports (↑D : Set 𝔸) c₁) (hc₂ : Supports (↑D : Set 𝔸) c₂)
    (hr : FunSupports (↑D : Set 𝔸) (fun p : X × Y => r p.1 p.2)) (h₁ : M.psiRo X D c₁ h)
    (h₂ : M.psiRo Y D c₂ h) {g w : W} (hj : Join h g w) :
    M.AgreeNom (D ∪ supp w) (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y)
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) w :=
  psiRo_commute hE hI hW hc₁ hc₂ hr (psiRo_frame h₁ hj) (psiRo_frame h₂ hj)

end Commute

/-! ## `det`: (L3) (d)

What `Ψ_det` of the right side gives, with no hypothesis on what the left side covers. -/

section Det

variable {s : Finset 𝔸} {c c' : Tree S.R X} {h : W}

/-- A tree that refines, along frames, a tree with `Ψ_det` has the one outcome of that tree, beside
every environment: any exit of the left, beside any environment, and any exit of the right,
beside any other, have the same outcome.  The actions of the machine keep the frame. -/
theorem RefNom.outcome_of_det (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {D₀ : Finset 𝔸}
    (href : M.RefNom s c c' h) (hdet : psiDet M X D₀ c' h)
    {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {q q'' : E.Q} (hs : s ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) {N : Finset 𝔸}
    {o : Res 𝔸 (X × W)} (e : M.AExitsTo E D c h q N q'' o)
    {E' : Env 𝔸 W} {D' : Finset 𝔸} {r r'' : E'.Q} {N' : Finset 𝔸} {o' : Res 𝔸 (X × W)}
    (e' : M.AExitsTo E' D' c' h r N' r'' o') : o = o' :=
  RefNom.proof_outcome_of_det hW hP href hdet hs hN hq hf e e'

/-- `det`, at the ends that the left side reaches: if `c` refines `c'` along frames and `c'` has
`Ψ_det`, then at a state where `c` has an exit, with the names `N` of the environment, the exits of
`c` and of `c'` are the same.  This is the argument of (L3) (d): "the right has at most one
outcome, the left has one if it covers, and it is one of the right".  The hypothesis that `c` has
an exit there cannot be dropped: `DetCounter.det_false`. -/
theorem RefNom.exits_iff_of_det (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {D₀ : Finset 𝔸}
    (href : M.RefNom s c c' h) (hdet : psiDet M X D₀ c' h)
    {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {q q'' : E.Q} (hs : s ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) {N : Finset 𝔸}
    (hcov : ∃ o₂, M.AExitsTo E D c h q N q'' o₂) (o : Res 𝔸 (X × W)) :
    M.AExitsTo E D c h q N q'' o ↔ M.AExitsTo E D c' h q N q'' o :=
  RefNom.proof_exits_iff_of_det hW hP href hdet hs hN hq hf hcov o

end Det

namespace DetCounter

/-! ### One step and one run, by cases -/

/-- A step of a node is an outcome of its action. -/
theorem step_node {a : S.Act} {κ : S.R a → Tree S.R X} {w w₁ : W} {B : Finset 𝔸}
    {c₁ : Tree S.R X} (hs : M.Step (Tree.node a κ) w B c₁ w₁) :
    ∃ O b, M.step a w = some O ∧ Res.mk B (b, w₁) ∈ O ∧ c₁ = κ b :=
  proof_step_node hs

theorem reaches_cases {c c₁ : Tree S.R X} {w w₁ : W} (hr : M.Reaches c w c₁ w₁) :
    (c₁ = c ∧ w₁ = w) ∨ ∃ B c' w', M.Step c w B c' w' ∧ M.Reaches c' w' c₁ w₁ :=
  proof_reaches_cases hr

theorem exits_cases {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (he : M.Exits c w B x w') :
    (c = Tree.ret x ∧ w' = w) ∨ ∃ B₁ B₂ c₁ w₁, M.Step c w B₁ c₁ w₁ ∧ M.Exits c₁ w₁ B₂ x w' :=
  proof_exits_cases he

/-! ### The parts -/

theorem join_held {g w : Tok.{u}} (hj : Join Tok.held g w) : g = Tok.absent ∧ w = Tok.held :=
  proof_join_held hj

theorem join_absent {h w : Tok.{u}} (hj : Join h Tok.absent w) : w = h :=
  proof_join_absent hj

theorem join_to_absent {h g : Tok.{u}} (hj : Join h g Tok.absent) :
    h = Tok.absent ∧ g = Tok.absent :=
  proof_join_to_absent hj

/-! ### Nothing has a name -/

theorem supp_tok (w : Tok.{u}) : supp (𝔸 := 𝔸) w = ∅ :=
  proof_supp_tok w

theorem supp_out (p : PUnit.{u + 1} × Tok.{u}) : supp (𝔸 := 𝔸) p = ∅ :=
  proof_supp_out p

theorem smul_res (π : FinPerm 𝔸) (o : Res 𝔸 (PUnit.{u + 1} × Tok.{u})) : π • o = o :=
  proof_smul_res π o

theorem supp_res (o : Res 𝔸 (PUnit.{u + 1} × Tok.{u})) : supp (𝔸 := 𝔸) o = ∅ :=
  Finset.subset_empty.1 (supp_subset (t := ∅) fun π _ => smul_res π o)

theorem mk_snd {B B' : Finset 𝔸} {x x' : PUnit.{u + 1} × Tok.{u}}
    (h : Res.mk B x = Res.mk B' x') : x.2 = x'.2 :=
  proof_mk_snd h

/-! ### The steps of the machine -/

theorem step_free {w : Tok.{u}} {O : Set (Res 𝔸 (PUnit.{u + 1} × Tok.{u}))}
    {o : Res 𝔸 (PUnit.{u + 1} × Tok.{u})} (hst : (mach 𝔸).step aFree w = some O) (ho : o ∈ O) :
    w = Tok.held ∧ o = Res.mk ∅ (PUnit.unit, Tok.absent) :=
  proof_step_free hst ho

theorem step_take {w : Tok.{u}} {O : Set (Res 𝔸 (PUnit.{u + 1} × Tok.{u}))}
    {o : Res 𝔸 (PUnit.{u + 1} × Tok.{u})} (hst : (mach 𝔸).step aTake w = some O) (ho : o ∈ O) :
    w = Tok.absent ∧ o = Res.mk ∅ (PUnit.unit, Tok.held) :=
  proof_step_take hst ho

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem smul_takeT (π : FinPerm 𝔸) : π • takeT.{u} = takeT :=
  proof_smul_takeT π

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem smul_freeTake (π : FinPerm 𝔸) : π • freeTake.{u} = freeTake :=
  proof_smul_freeTake π

theorem freeTake_step : (mach 𝔸).Step freeTake Tok.held ∅ takeT Tok.absent :=
  proof_freeTake_step

theorem takeT_step : (mach 𝔸).Step takeT Tok.absent ∅ (Tree.ret PUnit.unit) Tok.held :=
  proof_takeT_step

theorem step_freeTake {w w₁ : Tok.{u}} {B : Finset 𝔸} {c₁ : Tree sig.{u}.R PUnit.{u + 1}}
    (hs : (mach 𝔸).Step freeTake w B c₁ w₁) : w = Tok.held ∧ c₁ = takeT ∧ w₁ = Tok.absent :=
  proof_step_freeTake hs

theorem step_takeT {w w₁ : Tok.{u}} {B : Finset 𝔸} {c₁ : Tree sig.{u}.R PUnit.{u + 1}}
    (hs : (mach 𝔸).Step takeT w B c₁ w₁) :
    w = Tok.absent ∧ c₁ = Tree.ret PUnit.unit ∧ w₁ = Tok.held :=
  proof_step_takeT hs

/-! ### The machine has what the theorems on `≈_∥` ask of a machine -/

theorem mach_equivariant : (mach 𝔸).Equivariant :=
  proof_mach_equivariant

theorem mach_noInvent : (mach 𝔸).NoInvent := fun _ _ _ _ o _ =>
  (supp_res o).subset.trans (Finset.empty_subset _)

theorem tok_w1 : NomSepAlg.W1 𝔸 Tok.{u} := fun h g w _ => by simp [supp_tok]

/-- Each action keeps the frame: a step in a frame is a step in any other frame that fits the
part before and the part after.  `take` has this, as every `inhale` does. -/
theorem mach_persAct (a : sig.{u}.Act) : (mach 𝔸).PersAct a :=
  proof_mach_persAct a

/-! ### The two trees -/

/-- `free; take` has one outcome from the token: itself. -/
theorem oneOut_freeTake : (mach 𝔸).OneOut freeTake Tok.held :=
  proof_oneOut_freeTake

/-- `free; take` has `Ψ_det` at the token: one outcome in every frame. -/
theorem psiDet_freeTake (D : Finset 𝔸) : (mach 𝔸).psiDet PUnit D freeTake Tok.held := by
  refine psiDet_iff.2 fun g w hj => ?_
  obtain ⟨-, rfl⟩ := join_held hj
  exact oneOut_freeTake

/-- `ret ()` refines `free; take` along frames: `free; take` can take its two steps at once. -/
theorem refNom_ret_freeTake (s : Finset 𝔸) :
    (mach 𝔸).RefNom s (Tree.ret PUnit.unit) freeTake Tok.held :=
  proof_refNom_ret_freeTake s

omit [Infinite 𝔸] in
theorem env_named (G : Finset 𝔸) : (env 𝔸).Named G :=
  proof_env_named G

theorem inv_step {c c' : Tree sig.{u}.R PUnit.{u + 1}} {h h' w w' q : Tok.{u}} {B : Finset 𝔸}
    (hI : Inv c h q) (hj : Join h q w) (hs : (mach 𝔸).Step c w B c' w') (hj' : Join h' q w') :
    Inv c' h' q :=
  proof_inv_step hI hj hs hj'

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem inv_move {c : Tree sig.{u}.R PUnit.{u + 1}} {h w q q' : Tok.{u}} {N : Finset 𝔸}
    {acc : Bool} (hI : Inv c h q) (hm : (env 𝔸).move q N acc q') (hj : Join h q' w) :
    Inv c h q' :=
  proof_inv_move hI hm hj

theorem inv_exits {D B N : Finset 𝔸} {c : Tree sig.{u}.R PUnit.{u + 1}} {h h' : Tok.{u}}
    {q q'' : (env 𝔸).Q} {x : PUnit.{u + 1}}
    (e : (mach 𝔸).AExits (env 𝔸) D c h q B N x h' q'') : Inv c h q → q'' ≠ Tok.held :=
  proof_inv_exits e

theorem inv_runs {D B N : Finset 𝔸} {c c₁ : Tree sig.{u}.R PUnit.{u + 1}} {h h₁ : Tok.{u}}
    {q q₁ : (env 𝔸).Q} (r : (mach 𝔸).ARuns (env 𝔸) D c h q B N c₁ h₁ q₁) :
    Inv c h q → Inv c₁ h₁ q₁ :=
  proof_inv_runs r

/-- The run of `free; take` beside `env` in which the environment takes the token. -/
theorem runs_freeTake (D : Finset 𝔸) :
    (mach 𝔸).ARuns (env 𝔸) D freeTake Tok.held Tok.absent (∅ ∪ ∅) (∅ ∪ ∅) takeT
      Tok.absent Tok.held :=
  proof_runs_freeTake D

/-- `ret ()` does not agree with `free; take` along frames: beside the environment that takes the
token, `free; take` gives the token up and the environment takes it; `ret ()` holds the token,
so the environment cannot move.  `free; take` covers a state that `ret ()` does not. -/
theorem not_agreeNom_ret_freeTake (s : Finset 𝔸) :
    ¬ (mach 𝔸).AgreeNom s (Tree.ret PUnit.unit) freeTake Tok.held :=
  proof_not_agreeNom_ret_freeTake s

/-! ### What is missing: `free; take` can be blocked -/

/-- `free; take` does not have `Ψ_nb` at the token: beside the environment that takes the token it
reaches the state where the token is taken, and there it neither exits nor diverges.  So the
hypothesis `Ψ_nb` of the right side, were it added to (4), would exclude this counterexample. -/
theorem not_psiNb_freeTake (D : Finset 𝔸) : ¬ (mach 𝔸).psiNb PUnit D freeTake Tok.held :=
  proof_not_psiNb_freeTake D

/-- **The statement (4) with `Ψ_det` of the right side only is false.**  In a machine that has all
that the theorems on `≈_∥` ask (equivariant, no invented name, (W1), every action keeps the
frame), and with the names of the trees and of the part known: `ret ()` refines `free; take` along
frames, `ret ()` has `Ψ_nb`, `free; take` has `Ψ_det`, and the two do not agree along frames. -/
theorem det_false (s D : Finset 𝔸) :
    (mach 𝔸).Equivariant ∧ (mach 𝔸).NoInvent ∧ NomSepAlg.W1 𝔸 Tok.{u} ∧
      (∀ a, (mach 𝔸).PersAct a) ∧
      Supports (↑s : Set 𝔸) freeTake.{u} ∧ supp (𝔸 := 𝔸) Tok.held.{u} ⊆ s ∧
      (mach 𝔸).RefNom s (Tree.ret PUnit.unit) freeTake Tok.held ∧
      (mach 𝔸).psiNb PUnit D (Tree.ret PUnit.unit) Tok.held ∧
      (mach 𝔸).psiDet PUnit D freeTake Tok.held ∧
      ¬ (mach 𝔸).AgreeNom s (Tree.ret PUnit.unit) freeTake Tok.held :=
  ⟨mach_equivariant, mach_noInvent, tok_w1, mach_persAct, fun π _ => smul_freeTake π,
    (supp_tok _).subset.trans (Finset.empty_subset _), refNom_ret_freeTake s,
    psiNb_ret D PUnit.unit Tok.held, psiDet_freeTake D, not_agreeNom_ret_freeTake s⟩

end DetCounter

end Machine

end SSA
