module

public import Silmaril.SSA.Krishnaswami.Thread.PoolResume.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolRename.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSeq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unret.proof_eq_of_empty {σ τ : Cfg 𝔸 S W Fml Z} (h : Unret ∅ σ τ) : τ = σ := by
  have hp : τ.pool = σ.pool :=
    FMap.ext_val (funext fun a => (h.same a (Finset.notMem_empty a)).1)
  have ho : τ.out = σ.out :=
    FMap.ext_val (funext fun a => (h.same a (Finset.notMem_empty a)).2)
  obtain ⟨T, pool, tok, out, rest⟩ := σ
  obtain ⟨T', pool', tok', out', rest'⟩ := τ
  obtain rfl : T' = T := h.tbl
  obtain rfl : rest' = rest := h.rest
  obtain rfl : tok' = tok := h.tok
  obtain rfl : pool' = pool := hp
  obtain rfl : out' = out := ho
  rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem PRel.proof_cont_func {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {σ₁ : Cfg 𝔸 S W Fml Z}
    {ρ ρ' : Cfg 𝔸 S W Fml Y} (h : PRel (Cont d) NoRes σ₁ ρ) (h' : PRel (Cont d) NoRes σ₁ ρ') :
    ρ' = ρ := by
  have hp : ρ'.pool = ρ.pool := FMap.ext_val (funext fun a => by
    rcases h.pool a with ⟨e, e'⟩ | ⟨x, y, ex, ey, hx, hp⟩
    · rw [e', h'.pool.none_left e]
    · obtain ⟨y', ey', hx', hp'⟩ := h'.pool.left ex
      rw [ey, ey']
      exact congrArg some (Prod.ext ((show y'.1 = Tree.bind x.1 d from hx').trans
        (show y.1 = Tree.bind x.1 d from hx).symm) (hp'.trans hp.symm)))
  have ho : ρ'.out = ρ.out := FMap.ext_val (funext fun a => by
    rcases h.out a with ⟨e, e'⟩ | ⟨x, y, ex, ey, hx, hp⟩
    · rw [e', h'.out.none_left e]
    · exact hx.elim)
  obtain ⟨T, pool, tok, out, rest⟩ := ρ
  obtain ⟨T', pool', tok', out', rest'⟩ := ρ'
  obtain rfl : T' = T := h'.tbl.trans h.tbl.symm
  obtain rfl : rest' = rest := h'.rest.trans h.rest.symm
  obtain rfl : tok' = tok := h'.tok.trans h.tok.symm
  obtain rfl : pool' = pool := hp
  obtain rfl : out' = out := ho
  rfl

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

section Resume

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {F : E.Q → Prop}
  {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_reach_resume_iff :
    (sys M sem (E.resume M sem d F)).Reach v v' ↔ (W3r M sem E d).joined.Reach v v' := by
  rw [sys_resume]
  exact Sys3.reach_apart_iff

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_div_resume_iff :
    (sys M sem (E.resume M sem d F)).Div v ↔
      ((W3r M sem E d).apart fun v => F v.2.2.2.2).Div v := by
  rw [sys_resume]
  exact Iff.rfl

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_inf_resume_iff :
    (sys M sem (E.resume M sem d F)).Inf v ↔
      ((W3r M sem E d).apart fun v => F v.2.2.2.2).Inf v := by
  rw [sys_resume]
  exact Iff.rfl

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_w3r_keep (F : E.Q → Prop)
    (s s' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q))
    (hs : F s.2.2.2.2) (h : (W3r M sem E d).a s s' ∨ (W3r M sem E d).b s s') :
    F s'.2.2.2.2 := by
  rcases h with ha | hb
  · have ha' : EStep M sem (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => x.2.1) s s' := ha
    cases ha' with
    | mk _ _ _ => exact hs
  · have hb' : EMove sem (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => x.2.1)
        (RsThr M sem E d) s s' := hb
    cases hb' with
    | mk _ hm _ _ _ =>
      cases hm with
      | thr _ hb =>
        cases hb with
        | mk _ _ => exact hs
      | resume _ _ _ => exact hs

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_w3r_move {acc : Bool}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : (W3r M sem E d).m s acc s') : ∃ B N l, E.move s.2.2.2.2 B N l acc s'.2.2.2.2 := by
  have h' : EMove sem (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => x.2.1)
      (fun x B N l x' => ∃ l₀, LRel NoRes l l₀ ∧ BsEnv sem E x B N l₀ acc x') s s' := h
  cases h' with
  | mk _ hm _ _ _ =>
    obtain ⟨l₀, -, hm⟩ := hm
    cases hm with
    | env hmE _ _ _ => exact ⟨_, _, _, hmE⟩
    | take hmE _ _ _ => exact ⟨_, _, _, hmE⟩

omit [Nominal 𝔸 Z] in
theorem FRel.proof_q_eq {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : FRel M sem E d u v) :
    v.2.2.2.2 = u.2.2 := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨ρ₁, -, hJ, -⟩ := h
  cases hJ
  rfl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
theorem BRel.proof_q_eq {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : BRel sem E d v u) :
    u.2.2 = v.2.2.2.2 := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨τ₁, ρ₁, -, -, hJ, -⟩ := h
  cases hJ
  rfl

omit [Nominal 𝔸 Z] in
theorem FRel.proof_end_inv {D' D₁ : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {q' : E.Q}
    {σ₁ : Cfg 𝔸 S W Fml Z} {x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (h : FRel M sem E d (D', σ', q') (D₁, σ₁, x')) (he : σ'.pool.dom = ∅) :
    σ₁.pool.dom = ∅ ∧
      ∀ (D₂ : Finset 𝔸) (u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q),
        BRel sem E d (D₂, σ₁, x') u₂ → u₂.2 = (σ', q') := by
  obtain ⟨ρ₁, hP, hJ, -⟩ := h
  cases hJ with
  | @mk _ _ _ _ σ₂ g₁ _ hsp hside hfit hsub hids =>
    have he₁ : σ₁.pool.dom = ∅ := by
      rw [← hP.pool.dom_eq]
      exact Finset.subset_empty.1 (he ▸ hsp.pool_sub_left)
    refine ⟨he₁, ?_⟩
    rintro D₂ ⟨D₃, σ'', q''⟩ ⟨τ₁, ρ, hU, hP₂, hJ₂, -⟩
    have ho : σ₁.out.dom = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => by
      obtain ⟨y, hy⟩ := FMap.mem_dom_iff.1 ha
      obtain ⟨y', -, hx, -⟩ := hP.out.left hy
      exact hx
    have hU' : Unret ∅ σ₁ τ₁ := ho ▸ hU
    obtain rfl := hU'.proof_eq_of_empty
    obtain rfl : ρ = ρ₁ := PRel.proof_cont_func hP hP₂
    cases hJ₂ with
    | mk hsp₂ _ _ _ _ =>
      obtain rfl := hsp₂.func hsp
      rfl

end Resume

section Core

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D : Finset 𝔸}
  {σ₁ σ₁' : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
  {u u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

omit [Nominal 𝔸 Z] in
theorem proof_seq_reach (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hR : FRel M sem E d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach u u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ u₂'.2.2 = u'.2.2 := by
  obtain ⟨⟨D₁, σ₁₁, x'⟩, hr₁, hF'⟩ := (resume_split hW).reach hR hr
  have hc : Covers M sem (E.resume M sem d fun _ => False) D σ₁ x x' :=
    ⟨D₁, σ₁₁, proof_reach_resume_iff.2 hr₁⟩
  obtain ⟨D₂, σ₁₂, hr₂⟩ := hle.covers x' hc
  obtain ⟨u₂', hr₃, hB₃⟩ := (resume_merge hW hM).reach hB (proof_reach_resume_iff.1 hr₂)
  exact ⟨u₂', hr₃, hB₃.proof_q_eq.trans hF'.proof_q_eq⟩

omit [Nominal 𝔸 Z] in
theorem proof_seq_ends (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hR : FRel M sem E d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {q' : E.Q}
    (hr : (sys M sem E).Reach u (D', σ', q')) (he : σ'.pool.dom = ∅) :
    ∃ D'', (sys M sem E).Reach u₂ (D'', σ', q') := by
  obtain ⟨⟨D₁, σ₁₁, x'⟩, hr₁, hF'⟩ := (resume_split hW).reach hR hr
  obtain ⟨he₁, hinv⟩ := hF'.proof_end_inv he
  have hends : Ends M sem (E.resume M sem d fun _ => False) D σ₁ x σ₁₁ x' :=
    ⟨he₁, D₁, proof_reach_resume_iff.2 hr₁⟩
  obtain ⟨-, D₂, hr₂⟩ := hle.ends _ _ hends
  obtain ⟨⟨D₃, σ'', q''⟩, hr₃, hB₃⟩ := (resume_merge hW hM).reach hB (proof_reach_resume_iff.1 hr₂)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinv D₂ _ hB₃)
  exact ⟨D₃, hr₃⟩

omit [Nominal 𝔸 Z] in
theorem proof_seq_infs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hR : FRel M sem E d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    (hi : (sys M sem E).Inf u) : (sys M sem E).Inf u₂ := by
  have h₁ : (W3r M sem E d).joined.Inf (D, σ₁, x) := (resume_split hW).inf hR hi
  have h₂ : Infs M sem (E.resume M sem d fun _ => False) D σ₁ x :=
    proof_inf_resume_iff.2 (Sys3.inf_apart_false_iff.2 h₁)
  have h₃ := proof_inf_resume_iff.1 (hle.infs h₂)
  exact (resume_merge hW hM).inf hB (Sys3.inf_apart_false_iff.1 h₃)

omit [Nominal 𝔸 Z] in
theorem proof_seq_div (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (F : E.Q → Prop)
    (hle : PoolLe M sem (E.resume M sem d F) D σ₁ σ₁' x)
    (hR : FRel M sem E d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach u u') (hFu : F u'.2.2)
    (hd : (sys M sem E).Div u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ F u₂'.2.2 ∧ (sys M sem E).Div u₂' := by
  obtain ⟨v', hr₁, hF'⟩ := (resume_split hW).reach hR hr
  have hd₁ : (W3r M sem E d).joined.Div v' := (resume_split hW).div hF' hd
  have hFv' : F v'.2.2.2.2 := by
    rw [hF'.proof_q_eq]
    exact hFu
  have hkeep := proof_w3r_keep (M := M) (sem := sem) (d := d) F
  have hkeepS : ∀ s s', (W3r M sem E d).joined.SReach s s' → F s.2.2.2.2 → F s'.2.2.2.2 := by
    intro s s' hs hF
    induction hs with
    | refl => exact hF
    | tail _ ht ih => exact hkeep _ _ ih ht
  have hnomark : ∀ s s', ¬ (W3r M sem E d).m s true s' := fun s s' hm => by
    obtain ⟨B, N, l, hmE⟩ := proof_w3r_move hm
    exact hmk _ _ _ _ _ hmE
  have hstuck' : ∀ s acc s', F s.2.2.2.2 → ¬ (W3r M sem E d).m s acc s' :=
    fun s acc s' hF hm => by
      obtain ⟨B, N, l, hmE⟩ := proof_w3r_move hm
      exact hstuck _ hF _ _ _ _ _ hmE
  rcases Sys3.div_cases (fun v => F v.2.2.2.2) hd₁ with ⟨s', hs, hdiv⟩ | ⟨s', hs, hbot⟩ | hinf
  · -- the first pool diverges
    have hFs := hkeepS _ _ hs hFv'
    obtain ⟨D₁, σ₁₁, x'⟩ := s'
    have hda : DivAt M sem (E.resume M sem d F) D σ₁ x x' :=
      ⟨D₁, σ₁₁, proof_reach_resume_iff.2 (hr₁.trans hs.reach), proof_div_resume_iff.2 hdiv⟩
    obtain ⟨D₂, σ₁₂, hr₂, hd₂⟩ := hle.divAt x' hda
    obtain ⟨u₂', hr₃, hB₃⟩ := (resume_merge hW hM).reach hB (proof_reach_resume_iff.1 hr₂)
    refine ⟨u₂', hr₃, ?_, (resume_merge hW hM).div hB₃
      (Sys3.div_joined_of_apart (proof_div_resume_iff.1 hd₂))⟩
    rw [hB₃.proof_q_eq]
    exact hFs
  · -- a thread that goes on is at `⊥`
    have hFs := hkeepS _ _ hs hFv'
    obtain ⟨D₁, σ₁₁, x'⟩ := s'
    have hc : Covers M sem (E.resume M sem d F) D σ₁ x x' :=
      ⟨D₁, σ₁₁, proof_reach_resume_iff.2 (hr₁.trans hs.reach)⟩
    obtain ⟨D₂, σ₁₂, hr₂⟩ := hle.covers x' hc
    obtain ⟨u₂', hr₃, hB₃⟩ := (resume_merge hW hM).reach hB (proof_reach_resume_iff.1 hr₂)
    refine ⟨u₂', hr₃, ?_, (resume_merge hW hM).div hB₃
      (Sys.Div.of_bot (S := (W3r M sem E d).joined) (Or.inr hbot))⟩
    rw [hB₃.proof_q_eq]
    exact hFs
  · -- the threads that go on step for ever
    have hi : ((W3r M sem E d).apart fun v => F v.2.2.2.2).Inf v' :=
      Sys3.inf_apart_of_infB hkeep hFv' hinf
    have hi₀ : Infs M sem (E.resume M sem d F) D σ₁ x :=
      proof_inf_resume_iff.2 (Sys.Inf.of_reach (Sys3.reach_apart_iff.2 hr₁) hi)
    have hi₂ := proof_inf_resume_iff.1 (hle.infs hi₀)
    obtain ⟨s₁, hr₂, hFs₁, hi₃⟩ := Sys3.inf_apart_reach hnomark hi₂
    have hd₃ : (W3r M sem E d).joined.Div s₁ := Sys3.div_of_inf_apart hkeep hstuck' hFs₁ hi₃
    obtain ⟨u₂', hr₃, hB₃⟩ := (resume_merge hW hM).reach hB hr₂
    refine ⟨u₂', hr₃, ?_, (resume_merge hW hM).div hB₃ hd₃⟩
    rw [hB₃.proof_q_eq]
    exact hFs₁

end Core

section Left

variable {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R Z}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}

omit [Nominal 𝔸 Z] in
theorem proof_seq_start {E : Env 𝔸 W Fml Y} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (htD : t ∈ D)
    (hF : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q)) :
    ∃ g₁ : Part 𝔸 W Fml,
      BigJoin (((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil).part (E.part q))
        ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil).slots g₁ ∧
      Fits sem (Cfg.one T t c p o) g₁ ∧
      (Good M sem D (Cfg.one T t (Tree.bind c d) p o) (E.part q) →
        FRel M sem E d (D, Cfg.one T t (Tree.bind c d) p o, q)
          (D, Cfg.one T t c p o, ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil,
            g₁, q))) ∧
      ∀ c' : Tree (thrSigF 𝔸 Fml S).R Z,
        BRel sem E d (D, Cfg.one T t c' p o,
          ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil, g₁, q))
          (D, Cfg.one T t (Tree.bind c' d) p o, q) := by
  have ht : (Cfg.one T t (Tree.bind c d) p o : Cfg 𝔸 S W Fml Y).pool.val t =
      some (Tree.bind c d, p) := FMap.val_single_self _ _
  have hk : (Cfg.one T t (Tree.bind c d) p o : Cfg 𝔸 S W Fml Y).tok.val t = o :=
    tokOne_val_self t o
  obtain ⟨g₁, hside, hfit₁, hrest⟩ := replace_start ht hF
  simp only [hk] at hfit₁ hrest
  have e : ∀ c'' : Tree (thrSigF 𝔸 Fml S).R Y,
      (Cfg.one T t (Tree.bind c d) p o).setThr t c'' p = Cfg.one T t c'' p o := by
    intro c''
    have e₁ : (FMap.single t (Tree.bind c d, p)).insert t (c'', p) = FMap.single t (c'', p) :=
      FMap.ext_val (funext fun a => by
        by_cases ha : a = t
        · subst ha
          simp
        · simp [ha])
    simp [Cfg.one, Cfg.setThr, e₁]
  have hrest' : ∀ c'' : Tree (thrSigF 𝔸 Fml S).R Y,
      Split (Cfg.one T t c'' p o) (Cfg.one T t c'' p o)
        ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil) ∧
      Fits sem (Cfg.one T t c'' p o) (E.part q) := fun c'' => by
    have h := hrest c''
    rw [e c''] at h
    exact h
  have hids' : ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil).pool.dom ∪
      ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil).out.dom ⊆ D := by
    intro a ha
    simp [Cfg.one, Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, FMap.dom_erase] at ha
  have hone : ∀ c'' : Tree (thrSigF 𝔸 Fml S).R Z,
      (Cfg.one T t c'' p o : Cfg 𝔸 S W Fml Z).pool.dom ∪
        (Cfg.one T t c'' p o : Cfg 𝔸 S W Fml Z).out.dom ⊆ D := by
    intro c'' a ha
    simp only [Cfg.one, FMap.dom_single, FMap.dom_empty, Finset.union_empty,
      Finset.mem_singleton] at ha
    exact ha ▸ htD
  have hP : ∀ c'' : Tree (thrSigF 𝔸 Fml S).R Z,
      PRel (Cont d) NoRes (Cfg.one T t c'' p o) (Cfg.one T t (Tree.bind c'' d) p o) :=
    fun c'' => ⟨rfl, rfl, MRel.single t ⟨rfl, rfl⟩, MRel.empty, rfl⟩
  refine ⟨g₁, hside, (hP c).fits_iff.1 hfit₁, fun hG => ?_, fun c' => ?_⟩
  · exact ⟨_, hP c, JRel.mk (hrest' _).1 hside hF (Finset.Subset.refl _) hids',
      Finset.Subset.refl _, fun _ _ => Finset.subset_union_left, hG, hone c⟩
  · exact ⟨Cfg.one T t c' p o, _, Unret.refl _, hP c',
      JRel.mk (hrest' _).1 hside (hrest' _).2 (Finset.Subset.refl _) hids', hone c'⟩

theorem Le.proof_bind_left (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (h : Le M sem D c c' p)
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (Tree.bind c d) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D (Tree.bind c' d) p) :
    LeS M sem Sp D (Tree.bind c d) (Tree.bind c' d) p := by
  refine ⟨hs, hs', showsLeS_iff.2 fun E _ D₁ q t T o hD hK hSp hF => ?_⟩
  obtain ⟨g₁, hside, hfit₁, hFR, hBR⟩ := proof_seq_start (M := M) (D := D₁) (d := d) (c := c) hK.id hF
  have hG : Good M sem D₁ (Cfg.one T t (Tree.bind c d) p o) (E.part q) :=
    good_one_of_safeD hs hD hSp hF
  have hR := hFR hG
  -- the names of the state of the environment that goes on are known
  have hK₁ : Known E D₁ (Cfg.one T t (Tree.bind c d) p o) q :=
    hK.known (hs.supports.mono (Finset.coe_subset.2 hD))
  have hσ₂ : Supports (↑D₁ : Set 𝔸)
      ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr hK₁.pool (Finset.mem_coe.2 hK.id)) (Finset.mem_coe.2 hK.id))
      Tbl.supports_nil
  have hg₁ : Supports (↑D₁ : Set 𝔸) g₁ := Cfg.supports_prod hσ₂
    (supports_iff_supp.2 (hK.env.supp_part (Finset.Subset.refl _) hK.state)) hside
  have hle : ∀ F : E.Q → Prop, (∀ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) → ∀ q, F q → F (π • q)) →
      PoolLe M sem (E.resume M sem d F) D₁ (Cfg.one T t c p o) (Cfg.one T t c' p o)
        ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil, g₁, q) :=
    fun F hFπ => showsLe_iff.1 h.shows (E.resume M sem d F) D₁ _ t T o hD
      ⟨hK.env.resume hW hM hE hI hsem hd (hsd.trans hD) hFπ, hK.id, hK.tbl, hK.part,
        hK.tok, supports_pair hσ₂ (supports_pair hg₁ hK.state)⟩ hfit₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro σ' q' ⟨he, D', hr⟩
    obtain ⟨D'', hr'⟩ := proof_seq_ends hW hM (hle (fun _ => False) fun _ _ _ h => h) hR (hBR c') hr he
    exact ⟨he, D'', hr'⟩
  · rintro q' ⟨D', σ', hr⟩
    obtain ⟨⟨D'', σ'', q''⟩, hr', rfl⟩ :=
      proof_seq_reach hW hM (hle (fun _ => False) fun _ _ _ h => h) hR (hBR c') hr
    exact ⟨D'', σ'', hr'⟩
  · rintro q' ⟨D', σ', hr, hd'⟩
    -- beside `E`, which may halt at `q'`, renamed
    let H : E.Q → Prop := fun q₁ => ∃ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) ∧ q₁ = π • q'
    have hH : ∀ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) → ∀ q₁, H q₁ → H (π • q₁) := by
      rintro π hπ _ ⟨ρ, hρ, rfl⟩
      exact ⟨π * ρ, fun a ha => by
        rw [FinPerm.mul_apply, hρ a ha, hπ a ha], (mul_smul π ρ q').symm⟩
    have hHq' : H q' := ⟨1, fun _ _ => rfl, (one_smul _ q').symm⟩
    obtain ⟨b, hb, hr₀⟩ := halt_reach (H := H) hr hHq'
    have hd₀ : (sys M sem (E.halt H)).Div (D', σ', (q', true)) := halt_div true hd'
    obtain ⟨g₁h, hsideh, hfit₁h, hFRh, hBRh⟩ :=
      proof_seq_start (M := M) (D := D₁) (E := E.halt H) (q := (q, b)) (d := d) (c := c) hK.id hF
    have hNh := hK.env.halt hH
    have hqb : Supports (X := (E.halt H).Q) (↑D₁ : Set 𝔸) (q, b) := fun π hπ =>
      Prod.ext (hK.state π hπ) rfl
    have hg₁h : Supports (↑D₁ : Set 𝔸) g₁h := Cfg.supports_prod hσ₂
      (supports_iff_supp.2 (hNh.supp_part (Finset.Subset.refl _) hqb)) hsideh
    obtain ⟨⟨D'', σ'', q''⟩, hr', hF', hd''⟩ := proof_seq_div (E := E.halt H) hW hM
      (fun x => x.2 = true ∧ H x.1)
      (showsLe_iff.1 h.shows ((E.halt H).resume M sem d _) D₁ _ t T o hD
        ⟨hNh.resume hW hM hE hI hsem hd (hsd.trans hD)
          (fun π hπ x hx => ⟨hx.1, hH π hπ _ hx.2⟩), hK.id, hK.tbl, hK.part,
          hK.tok, supports_pair hσ₂ (supports_pair hg₁h hqb)⟩ hfit₁h)
      (hFRh hG) (hBRh c')
      (fun _ _ _ _ _ hm => Bool.noConfusion hm.2.1)
      (fun x hx _ _ _ _ _ hm => Bool.noConfusion (hx.1.symm.trans hm.1))
      hr₀ ⟨rfl, hHq'⟩ hd₀
    obtain ⟨q₁, b₁⟩ := q''
    obtain ⟨rfl, π, hπ, rfl⟩ : b₁ = true ∧ H q₁ := hF'
    obtain ⟨_, hr'', rfl⟩ := (halt_sim H).reach
      (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hr'
    exact DivAt.rename hE hsem (hK.known (hs'.supports.mono (Finset.coe_subset.2 hD))) hπ
      ⟨D'', σ'', hr'', (halt_sim H).div (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hd''⟩
  · exact proof_seq_infs hW hM (hle (fun _ => False) fun _ _ _ h => h) hR (hBR c')

end Left

end Pool

end SSA
