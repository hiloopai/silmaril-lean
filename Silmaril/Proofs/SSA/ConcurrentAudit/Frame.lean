module

public import Silmaril.SSA.Krishnaswami.Thread.TEqFrameRun.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRoLaws.Thms

/-! New framing results for Neel Krishnaswami's *ssa-v2*, concurrent model §5.8.
The simulations adapt Krishnaswami's `Thread/TEqFrameRun` from safe cuts to
base trees with a persistent invariant. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.ConcurrentAudit.Proofs

open Nom SepAlg Machine

variable {A W X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {J : Tree S.R X → W → Prop} {E : Env A W} {h f w : W}
  {c c' : Tree S.R X} {D : Finset A}

private theorem split_step (hj : M.PersInv J) (hc : J c h) (j : Join h f w)
    {q : E.Q} {v v' w' : W} {B : Finset A} (before : Join w (E.frame q) v)
    (step : M.Step c v B c' v') (after : Join w' (E.frame q) v') :
    ∃ h', J c' h' ∧ Join h' f w' ∧ Join h ((E.plus f).frame q) v ∧
      Join h' ((E.plus f).frame q) v' := by
  obtain ⟨g, jf, jh⟩ := join_assoc j before
  obtain ⟨h', jh', hc'⟩ := hj.frame hc jh step
  obtain ⟨y, jy, jv⟩ := plus_out jf jh'
  rw [Env.plus_frame jf]
  exact ⟨h', hc', join_cancel jv after ▸ jy, jh, jh'⟩

private theorem unframe_exits (w1 : NomSepAlg.W1 A W) (hj : M.PersInv J)
    {q q' : E.Q} {B N : Finset A} {x : X} {w' : W} (e : M.AExits E D c w q B N x w' q') :
    ∀ {h}, J c h → Join h f w → ∃ h', Join h' f w' ∧ M.AExits (E.plus f) D c h q B N x h' q' := by
  induction e with
  | ret => exact fun _ j => ⟨_, j, .ret _ _ _ _⟩
  | step before st after fresh _ ih =>
    intro h hc j
    obtain ⟨k, hk, jk, b, a⟩ := split_step hj hc j before st after
    obtain ⟨h', j', e⟩ := ih hk jk
    exact ⟨h', j', .step b st a fresh e⟩
  | move mv fit fresh avoid _ ih =>
    intro h hc j
    obtain ⟨g, jf, jh⟩ := join_assoc j fit
    obtain ⟨h', j', e⟩ := ih hc j
    rw [w1 _ _ _ j] at avoid
    rw [← Env.plus_frame jf] at jh
    exact ⟨h', j', .move ⟨mv, g, jf⟩ jh fresh (avoid.mono_right Finset.subset_union_left) e⟩

private def downRel (J : Tree S.R X → W → Prop) (f : W)
    (s t : Finset A × Tree S.R X × W × E.Q) : Prop :=
  ∃ h, Join h f s.2.2.1 ∧ J s.2.1 h ∧ t = (s.1, s.2.1, h, s.2.2.2)

private theorem down (w1 : NomSepAlg.W1 A W) (hj : M.PersInv J) :
    Sys.Sim (M.asys E) (M.asys (E.plus f)) (downRel (E := E) J f) where
  step := by
    rintro ⟨D, c, w, q⟩ _ ⟨_, c', w', _⟩ ⟨h, j, hc, rfl⟩ s
    obtain ⟨v, B, v', before, st, after, fresh, rfl, rfl⟩ := asys_step_iff.mp s
    obtain ⟨k, hk, jk, b, a⟩ := split_step hj hc j before st after
    exact ⟨_, asys_step_iff.mpr ⟨v, B, v', b, st, a, fresh, rfl, rfl⟩, k, jk, hk, rfl⟩
  move := by
    rintro ⟨D, c, w, q⟩ _ acc ⟨_, _, _, q'⟩ ⟨h, j, hc, rfl⟩ s
    obtain ⟨N, v, mv, fit, fresh, avoid, rfl, rfl, rfl⟩ := asys_move_iff.mp s
    obtain ⟨g, jf, jh⟩ := join_assoc j fit
    rw [← Env.plus_frame jf] at jh
    rw [w1 _ _ _ j] at avoid
    exact ⟨acc, _, (asys_move_iff (E := E.plus f)).mpr
      ⟨N, v, ⟨mv, g, jf⟩, jh, fresh, avoid.mono_right Finset.subset_union_left, rfl, rfl, rfl⟩,
      id, h, j, hc, rfl⟩
  bot := by rintro _ _ ⟨_, _, _, rfl⟩ hb; exact hb

private theorem div_up (w1 : NomSepAlg.W1 A W) {q q' : E.Q} (j : Join h f w)
    (fit : E.Fits w q) (sf : supp f ⊆ D) (d : M.ADivAt (E.plus f) D c h q q') :
    M.ADivAt E D c w q q' := by
  obtain ⟨_, _, _, reach, div⟩ := d
  have up := asys_plus_frame (M := M) (Z := X) (E := E) (f := f) w1
  obtain ⟨_, r, rel⟩ := up.reach ⟨_, j, (Env.fits_plus j fit).2, sf, rfl⟩ reach
  have d' := up.div rel div
  obtain ⟨_, _, _, _, rfl⟩ := rel
  exact ⟨_, _, _, r, d'⟩

theorem nb_iff (w1 : NomSepAlg.W1 A W) (hj : M.PersInv J) (hc : J c h) :
    M.psiNb X D c h ↔ M.NbAt D c h := by
  refine ⟨fun nb => (nb _ _ (join_emp _)).2, fun nb f w j => ⟨hj.not_faults hc j, ?_⟩⟩
  intro E _ G q q' sg named known fit _ _ _ _ run
  rw [w1 _ _ _ j, ← Finset.union_assoc] at sg
  have sf := Finset.subset_union_right.trans sg
  obtain ⟨fit', defn⟩ := Env.fits_plus j fit
  obtain ⟨_, r, _, _, _, rfl⟩ := (down w1 hj).reach ⟨h, j, hc, rfl⟩ run.reach
  obtain ⟨B, N, t, k, rr⟩ := aCovers_iff.mp ⟨_, _, _, r⟩
  rcases nb (E.plus f) G q q' (Finset.subset_union_left.trans sg) (named.plus sf)
      known fit' B N t k rr with ⟨_, _, _, _, e⟩ | d
  · obtain ⟨_, _, e'⟩ := e.plus_frame w1 j defn sf
    exact .inl ⟨_, _, _, _, e'⟩
  · exact .inr (aDivAt_iff.mp (div_up w1 j fit sf (aDivAt_iff.mpr d)))

private theorem outcome_frame (w1 : NomSepAlg.W1 A W) {x y : X} {h' w' : W}
    {B C : Finset A} (eq : Res.mk B (x, h) = Res.mk C (y, h')) (j : Join h f w)
    (j' : Join h' f w') (b : Disjoint B D) (d : Disjoint C D) (sf : supp f ⊆ D) :
    Res.mk B (x, w) = Res.mk C (y, w') := by
  have both := Res.mk_join_congr w1 eq b d sf sf (Finset.empty_subset D) j j'
  rw [Finset.empty_union, Finset.empty_union, Res.mk_eq_mk] at both
  obtain ⟨π, same, fix⟩ := both
  refine Res.mk_eq_mk.mpr ⟨π, congrArg (fun z : (X × W) × W => (z.1.1, z.2)) same, fun a ha => ?_⟩
  apply fix
  simp only [supp_prod, Finset.mem_union] at ha ⊢
  exact ha.imp Or.inl id

theorem frame_refinement (w1 : NomSepAlg.W1 A W) (hj : M.PersInv J) (hc : J c h)
    (hr : M.RefNom D c c' h) (j : Join h f w) (sf : supp f ⊆ D) :
    M.RefNom D c c' w := by
  refine ⟨fun E _ G q sub named known fit N q' o ex => ?_,
    fun E _ G q sub named known fit q' cv => ?_, fun E _ G q sub named known fit q' dv => ?_,
    fun E _ G q sub named known fit inf => ?_⟩
  all_goals
    obtain ⟨fit', defn⟩ := Env.fits_plus j fit
    have fg := sf.trans sub
    have named' := named.plus fg
    have dn := down (E := E) (f := f) w1 hj
    have up := asys_plus_frame (M := M) (Z := X) (E := E) (f := f) w1
    have rel : downRel (E := E) J f (G, c, w, q) (G, c, h, q) := ⟨h, j, hc, rfl⟩
  · obtain ⟨B, x, v, e, rfl⟩ := ex
    obtain ⟨k, jk, ek⟩ := unframe_exits w1 hj e hc j
    obtain ⟨C, y, k', e', same⟩ := hr.exits (E.plus f) G q sub named' known fit' N q' _
      ⟨B, x, k, ek, rfl⟩
    obtain ⟨v', j', ev⟩ := e'.plus_frame w1 j defn fg
    exact ⟨C, y, v', ev, outcome_frame w1 same jk j' e.disjoint ev.disjoint
      (fg.trans Finset.subset_union_left)⟩
  · obtain ⟨_, _, _, r⟩ := cv
    obtain ⟨_, r', _, _, _, rfl⟩ := dn.reach rel r
    obtain ⟨_, _, _, t⟩ := hr.covers (E.plus f) G q sub named' known fit' q' ⟨_, _, _, r'⟩
    obtain ⟨_, t', _, _, _, _, rfl⟩ := up.reach ⟨w, j, defn, fg, rfl⟩ t
    exact ⟨_, _, _, t'⟩
  · obtain ⟨_, _, _, r, d⟩ := dv
    obtain ⟨_, r', rel'⟩ := dn.reach rel r
    have d' := dn.div rel' d
    obtain ⟨_, _, _, rfl⟩ := rel'
    exact div_up w1 j fit fg (hr.divAt (E.plus f) G q sub named' known fit' q' ⟨_, _, _, r', d'⟩)
  · exact up.inf ⟨w, j, defn, fg, rfl⟩ (hr.infs (E.plus f) G q sub named' known fit' (dn.inf rel inf))

private theorem leaf (t : Tree S.R X) (ht : t = ⊥ ∨ ∃ x, t = Tree.ret x) :
    M.PersInv (fun c _ => c = t) where
  frame := by
    rintro _ _ _ _ _ _ _ rfl _ step
    rcases ht with rfl | ⟨_, rfl⟩
    · exact (M.not_step_bot step).elim
    · exact (M.not_step_ret step).elim
  move := by
    rintro _ _ _ _ _ _ _ _ _ _ _ rfl _ step
    rcases ht with rfl | ⟨_, rfl⟩
    · exact (M.not_step_bot step).elim
    · exact (M.not_step_ret step).elim
  safe := by
    rintro _ _ _ _ _ _ rfl _ node
    rcases ht with rfl | ⟨_, rfl⟩
    · exact (Tree.bot_ne_node _ _ node).elim
    · exact (Tree.ret_ne_node _ _ _ node).elim

theorem ro_iff (w1 : NomSepAlg.W1 A W) (hj : M.PersInv J) (hc : J c h) :
    M.psiRo X D c h ↔ M.RoAt (D ∪ supp h) c h := by
  refine ⟨fun ro => (ro _ _ (join_emp _)).2, fun ro f w j => ⟨hj.not_faults hc j, ?_⟩⟩
  have lift {t : Tree S.R X} (ht : t = ⊥ ∨ ∃ x, t = Tree.ret x)
      (ag : M.AgreeNom (D ∪ supp h) c t h) : M.AgreeNom (D ∪ supp w) c t w := by
    rw [w1 _ _ _ j, ← Finset.union_assoc]
    obtain ⟨l, r⟩ := agreeNom_iff.mp (ag.mono (Finset.subset_union_left (s₂ := supp f)))
    exact agreeNom_iff.mpr ⟨frame_refinement w1 hj hc l j Finset.subset_union_right,
      frame_refinement w1 (leaf t ht) rfl r j Finset.subset_union_right⟩
  rcases ro with bot | ⟨x, ret⟩
  · exact .inl (lift (.inl rfl) bot)
  · exact .inr ⟨x, lift (.inr ⟨x, rfl⟩) ret⟩

open DetCounter in
theorem det_separates (D : Finset A) :
    (∃ J, (mach A).PersInv J ∧ J takeT Tok.absent) ∧
    (mach A).OneOut takeT Tok.absent ∧ ¬ (mach A).psiDet PUnit D takeT Tok.absent := by
  have op : takeT.{u} = Tree.op aTake := rfl
  have good : (mach A).OneOut takeT Tok.absent := by
    rw [op]
    refine ⟨(fun h => by cases faults_op_iff.mp h), .inr ⟨Res.mk ∅ (PUnit.unit, Tok.held),
      exitsTo_op_iff.mpr ⟨_, rfl, rfl⟩, not_diverges_op, ?_⟩⟩
    intro o e
    obtain ⟨_, s, m⟩ := exitsTo_op_iff.mp e
    cases Option.some.inj s
    exact m
  refine ⟨⟨_, persInv_acts tok_w1 (𝒜 := fun _ => True) (fun a _ => mach_persAct a),
    ⟨fun _ => True, trivial, fun _ _ _ _ _ => ⟨trivial, fun _ => trivial⟩⟩, good.1⟩, good, fun det => ?_⟩
  obtain ⟨_, ⟨d, _⟩ | ⟨_, e, _⟩⟩ := det _ rfl _ _ (join_comm (join_emp Tok.held))
  · exact not_diverges_op (op ▸ d)
  · obtain ⟨_, s, m⟩ := exitsTo_op_iff.mp (op ▸ e)
    cases Option.some.inj s
    exact m

end SSA.ConcurrentAudit.Proofs
