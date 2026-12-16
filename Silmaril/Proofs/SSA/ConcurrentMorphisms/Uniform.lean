module

public import Silmaril.SSA.ConcurrentMorphisms.Uniform.Defs

/-! Align an implementation instruction with the atomic step. -/

public section

namespace SSA.ConcurrentMorphisms.Proofs

open Nom SepAlg Machine Ref.ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X] {M : Machine 𝔸 S W} {N : Machine 𝔸 T W}
  {s : Finset 𝔸} {a : S.Act} {b : T.Act} {h u g w v : W} {y : S.R a}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem room (e : Updates M a h y u) : Room h u := by
  rintro g ⟨w, j⟩
  obtain ⟨v, j', _⟩ := e g w j
  exact ⟨v, j'⟩

theorem framed (e : Updates M a h y u) (fit : ∃ w, Join h g w) : Framed M a h g ∅ y u := by
  obtain ⟨w, j⟩ := fit
  obtain ⟨v, j', st⟩ := e g w j
  exact ⟨w, v, j, step_op_iff.mpr ⟨_, y, st, rfl, Finset.empty_subset _,
    Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, rfl⟩, j'⟩

theorem unique (e : Updates M a h y u) {B : Finset 𝔸} {z : S.R a}
    (st : Framed M a h g B z v) : B = ∅ ∧ z = y ∧ v = u := by
  obtain ⟨_, _, j, st, j'⟩ := st
  obtain ⟨_, vj, raw⟩ := e _ _ j
  obtain ⟨_, _, step, mem, sub, _, _, ret⟩ := step_op_iff.mp st
  rw [← Option.some.inj (raw.symm.trans step)] at mem
  obtain ⟨eq, empty⟩ := res_eq_empty mem sub
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact ⟨empty, Tree.ret_inj ret, join_cancel j' vj⟩

theorem localAct (H : ∀ h, M.step a h ≠ none → ∃ x u, Updates M a h x u) : M.LocalAct a where
  safe hs j := by
    obtain ⟨_, _, e⟩ := H _ hs
    obtain ⟨_, _, raw⟩ := e _ _ j
    rw [raw]
    exact Option.some_ne_none _
  frame hs j st mem sub _ _ := by
    obtain ⟨_, _, e⟩ := H _ hs
    obtain ⟨_, j', raw⟩ := e _ _ j
    rw [← Option.some.inj (raw.symm.trans st)] at mem
    obtain ⟨_, rfl⟩ := Prod.mk.inj (res_eq_empty mem sub).1
    exact ⟨_, j'⟩
  move hs j st mem sub _ _ endJoin other _ := by
    obtain ⟨_, _, e⟩ := H _ hs
    obtain ⟨_, j', raw⟩ := e _ _ j
    rw [← Option.some.inj (raw.symm.trans st)] at mem
    obtain ⟨eq, rfl⟩ := res_eq_empty mem sub
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain rfl := join_cancel endJoin j'
    obtain ⟨_, j'', next⟩ := e _ _ other
    exact ⟨_, _, j'', next, rfl⟩

private theorem fits {B : Finset 𝔸} (m : Framed M a h g B y u) : ∃ w, Join h g w :=
  let ⟨w, _, j, _⟩ := m
  ⟨w, j⟩

theorem path_room {c : Tree S.R X} {x : X} (p : Path M s c h x v) : Room h v := by
  induction p with
  | last _ _ st _ => exact room st
  | more _ _ st _ _ ih => exact fun g h => ih g (room st g h)

/-- Once the specification has stepped, the implementation can finish
beside its final part. No later instruction changes the result. -/
private theorem finish_path {c : Tree S.R X} {x : X} (p : Path M s c h x v)
    (known : supp v ⊆ s) : Reduces M N s c h (Tree.ret x) v := by
  induction p with
  | last _ _ st finish =>
    refine .fold (.erase (room st) known ?_)
    intro g B z t _ m
    obtain ⟨rfl, rfl, rfl⟩ := unique st m
    rw [finish]
    exact ⟨rfl, .fold .done⟩
  | more _ _ st _ next ih =>
    refine .fold (.erase (fun g h => path_room next g (room st g h)) known ?_)
    intro g B z t _ m
    obtain ⟨rfl, rfl, rfl⟩ := unique st m
    exact ⟨rfl, ih known⟩

private theorem forward {c : Tree S.R (T.R b)} {x : T.R b} (p : Path M s c h x v)
    (e : Updates N b u x v) (known : supp u ⊆ s) (fit : Room h u) :
    Reduces M N s c h (Tree.op b) u := by
  induction p with
  | last _ _ st finish =>
    rw [← Tree.bind_ret (Tree.op b)]
    refine .fold (.pair fit known (fun π _ z => Tree.smul_ret π z) ?_)
    intro g B z t _ m
    obtain ⟨rfl, rfl, rfl⟩ := unique st m
    rw [finish]
    exact ⟨_, _, framed e (fit g (fits m)), .fold .done⟩
  | more _ _ st matchable next ih =>
    rcases matchable with delay | now
    · refine .fold (.erase fit known ?_)
      intro g B z t _ m
      obtain ⟨rfl, rfl, rfl⟩ := unique st m
      exact ⟨rfl, ih e (fun g h => fit g (delay g h))⟩
    · rw [← Tree.bind_ret (Tree.op b)]
      refine .fold (.pair fit known (fun π _ z => Tree.smul_ret π z) ?_)
      intro g B z t _ m
      obtain ⟨rfl, rfl, rfl⟩ := unique st m
      refine ⟨_, _, framed e (fit g (fits m)), ?_⟩
      rw [Finset.union_empty]
      exact finish_path next now

private theorem backward {c : Tree S.R (T.R b)} {x : T.R b} (p : Path M s c h x v)
    (e : Updates N b u x v) (fit : Room u h) : Reduces N M s (Tree.op b) u c h := by
  induction p with
  | last kh sk st finish =>
    rw [← Tree.bind_ret (Tree.op b)]
    refine .fold (.pair fit kh sk ?_)
    intro g B z t _ m
    obtain ⟨rfl, rfl, rfl⟩ := unique e m
    refine ⟨_, _, framed st (fit g (fits m)), ?_⟩
    rw [finish]
    exact .fold .done
  | more _ sk st _ _ ih =>
    have rest := ih e (fun g h => room st g (fit g h))
    exact .fold (.insert sk (fun g h => ⟨_, _, framed st (fit g h), rest⟩))

theorem atomic {c : Tree S.R (T.R b)} {x : T.R b} (p : Path M s c h x u)
    (e : Updates N b h x u) :
    Reduces M N s c h (Tree.op b) h ∧ Reduces N M s (Tree.op b) h c h := by
  have kh : supp h ⊆ s := by cases p <;> assumption
  exact ⟨forward p e kh (fun _ t => t), backward p e (fun _ t => t)⟩

private theorem step_unique {k : S.R a → Tree S.R X}
    (raw : M.step a w = some {Res.mk ∅ (y, v)})
    {B : Finset 𝔸} {c : Tree S.R X} (st : M.Step (Tree.node a k) w B c u) :
    B = ∅ ∧ c = k y ∧ u = v := by
  obtain ⟨_, _, step, mem, sub, _, _, rfl⟩ := st.node_inv
  rw [← Option.some.inj (raw.symm.trans step)] at mem
  obtain ⟨eq, empty⟩ := res_eq_empty mem sub
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact ⟨empty, rfl, rfl⟩

theorem collapse_node {k : S.R a → Tree S.R X} (support : FunSupports (↑s : Set 𝔸) k)
    (raw : M.step a w = some {Res.mk ∅ (y, v)}) {O : Set (Res 𝔸 (X × W))}
    (tail : collapse M (k y) v = some O) : collapse M (Tree.node a k) w = some O := by
  have hs : Supports (↑(supp a ∪ s) : Set 𝔸) (Tree.node a k) := by
    rw [Tree.node_eq_bind, Finset.coe_union]
    exact Tree.supports_bind (Tree.supports_op (supp_supports a)) support
  have step : M.Step (Tree.node a k) w ∅ (k y) v := Step.node_empty hs raw rfl
  have exits (o) : M.ExitsTo (Tree.node a k) w o ↔ M.ExitsTo (k y) v o := by
    constructor
    · rintro ⟨B, x, t, run, rfl⟩
      obtain ⟨_, _, _, _, st, rest, rfl⟩ := exits_node run
      obtain ⟨rfl, rfl, rfl⟩ := step_unique raw st
      exact ⟨_, _, _, rest, by rw [Finset.empty_union]⟩
    · rintro ⟨B, x, t, run, rfl⟩
      exact ⟨_, _, _, .step step run, by rw [Finset.empty_union]⟩
  obtain ⟨⟨hf, hd, o, success⟩, rfl⟩ := collapse_some.mp tail
  refine collapse_some.mpr ⟨⟨?_, ?_, o, (exits o).mpr success⟩, Set.ext fun z => (exits z).symm⟩
  · intro bad
    rcases faults_node bad with no | ⟨_, _, _, st, later⟩
    · rw [raw] at no
      cases no
    obtain ⟨_, rfl, rfl⟩ := step_unique raw st
    exact hf later
  · intro bad
    obtain ⟨_, _, _, st, later⟩ := diverges_node bad
    obtain ⟨_, rfl, rfl⟩ := step_unique raw st
    exact hd later

theorem collapse_path {c : Tree S.R X} {x : X} (p : Path M s c h x u) (j : Join h g w) :
    ∃ v, Join u g v ∧ collapse M c w = some {Res.mk ∅ (x, v)} := by
  induction p generalizing w with
  | last _ sk st finish =>
    obtain ⟨v, j', raw⟩ := st g _ j
    refine ⟨v, j', ?_⟩
    rw [← Tree.node_eq_bind]
    exact collapse_node sk raw (by rw [finish, collapse_return])
  | more _ sk st _ _ ih =>
    obtain ⟨_, j', raw⟩ := st g _ j
    obtain ⟨v, j'', tail⟩ := ih j'
    exact ⟨v, j'', by rw [← Tree.node_eq_bind]; exact collapse_node sk raw tail⟩

theorem unblocked_ret {x : X} : ¬ M.Blocked (Tree.ret x) w := by
  rintro ⟨_, _, _, _, reach, eq, _⟩
  cases reach with
  | refl => exact Tree.ret_ne_node _ _ _ eq
  | step st _ =>
    obtain ⟨_, _, _, _, e, _⟩ := st
    exact Tree.ret_ne_node _ _ _ e

theorem unblocked_node {k : S.R a → Tree S.R X} (raw : M.step a w = some {Res.mk ∅ (y, v)})
    (tail : ¬ M.Blocked (k y) v) : ¬ M.Blocked (Tree.node a k) w := by
  rintro ⟨_, _, b, _, reach, eq, blocked⟩
  cases reach with
  | refl =>
    have e := Tree.node_act_inj eq
    subst b
    rw [raw, Option.some.injEq] at blocked
    exact Set.singleton_ne_empty _ blocked
  | step st later =>
    obtain ⟨_, rfl, rfl⟩ := step_unique raw st
    exact tail ⟨_, _, _, _, later, eq, blocked⟩

theorem unblocked_path {c : Tree S.R X} {x : X} (p : Path M s c h x u) (j : Join h g w) :
    ¬ M.Blocked c w := by
  induction p generalizing w with
  | last _ _ st finish =>
    obtain ⟨_, _, raw⟩ := st g _ j
    rw [← Tree.node_eq_bind]
    exact unblocked_node raw (by rw [finish]; exact unblocked_ret)
  | more _ _ st _ _ ih =>
    obtain ⟨_, j', raw⟩ := st g _ j
    rw [← Tree.node_eq_bind]
    exact unblocked_node raw (ih j')

open scoped Pointwise

theorem total_of_singletons {c : Tree S.R X} {P : Set W} {Q : Set (X × W)}
    (post : Supports (↑s : Set 𝔸) Q)
    (run : ∀ h ∈ P, ∀ g w, Join h g w → ∃ x u v, Join u g v ∧
      collapse M c w = some {Res.mk ∅ (x, v)} ∧ ¬ M.Blocked c w ∧ (x, u) ∈ Q) : M.TripleTotal c P Q := by
  constructor
  · intro h pre g w j
    obtain ⟨x, u, v, j', col, _, ok⟩ := run h pre g w j
    obtain ⟨⟨nf, _⟩, results⟩ := collapse_some.mp col
    refine ⟨nf, fun B z v' exit => ?_⟩
    have mem : Res.mk B (z, v') ∈ {o | M.ExitsTo c w o} := ⟨_, _, _, exit, rfl⟩
    rw [← results] at mem
    exact ⟨∅, x, u, v, mem, Finset.disjoint_empty_left _, ⟨s, post, Finset.disjoint_empty_left _⟩, j', ok⟩
  · intro h pre g w j
    obtain ⟨_, _, _, _, col, nb, _⟩ := run h pre g w j
    exact ⟨(collapse_some.mp col).1.2.1, nb⟩

theorem tripleTotal {c : Tree S.R X} {P : Set W} {Q : Set (X × W)}
    (post : Supports (↑s : Set 𝔸) Q)
    (run : ∀ h ∈ P, ∃ t x u, Path M t c h x u ∧ (x, u) ∈ Q) : M.TripleTotal c P Q := by
  refine total_of_singletons post (fun h pre g w j => ?_)
  obtain ⟨_, x, u, path, ok⟩ := run h pre
  obtain ⟨v, j', col⟩ := collapse_path path j
  exact ⟨x, u, v, j', col, unblocked_path path j, ok⟩

end SSA.ConcurrentMorphisms.Proofs
