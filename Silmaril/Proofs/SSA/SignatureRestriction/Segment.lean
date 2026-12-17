module

public import Silmaril.SSA.SignatureRestriction.Segment.Defs
public import Silmaril.SSA.SignatureRestriction.Safety.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqLaws.Thms

/-!
# Equality at a type under a change of signature

Neel Krishnaswami's equality tests both first segments beside every named
environment, then the continuations of matched thread nodes. The proofs
here allow the signature map to identify model actions.
-/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom SepAlg Machine
open scoped ProdAlg

universe u

variable {𝔸 W F X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 F] [Nominal 𝔸 X] {S U : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)
  {M : Machine 𝔸 U W} {sem : F → Set (Part 𝔸 W F)}

variable {D : Finset 𝔸} {w : W}

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {B N : Finset 𝔸} {w' : W} {q q' : E.Q}

section Generic

variable {Y : Type u} [Nominal 𝔸 Y] {L : Machine 𝔸 S W}
  {R : Finset 𝔸 → Tree S.R X → Tree U.R Y → Prop} {Z : X → Y → Prop}
  {c : Tree S.R X} {d : Tree U.R Y}

/-- One direction of a comparison at the known set. The environment itself stays fixed. -/
private structure Lift (L : Machine 𝔸 S W) (M : Machine 𝔸 U W)
    (R : Finset 𝔸 → Tree S.R X → Tree U.R Y → Prop) (Z : X → Y → Prop) : Prop where
  more : ∀ {D A c d}, D ⊆ A → R D c d → R A c d
  bot : ∀ {D d}, R D ⊥ d → d = ⊥
  ret : ∀ {D x d}, R D (Tree.ret x) d → ∃ y, d = Tree.ret y ∧ Z x y
  go : ∀ {D c d v B c' v'}, R D c d → supp v ⊆ D → Disjoint B D → L.Step c v B c' v' →
    ∃ d', M.Step d v B d' v' ∧ R (D ∪ B) c' d'

variable (hI : L.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
include hI hW

private theorem liftExits (g : Lift L M R Z) {x : X} (h : L.AExits E D c w q B N x w' q') (k : AKnown E D c w q)
    (hd : R D c d) : ∃ y, M.AExits E D d w q B N y w' q' ∧ Z x y := by
  induction h generalizing d with
  | ret =>
    obtain ⟨y, rfl, hxy⟩ := g.ret hd
    exact ⟨y, .ret _ _ _ _, hxy⟩
  | step hj hs hj' hb _ ih =>
    obtain ⟨d', hs', hr⟩ := g.go hd (by
      rw [hW _ _ _ hj]
      exact Finset.union_subset k.part (k.env.supp_frame k.state)) hb hs
    obtain ⟨y, he, hz⟩ := ih (k.step hI hW hj hs hj') hr
    exact ⟨y, .step hj hs' hj' hb he, hz⟩
  | move hm hj hn hw _ ih =>
    obtain ⟨y, he, hz⟩ := ih (k.move hm) (g.more Finset.subset_union_left hd)
    exact ⟨y, .move hm hj hn hw he, hz⟩

private theorem liftSim (g : Lift L M R Z) : Sys.Sim (L.asys E) (M.asys E)
    (fun s t => s.1 = t.1 ∧ s.2.2 = t.2.2 ∧ AKnown E s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ R s.1 s.2.1 t.2.1) := by
  constructor
  · rintro ⟨D, c, h, q⟩ ⟨_, d, hq⟩ ⟨D', c', h', q'⟩ ⟨rfl, rfl, k, hd⟩
      ⟨v, B, v', hj, hs, hj', hb, rfl, eq⟩
    change q' = q at eq
    subst q'
    obtain ⟨d', hs', hr⟩ := g.go hd (by
      rw [hW _ _ _ hj]
      exact Finset.union_subset k.part (k.env.supp_frame k.state)) hb hs
    exact ⟨(_, d', h', q), ⟨v, B, v', hj, hs', hj', hb, rfl, rfl⟩, rfl, rfl, k.step hI hW hj hs hj', hr⟩
  · rintro ⟨D, c, h, q⟩ ⟨_, d, hq⟩ b ⟨D', c', h', q'⟩ ⟨rfl, rfl, k, hd⟩
      ⟨N, v, hm, hj, hn, hw, rfl, e1, e2⟩
    change c' = c at e1
    subst c'
    change h' = h at e2
    subst h'
    exact ⟨b, (_, d, h, q'), ⟨N, v, hm, hj, hn, hw, rfl, rfl, rfl⟩, id, rfl, rfl, k.move hm,
      g.more Finset.subset_union_left hd⟩
  · rintro ⟨_, _, _, _⟩ _ ⟨_, _, _, hr⟩ rfl
    exact g.bot hr

private theorem liftCovers (g : Lift L M R Z) (k : AKnown E D c w q) (hd : R D c d)
    (h : L.ACovers E D c w q q') : M.ACovers E D d w q q' := by
  obtain ⟨A, c', w', hh⟩ := h
  obtain ⟨⟨G, d', r⟩, hb, _, rfl, _⟩ :=
    (liftSim hI hW g).reach (v := (D, d, w, q)) ⟨rfl, rfl, k, hd⟩ hh
  exact ⟨G, d', w', hb⟩

private theorem liftDiv (g : Lift L M R Z) (k : AKnown E D c w q) (hd : R D c d)
    (h : L.ADivAt E D c w q q') : M.ADivAt E D d w q q' := by
  obtain ⟨A, c', w', hh, hv⟩ := h
  have sim := liftSim (E := E) hI hW g
  obtain ⟨⟨G, d', r⟩, hb, hr⟩ := sim.reach (v := (D, d, w, q)) ⟨rfl, rfl, k, hd⟩ hh
  have eq : (w', q') = r := hr.2.1
  subst r
  exact ⟨G, d', w', hb, sim.div hr hv⟩

private theorem liftInf (g : Lift L M R Z) (k : AKnown E D c w q) (hd : R D c d)
    (h : L.AInfs E D c w q) : M.AInfs E D d w q :=
  (liftSim hI hW g).inf (u := (D, c, w, q)) (v := (D, d, w, q)) ⟨rfl, rfl, k, hd⟩ h

variable {c' : Tree S.R X} {d' : Tree U.R Y}
  {ρ : Finset 𝔸 → X → X → W → Prop} {τ : Finset 𝔸 → Y → Y → W → Prop}

/-- Take the lower exit back, apply the source comparison, then map the
higher exit forward. Both legs preserve the private names literally. -/
private theorem liftHalf (hI' : M.NoInvent) (g : Lift L M R Z)
    (g' : Lift M L (fun A d c => R A c d) (fun y x => Z x y))
    (hw : supp w ⊆ D) (hd : Supports (↑D : Set 𝔸) d) (hc' : Supports (↑D : Set 𝔸) c')
    (hd' : Supports (↑D : Set 𝔸) d')
    (hr : R D c d) (hr' : R D c' d')
    (ends : ∀ {G : Finset 𝔸} {x x' y y' w'}, Supports (↑G : Set 𝔸) y → Supports (↑G : Set 𝔸) y' →
      Z x y → Z x' y' → ρ G x x' w' → τ G y y' w')
    (h : L.RelHalf ρ D c c' w) : M.RelHalf τ D d d' w := by
  constructor
  all_goals
    intro E _ A q hA hn hq fit
    have k : AKnown E A d w q := ⟨hn, hd.mono hA, hw.trans hA, hq⟩
    have k' : AKnown E A c' w q := ⟨hn, hc'.mono hA, hw.trans hA, hq⟩
    have r := g.more hA hr
    have r' := g.more hA hr'
  · intro B N y v q' he F
    obtain ⟨x, he₁, hx⟩ := liftExits hI' hW g' he k r
    obtain ⟨B', x', he₂, fresh, rel⟩ := h.exits E A q hA hn hq fit B N x v q' he₁ F
    obtain ⟨y', he', hx'⟩ := liftExits hI hW g he₂ k' r'
    exact ⟨B', y', he', fresh, ends
      ((Tree.supports_ret_iff.mp (he.known hI' hW k).tree).mono ends_sub_left)
      ((Tree.supports_ret_iff.mp (he'.known hI' hW
        ⟨hn, hd'.mono hA, hw.trans hA, hq⟩).tree).mono ends_sub_right) hx hx' rel⟩
  · exact fun q' a => liftCovers hI hW g k' r'
      (h.covers E A q hA hn hq fit q' (liftCovers hI' hW g' k r a))
  · exact fun q' a => liftDiv hI hW g k' r'
      (h.divAt E A q hA hn hq fit q' (liftDiv hI' hW g' k r a))
  · exact fun a => liftInf hI hW g k' r'
      (h.infs E A q hA hn hq fit (liftInf hI' hW g' k r a))

end Generic

local notation "Src" => Tree.End 𝔸 F S X
local notation "Dst" => Tree.End 𝔸 F U X

private def Cuts (D : Finset 𝔸) (c : Tree S.R Src) (d : Tree U.R Dst) : Prop :=
  ∃ t, Supports (↑D : Set 𝔸) t ∧ c = Tree.cut t ∧ d = Tree.cut (Tree.relabel f hf t)

variable {c : Tree S.R (Tree.End 𝔸 F S X)} {d : Tree U.R (Tree.End 𝔸 F U X)}

omit [Infinite 𝔸] in
private theorem cuts_more {A : Finset 𝔸} (h : D ⊆ A) (r : Cuts hf D c d) : Cuts hf A c d := by
  obtain ⟨t, ht, a, b⟩ := r
  exact ⟨t, ht.mono h, a, b⟩

/-- Cutting commutes at each reachable root. The support premise matters
when `Tree.cut` packages a thread node as a finitely supported tree. -/
private theorem forms (r : Cuts hf D c d) :
    (c = ⊥ ∧ d = ⊥) ∨ (∃ x, c = Tree.ret x ∧ d = Tree.ret (segmentEnd hf x)) ∨
    ∃ (a : S.Act) (κ : S.R a → Tree S.R Src) (η : U.R (f.act a) → Tree U.R Dst),
      c = Tree.node a κ ∧ d = Tree.node (f.act a) η ∧
      ∀ (b : U.Ret (f.kind a.kind)) (A : Finset 𝔸), D ⊆ A →
        supp (𝔸 := 𝔸) (f.ret a.kind b) ⊆ A → Cuts hf A (κ (f.ret a.kind b)) (η b) := by
  obtain ⟨t, ht, rfl, rfl⟩ := r
  rcases Tree.thr_cases t with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
  · exact .inl ⟨Tree.cut_bot, by rw [Tree.relabel_bot, Tree.cut_bot]⟩
  · exact .inr (.inl ⟨.inl x, Tree.cut_ret x, by rw [Tree.relabel_ret, Tree.cut_ret]; rfl⟩)
  · erw [Tree.relabel_act, Tree.cut_node, Tree.cut_node]
    refine .inr (.inr ⟨⟨k, v⟩, _, _, rfl, rfl, ?_⟩)
    intro b A hA hb
    have hr : Supports (↑A : Set 𝔸) (f.ret k b) := (supp_supports _).mono hb
    exact ⟨_, Tree.supports_sub_of_supports ht hA hr, rfl, rfl⟩
  · have ht' := Tree.relabel_supports (hf := hf) ht
    rw [Tree.relabel_thr] at ht' ⊢
    erw [Tree.cut_thr, Tree.cut_thr]
    refine .inr (.inl ⟨_, rfl, congrArg Tree.ret (congrArg Sum.inr (Subtype.ext ?_))⟩)
    dsimp only
    rw [Tree.fs_val ht, Tree.fs_val ht', Tree.relabel_thr]

private theorem buildStep {a : S.Act} {κ : S.R a → Tree S.R X} {b : S.R a}
    {L : Machine 𝔸 S W} (ht : Supports (↑D : Set 𝔸) (Tree.node a κ)) (hd : Disjoint B D)
    (hs : L.ActStep a w B b w') : L.Step (Tree.node a κ) w B (κ b) w' := by
  obtain ⟨O, ho, hm, hb, hw⟩ := hs
  exact ⟨a, κ, O, b, rfl, ho, hm, hb, ⟨D, ht, hd⟩, hw, rfl⟩

private theorem replyKnown {a : S.Act} {κ : S.R a → Tree S.R X} {b : S.R a}
    {L : Machine 𝔸 S W} (hI : L.NoInvent) (ht : Supports (↑D : Set 𝔸) (Tree.node a κ))
    (hw : supp w ⊆ D) (hd : Disjoint B D) (hs : L.ActStep a w B b w') :
    supp (𝔸 := 𝔸) b ⊆ D ∪ B := by
  obtain ⟨O, ho, hm, hb, hw'⟩ := hs
  have hn : L.StepN (Tree.node a κ) w B (supp (b, w')) (κ b) w' :=
    ⟨a, κ, O, b, rfl, ho, hm, hb, ⟨D, ht, hd⟩, hw', rfl, rfl⟩
  have h := hn.names_subset hI ht
  rw [supp_prod, Finset.union_eq_left.mpr hw] at h
  exact Finset.subset_union_left.trans h

private theorem cuts_lift (hI : M.NoInvent) :
    Lift (M.restrict f) M (Cuts (X := X) (F := F) hf) (fun x y => segmentEnd hf x = y) := by
  refine ⟨cuts_more hf, ?_, ?_, ?_⟩
  · intro D d r
    rcases forms hf r with ⟨_, e⟩ | ⟨x, e, _⟩ | ⟨a, κ, η, e, _⟩
    · exact e
    · exact (Tree.bot_ne_ret _ e).elim
    · exact (Tree.bot_ne_node _ _ e).elim
  · intro D x d r
    rcases forms hf r with ⟨e, _⟩ | ⟨z, e, h⟩ | ⟨a, κ, η, e, _⟩
    · exact (Tree.bot_ne_ret _ e.symm).elim
    · exact ⟨_, h, congrArg (segmentEnd hf) (Tree.ret_inj e)⟩
    · exact (Tree.ret_ne_node _ _ _ e).elim
  · intro D c d v B c' v' r hw hb hs
    obtain ⟨t, ht, e, e'⟩ := r
    have hc := e.symm ▸ Tree.supports_cut ht
    have hd := e'.symm ▸ Tree.supports_cut (Tree.relabel_supports (hf := hf) ht)
    rcases forms hf ⟨t, ht, e, e'⟩ with ⟨rfl, _⟩ | ⟨x, rfl, _⟩ | ⟨a, κ, η, rfl, rfl, both⟩
    · obtain ⟨a, k, _, _, eq, _⟩ := hs
      exact (Tree.bot_ne_node a k eq).elim
    · obtain ⟨a, k, _, _, eq, _⟩ := hs
      exact (Tree.ret_ne_node x a k eq).elim
    · obtain ⟨O, b, ho, hm, hb', _, hv, rfl⟩ := hs.node_inv
      obtain ⟨y, rfl⟩ := (hf a.kind).2 b
      have ha : (M.restrict f).ActStep a v B (f.ret a.kind y) v' := ⟨O, ho, hm, hb', hv⟩
      exact ⟨_, buildStep hd hb ((restrict_actStep hf).mp ha),
        both y _ Finset.subset_union_left (replyKnown (restrict_noInvent hI f) hc hw hb ha)⟩

private theorem cuts_back (hI : M.NoInvent) :
    Lift M (M.restrict f) (fun A d c => Cuts (X := X) (F := F) hf A c d)
      (fun y x => segmentEnd hf x = y) := by
  refine ⟨fun h r => cuts_more hf h r, ?_, ?_, ?_⟩
  · intro D c r
    rcases forms hf r with ⟨e, _⟩ | ⟨x, _, e⟩ | ⟨a, κ, η, _, e, _⟩
    · exact e
    · exact (Tree.bot_ne_ret _ e).elim
    · exact (Tree.bot_ne_node _ _ e).elim
  · intro D y c r
    rcases forms hf r with ⟨_, e⟩ | ⟨z, h, e⟩ | ⟨a, κ, η, _, e, _⟩
    · exact (Tree.bot_ne_ret _ e.symm).elim
    · exact ⟨_, h, (Tree.ret_inj e).symm⟩
    · exact (Tree.ret_ne_node _ _ _ e).elim
  · intro D d c v B d' v' r hw hb hs
    obtain ⟨t, ht, e, e'⟩ := r
    have hc := e.symm ▸ Tree.supports_cut ht
    rcases forms hf ⟨t, ht, e, e'⟩ with ⟨_, rfl⟩ | ⟨x, _, rfl⟩ | ⟨a, κ, η, rfl, rfl, both⟩
    · obtain ⟨a, k, _, _, eq, _⟩ := hs
      exact (Tree.bot_ne_node a k eq).elim
    · obtain ⟨a, k, _, _, eq, _⟩ := hs
      exact (Tree.ret_ne_node _ a k eq).elim
    · obtain ⟨O, b, ho, hm, hb', _, hv, rfl⟩ := hs.node_inv
      have ha : (M.restrict f).ActStep a v B (f.ret a.kind b) v' :=
        (restrict_actStep hf).mpr ⟨O, ho, hm, hb', hv⟩
      exact ⟨_, buildStep hc hb ha,
        both b _ Finset.subset_union_left (replyKnown (restrict_noInvent hI f) hc hw hb ha)⟩

variable {t t' : Tree (thrSigF 𝔸 F S).R X}
  {ρ : Finset 𝔸 → Tree.End 𝔸 F S X → Tree.End 𝔸 F S X → W → Prop}
  {τ : Finset 𝔸 → Tree.End 𝔸 F U X → Tree.End 𝔸 F U X → W → Prop}

/-- Map agreement beside all named environments. The target end relation
need only contain images of related source ends. -/
theorem segment (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hw : supp w ⊆ D) (ht : Supports (↑D : Set 𝔸) t) (ht' : Supports (↑D : Set 𝔸) t')
    (he : ∀ G x x' w', ρ G x x' w' → τ G (segmentEnd hf x) (segmentEnd hf x') w')
    (h : (M.restrict f).RelNom ρ D (Tree.cut t) (Tree.cut t') w) :
    M.RelNom τ D (Tree.cut (Tree.relabel f hf t)) (Tree.cut (Tree.relabel f hf t')) w := by
  have g := cuts_lift (F := F) (X := X) hf hI
  have g' := cuts_back (F := F) (X := X) hf hI
  have hd := Tree.supports_cut (Tree.relabel_supports (hf := hf) ht)
  have hd' := Tree.supports_cut (Tree.relabel_supports (hf := hf) ht')
  refine ⟨liftHalf (restrict_noInvent hI f) hW hI g g' hw hd (Tree.supports_cut ht') hd'
    ⟨_, ht, rfl, rfl⟩ ⟨_, ht', rfl, rfl⟩ ?_ h.left,
    liftHalf (restrict_noInvent hI f) hW hI g g' hw hd' (Tree.supports_cut ht) hd
    ⟨_, ht', rfl, rfl⟩ ⟨_, ht, rfl, rfl⟩ ?_ h.right⟩
  all_goals rintro G x x' _ _ w' _ _ rfl rfl hh; exact he _ _ _ _ hh

/-- Pull agreement back along both supported roots. The end test only
concerns ends supported by the joint set of known names. -/
theorem segment_back (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hw : supp w ⊆ D) (ht : Supports (↑D : Set 𝔸) t) (ht' : Supports (↑D : Set 𝔸) t')
    (he : ∀ (G : Finset 𝔸) x x' w', Supports (↑G : Set 𝔸) x → Supports (↑G : Set 𝔸) x' →
      τ G (segmentEnd hf x) (segmentEnd hf x') w' → ρ G x x' w')
    (h : M.RelNom τ D (Tree.cut (Tree.relabel f hf t)) (Tree.cut (Tree.relabel f hf t')) w) :
    (M.restrict f).RelNom ρ D (Tree.cut t) (Tree.cut t') w := by
  have g := cuts_lift (F := F) (X := X) hf hI
  have g' := cuts_back (F := F) (X := X) hf hI
  have hc := Tree.supports_cut ht
  have hc' := Tree.supports_cut ht'
  refine ⟨liftHalf hI hW (restrict_noInvent hI f) g' g hw hc
    (Tree.supports_cut (Tree.relabel_supports ht')) hc' ⟨_, ht, rfl, rfl⟩ ⟨_, ht', rfl, rfl⟩ ?_ h.left,
    liftHalf hI hW (restrict_noInvent hI f) g' g hw hc'
    (Tree.supports_cut (Tree.relabel_supports ht)) hc ⟨_, ht', rfl, rfl⟩ ⟨_, ht, rfl, rfl⟩ ?_ h.right⟩
  · rintro G _ _ x x' w' hx hx' rfl rfl hh
    exact he _ _ _ _ hx hx' hh
  · rintro G _ _ x x' w' hx hx' rfl rfl hh
    exact he _ _ _ _ hx' hx hh

omit [Infinite 𝔸] in
private theorem fromEnd {t : FsTree 𝔸 (thrSigF 𝔸 F S) X}
    (hs : Supports (↑D : Set 𝔸) (Sum.inr t : Src)) : Supports (↑D : Set 𝔸) t.1 :=
  fun π hπ => congrArg Subtype.val (Sum.inr.inj (hs π hπ))

private theorem continuation {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 F k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 F S).R X}
    {p p' : Part 𝔸 W F} {A : Finset 𝔸} {r : ThrKind.Ret 𝔸 k} {m : EndMode F}
    (ht : Supports (↑D : Set 𝔸)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 F S).Act) κ : Tree (thrSigF 𝔸 F S).R X))
    (hg : Gives sem D p k v r m A p') : Supports (↑A : Set 𝔸) (κ r) := by
  refine Tree.supports_sub_of_supports ht hg.subset ?_
  cases k with
  | fork =>
    obtain ⟨_, _, _, _, a, _, rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := hg
    · exact fun _ _ => rfl
    · exact fun _ h => congrArg Sum.inl (h a (Finset.mem_insert_self a D))
  | stop => exact hg.elim
  | newlock =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hg
    exact fun _ h => h r (Finset.mem_insert_self (α := 𝔸) r D)
  | join | detach | acquire | release | destroy => exact fun _ _ => rfl

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W F)} {Sp : Finset 𝔸 → Set (Part 𝔸 W F)}
  {a b : Tree (thrSigF 𝔸 F S).R X} {p : Part 𝔸 W F}

/-- Equality at a type is preserved, including the continuations of all thread operations. -/
theorem teq (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (h : (M.restrict f).TEqRev sem Q Sp D a b p) :
    M.TEqRev sem Q Sp D (Tree.relabel f hf a) (Tree.relabel f hf b) p := by
  let R : TEqRel 𝔸 U W F X := fun Q Sp D c d p =>
    ∃ a b, (M.restrict f).TEqRev sem Q Sp D a b p ∧
      c = Tree.relabel f hf a ∧ d = Tree.relabel f hf b
  refine ⟨R, ⟨a, b, h, rfl, rfl⟩, ?_⟩
  rintro Q Sp D _ _ p ⟨a, b, h, rfl, rfl⟩
  obtain ⟨hp, hs, ht, hr⟩ := h.unfold
  refine ⟨hp, safe hf hs, safe hf ht, segment hf hI hW ?_ hs.unfold.sup ht.unfold.sup ?_ hr⟩
  · rw [supp_prod] at hp
    exact Finset.subset_union_left.trans hp
  · rintro G x x' w (⟨y, rfl, rfl⟩ | ⟨t, t', k, v, κ, η, rfl, rfl, e, e', cont⟩)
    · exact .inl ⟨y, rfl, rfl⟩
    · refine .inr ⟨_, _, k, v, fun z => Tree.relabel f hf (κ z), fun z => Tree.relabel f hf (η z),
        rfl, rfl, ?_, ?_, fun z m A p' hg => ⟨_, _, cont z m A p' hg, rfl, rfl⟩⟩
      · exact (congrArg (Tree.relabel f hf) e).trans (Tree.relabel_thr f hf _ _ _)
      · exact (congrArg (Tree.relabel f hf) e').trans (Tree.relabel_thr f hf _ _ _)

/-- Reflection needs support of the two original roots, even if opcode merging hides names. -/
theorem teq_back (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (ha : Supports (↑D : Set 𝔸) a) (hb : Supports (↑D : Set 𝔸) b)
    (h : M.TEqRev sem Q Sp D (Tree.relabel f hf a) (Tree.relabel f hf b) p) :
    (M.restrict f).TEqRev sem Q Sp D a b p := by
  let R : TEqRel 𝔸 S W F X := fun Q Sp D a b p => Supports (↑D : Set 𝔸) a ∧
    Supports (↑D : Set 𝔸) b ∧ M.TEqRev sem Q Sp D (Tree.relabel f hf a) (Tree.relabel f hf b) p
  refine ⟨R, ⟨ha, hb, h⟩, ?_⟩
  rintro Q Sp D a b p ⟨ha, hb, h⟩
  obtain ⟨hp, hs, ht, hr⟩ := h.unfold
  refine ⟨hp, safe_back hf ha hs, safe_back hf hb ht, segment_back hf hI hW ?_ ha hb ?_ hr⟩
  · rw [supp_prod] at hp
    exact Finset.subset_union_left.trans hp
  · rintro G x x' w hx hx' (⟨y, e, e'⟩ | ⟨t, t', k, v, κ, η, e, e', n, n', cont⟩)
    · cases x <;> cases e
      cases x' <;> cases e'
      exact .inl ⟨_, rfl, rfl⟩
    · cases x with
      | inl _ => cases e
      | inr s =>
        cases x' with
        | inl _ => cases e'
        | inr s' =>
          have hval := congrArg Subtype.val (Sum.inr.inj e)
          have hval' := congrArg Subtype.val (Sum.inr.inj e')
          obtain ⟨σ, eq, rfl⟩ := Tree.relabel_eq_thr (hval.trans n)
          obtain ⟨σ', eq', rfl⟩ := Tree.relabel_eq_thr (hval'.trans n')
          refine .inr ⟨s, s', k, v, σ, σ', rfl, rfl, eq, eq', ?_⟩
          intro z m A p' hg
          exact ⟨continuation (eq ▸ fromEnd hx) hg, continuation (eq' ▸ fromEnd hx') hg,
            cont z m A p' hg⟩

theorem teq_iff (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) :
    (M.restrict f).TEqRev sem Q Sp D a b p ↔ Supports (↑D : Set 𝔸) a ∧
      Supports (↑D : Set 𝔸) b ∧ M.TEqRev sem Q Sp D (Tree.relabel f hf a) (Tree.relabel f hf b) p := by
  exact ⟨fun h => ⟨h.unfold.safe.unfold.sup, h.unfold.safe'.unfold.sup, teq hf hI hW h⟩,
    fun h => teq_back hf hI hW h.1 h.2.1 h.2.2⟩

end SSA.SignatureRestriction.Proofs
