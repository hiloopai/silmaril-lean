module

public import Silmaril.Proofs.SSA.ThreadLaws.Outside

/-! Match environment moves with identical labels and accepting bits. -/

@[expose] public section

namespace SSA.Pool.ThreadLaws

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [NomSepAlg 𝔸 W] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {D : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {t a : 𝔸} {q : E.Q}

local notation "Thread" => Tree (ActSig.R (thrSigF 𝔸 Fml S)) X
local notation "Resource" => Part 𝔸 W Fml
local notation "State" => Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

variable {Q : Fml} {c : Option (Tree (thrSigF 𝔸 Fml S).R X)}
  {d e : Tree (thrSigF 𝔸 Fml S).R X} {pc pp p g z : Part 𝔸 W Fml}
  {s : 𝔸} {B N : Finset 𝔸}
local notation "PoolCfg" => Cfg 𝔸 S W Fml X
local notation "SlotValue" => Option (Fml × ThrE (Part 𝔸 W Fml))
local notation "U" => sys M sem E
variable {q' : E.Q} {l : MvLbl 𝔸 W Fml X} {acc : Bool} {u v : Cfg 𝔸 S W Fml X}

theorem private_label {l : Lbl 𝔸 W Fml} {T T' : Tbl 𝔸 W Fml} {g' : Resource}
    (hm : EAct sem T g l T' g') (hg : supp g ⊆ D.erase a) (hb : a ∉ l.made) :
    l.thrOf ≠ some a := by
  have hh : a ∉ g.2.1.dom := fun hx => Finset.notMem_erase _ _ (handle_dom hg hx)
  have hr : a ∉ g.2.2.2.dom := fun hx => Finset.notMem_erase _ _ (FMap.dom_subset_of_supports
    (fun π hπ => congrArg (fun x : Resource => x.2.2.2) (supports_iff_supp.mpr hg π hπ)) hx)
  cases l with
  | fork b Q => simpa [Lbl.thrOf, Lbl.made, eq_comm] using hb
  | stop b x =>
    intro he; obtain rfl := Option.some.inj he
    cases hm with
    | stop _ _ _ hj _ _ | gone _ _ _ hj _ _ =>
      exact hr (FMap.mem_dom_of_eq_some (runTok_sub (Sub.of_join_right hj)))
    | node hn _ => exact hn
  | join b x =>
    intro he; obtain rfl := Option.some.inj he
    obtain ⟨_, _, hj, _⟩ := (hm.tact_of_plain trivial).join_inv
    exact hh (FMap.mem_dom_of_eq_some (hdl_sub (Sub.of_join_right hj)))
  | detach b =>
    intro he; obtain rfl := Option.some.inj he
    obtain ⟨_, _, hj, _⟩ := (hm.tact_of_plain trivial).detach_inv
    exact hh (FMap.mem_dom_of_eq_some (hdl_sub (Sub.of_join_right hj)))
  | newlock | acquire | release | destroy => simp [Lbl.thrOf]

theorem move_across {R : PoolCfg → PoolCfg → Prop} {o : SlotValue}
    (hc : CarriesTh R (fun s => s ≠ a ∧ s ≠ t) a o) (hr : R σ τ)
    (hT : τ.toTbl = σ.toTbl.thSet a o) (hk : Known E D τ q) (ha : a ∈ D)
    (hg : supp (E.part q) ⊆ D.erase a)
    (ho : τ.out = σ.out) (ht : ∀ s ∈ σ.out.dom, s ≠ a ∧ s ≠ t)
    (hcont : ∀ s, s ≠ a ∧ s ≠ t → τ.tok.val s = σ.tok.val s ∧
      R ((σ.dropOut s).dropTok s) ((τ.dropOut s).dropTok s))
    (he : E.move q B N l acc q') (hd : Disjoint B D)
    (hm : Move sem σ (E.part q) l u (E.part q')) :
    ∃ v, Move sem τ (E.part q) l v (E.part q') ∧ R u v := by
  cases hm with
  | quiet h => exact ⟨τ, .quiet h, hr⟩
  | @node _ k T' hx _ =>
    have hb : k.made ⊆ B := hk.env.fresh _ _ _ _ _ _ he
    have hn : k.new ⊆ B := (show k.new ⊆ k.made by cases k <;> simp [Lbl.new, Lbl.made]).trans hb
    obtain ⟨hv, ha'⟩ := hx.thSet (private_label hx hg (fun h => Finset.disjoint_right.mp hd ha (hb h))) o
    rw [← hT] at hv
    exact ⟨_, .node hv ((hd.mono_left hn).mono_right (Cfg.ids_subset hk.pool)), hc.tbl T' hr ha'⟩
  | @cont _ b x p y hx hj hj' =>
    obtain ⟨htok, hv⟩ := hcont b (ht b (FMap.mem_dom_of_eq_some hx))
    have hh : Join p (τ.tokPart b) y := by simpa only [Cfg.tokPart, htok] using hj
    rw [← htok]
    exact ⟨_, .cont (ho ▸ hx) hh hj', hv⟩

variable (h : Pair M sem E t a Q c d e pc pp p D σ τ q)

include h in
theorem Pair.outside (s : 𝔸) (hs : s ∈ σ.out.dom) : s ≠ a ∧ s ≠ t := by
  obtain ⟨_, hf⟩ := h.left.fits
  exact ⟨fun he => (absent h.small (Finset.notMem_erase _ _)).2.1 (he ▸ hs),
    fun he => Finset.disjoint_right.mp hf.out (he ▸ hs) (FMap.mem_dom_of_eq_some h.layout.1)⟩

include h in
theorem Pair.cont (s : 𝔸) (hs : s ≠ a ∧ s ≠ t) : τ.tok.val s = σ.tok.val s ∧
    Layout t a Q c d e pc pp p ((σ.dropOut s).dropTok s) ((τ.dropOut s).dropTok s) := by
  refine ⟨(layout_else h.layout hs).2, carry_layout.dropTok ?_ hs⟩
  rw [h.layout.2]
  cases c <;> exact ⟨h.layout.1, rfl⟩

theorem move_of (hk : Known E D σ q) (hf : Fits sem σ (E.part q))
    (he : E.move q B N l acc q') (hm : Move sem σ (E.part q) l u (E.part q'))
    (hf' : Fits sem u (E.part q')) (hd : Disjoint B D) :
    (U).move (D, σ, q) acc (D ∪ N, u, q') := by
  obtain ⟨_, hz⟩ := hf
  have hw := hk.supp_whole hz
  have h := EMove.mk (mv := fun q B N l q' => E.move q B N l acc q') hz he hm hf'
    (hd.mono_right (Finset.union_subset subset_rfl hw))
  rwa [Finset.union_right_comm, Finset.union_eq_left.mpr hw] at h

include h in
theorem Pair.moves {D' : Finset 𝔸}
    (hl : Layout t a Q c d e pc pp p u v) (hk : Known E (D'.erase a) u q') (ha : a ∈ D')
    (hm : (U).move (D, σ, q) acc (D', u, q')) (hm' : (U).move (D, τ, q) acc (D', v, q')) :
    Pair M sem E t a Q c d e pc pp p D' u v q' :=
  ⟨hl, h.span, ha, hk, Known.move h.large hm', EMove.good hm h.left, EMove.good hm' h.right⟩

include h in
theorem Pair.move_up {D' : Finset 𝔸} (hm : (U).move (D, σ, q) acc (D', u, q')) :
    ∃ v, (U).move (D, τ, q) acc (D', v, q') ∧ Pair M sem E t a Q c d e pc pp p D' u v q' := by
  have hm₀ := hm
  cases hm with
  | mk hf he hm hf' hd =>
    rw [Finset.union_right_comm, Finset.union_eq_left.mpr (h.known.supp_whole hf)] at hm₀ ⊢
    have hd₀ := hd.mono_right Finset.subset_union_left
    obtain ⟨v, hm', hl⟩ := move_across carry_layout h.layout h.table h.large h.name
      (h.small.env.supp_part subset_rfl h.small.state) h.common.1 h.outside h.cont he hd₀ hm
    have hk := smaller_move h.small he hm (Finset.disjoint_right.mp hd₀ h.name)
    obtain ⟨_, hf'⟩ := hf'
    have hv : Fits sem v (E.part q') := by
      rw [hl.2]
      exact ⟨_, fits_extend hk (Finset.notMem_erase _ _) hl.1 h.span h.stopped hf'⟩
    have hs := move_of (M := M) h.large h.right.fits he hm' hv hd₀
    exact ⟨v, hs, h.moves hl hk (Finset.mem_union_left _ h.name) hm₀ hs⟩

include h in
theorem Pair.move_down {D' : Finset 𝔸} (hm : (U).move (D, τ, q) acc (D', v, q')) :
    ∃ u, (U).move (D, σ, q) acc (D', u, q') ∧ Pair M sem E t a Q c d e pc pp p D' u v q' := by
  have hm₀ := hm
  cases hm with
  | mk hf he hm hf' hd =>
    rw [Finset.union_right_comm, Finset.union_eq_left.mpr (h.large.supp_whole hf)] at hm₀ ⊢
    have hd₀ := hd.mono_right Finset.subset_union_left
    obtain ⟨u, hm', hl⟩ := move_across carry_back h.layout h.back h.known h.name
      (h.small.env.supp_part subset_rfl h.small.state) h.common.1.symm
      (fun s hs => h.outside s (h.common.1 ▸ hs))
      (fun s hs => ⟨(h.cont s hs).1.symm, (h.cont s hs).2⟩) he hd₀ hm
    have hk := smaller_move h.small he hm' (Finset.disjoint_right.mp hd₀ h.name)
    have hu := fits_collapse hk (Finset.notMem_erase _ _) hl.1 h.span (hl.2 ▸ hf')
    have hs := move_of (M := M) h.known h.left.fits he hm' hu hd₀
    exact ⟨u, hs, h.moves hl hk (Finset.mem_union_left _ h.name) hs hm₀⟩

end SSA.Pool.ThreadLaws
