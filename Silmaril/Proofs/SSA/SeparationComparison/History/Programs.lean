module

public import Silmaril.SSA.SeparationComparison.History.Defs
import Silmaril.Proofs.SSA.SeparationComparison.History.Atomic

/-! Framed safety and triples for repeated accesses to an unlocked history.
A new use of Neel Krishnaswami's `Safe`. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.History.Proofs
open Nom SepAlg Machine RA
open scoped Pointwise

variable {A V X Y : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X] [Nominal A Y]
  {D : Finset A} {τ ρ x : A} {U T : View A} {h k z : WStore A V} {P : V → Prop}
  {c : Tree (raSig A V).R X} {d : Tree (raSig A V).R Y}

private theorem access_safe {a : (raSig A V).Act} (act : Access τ x P a)
    (sa : supp a ⊆ D) (own : h ∈ Own τ U) :
    (raW A V).Safe (Shared x P) D (Tree.op a) h (fun _ => {q | q.2 ∈ Own τ U}) := by
  obtain ⟨K, e, le⟩ := own
  have sub {B : Type} (R : B → View A → Prop) :
      Post (V := V) τ K R ⊆ {q | q.2 ∈ Own τ U} := by
    rintro q ⟨L, hl, inc, _⟩
    exact ⟨L, hl, fun y => (le y).trans (inc y)⟩
  cases act with
  | read => exact (read_safe e sa).conseq fun _ => sub _
  | write hv => exact (write_safe hv e sa).conseq fun _ => sub _
  | cas hv => exact (cas_safe hv e sa).conseq fun _ => sub _
  | choice =>
    let S : (raW A V).Sched := raWSched
    refine ⟨fun G t p => p = h ∧ (t = Tree.op S.ch ∨ ∃ b : Bool, t = Tree.ret b),
      ⟨rfl, .inl rfl⟩, ?_⟩
    rintro G t p ⟨rfl, rfl | ⟨b, rfl⟩⟩
    · refine ⟨Tree.supports_op (fun π _ => S.fix_ch π),
        fun _ eq => (Tree.ret_ne_node _ _ _ eq.symm).elim, ?_⟩
      intro s u g w hs j f
      constructor
      · intro a κ eq
        obtain rfl := Tree.node_act_inj eq
        rw [S.step_eq]
        exact Option.some_ne_none _
      · intro B N t w' st _
        obtain ⟨_, _, eq, mem, sb, _, _, rfl⟩ := step_op_iff.mp st.step
        obtain ⟨_, rfl, _⟩ := S.mem_inv eq mem sb
        exact ⟨p, s, u, hs, j, f, rfl, .inr ⟨_, rfl⟩⟩
    · exact safeF_ret (fun π _ => Tree.smul_ret π _) ⟨K, e, le⟩

theorem thread_safe (acts : Acts (Access τ x P) c) (sc : Supports (↑D : Set A) c)
    (own : h ∈ Own τ U) :
    (raW A V).Safe (Shared x P) D c h (fun _ => {q | q.2 ∈ Own τ U}) := by
  refine ⟨fun G t p => Acts (Access τ x P) t ∧ Supports (↑G : Set A) t ∧ p ∈ Own τ U,
    ⟨acts, sc, own⟩, ?_⟩
  rintro G t p ⟨ac, sup, op⟩
  rcases Tree.cases t with rfl | ⟨v, rfl⟩ | ⟨a, κ, rfl⟩
  · exact safeF_bot ..
  · exact safeF_ret sup op
  · refine ⟨sup, fun _ _ => op, ?_⟩
    intro s u g w hs j f
    have head := access_safe ac.node.1 (supp_subset (Tree.supports_node_act sup)) op
    obtain ⟨enabled, update⟩ := head.unfold.2.2 s u g w hs j f
    refine ⟨fun b _ eq => Tree.node_act_inj eq ▸ enabled a _ rfl, ?_⟩
    intro B N t' w' st hd
    obtain ⟨b, rfl, st'⟩ := st.change (κ' := Tree.ret) ⟨G, head.supports, hd⟩
    obtain ⟨p', s', u', inv, j', f', out⟩ := update _ _ _ _ st' hd
    exact ⟨p', s', u', inv, j', f', ac.node.2 b,
      (st.supports sup).mono (Finset.coe_subset.mpr
        (Finset.union_subset_union Finset.subset_union_left subset_rfl)), out.ret_mem⟩

theorem threads_safe (l : Acts (Access τ x P) c) (r : Acts (Access ρ x P) d)
    (sc : Supports (↑D : Set A) c) (sd : Supports (↑D : Set A) d)
    (hu : h ∈ Own τ U) (ht : k ∈ Own ρ T) (j : Join h k z) :
    (raW A V).Safe (Shared x P) D (raWSched.inter c d) z
      (fun _ => parPost A {q | q.2 ∈ Own τ U} {q | q.2 ∈ Own ρ T}) :=
  Safe.inter raWSched monotone_const monotone_const (thread_safe l sc hu) (thread_safe r sd ht) j

private theorem own_support (τ : A) (U : View A) :
    Supports (↑(insert τ (supp (𝔸 := A) U)) : Set A) (Own (V := V) τ U) := by
  apply supports_set
  rintro π fix p ⟨K, e, le⟩
  have eq : π τ = τ := fix τ (by simp)
  have same : π • U = U := smul_eq_of_fixes_supp fun y hy => fix y (by simp [hy])
  refine ⟨π • K, ?_, ?_⟩
  · change (π • p.1).val τ = _
    rw [← eq, Store.smul_val_apply, e]
    rfl
  · intro y
    rw [← same, ← FinPerm.apply_inv_self π y, View.smul_ts_apply, View.smul_ts_apply]
    exact le _

omit [Infinite A] in
private theorem shared_support {s : Finset A} (sp : Supports (↑s : Set A) {v | P v}) :
    Supports (↑(insert x s) : Set A) (Shared x P) := by
  apply supports_set
  rintro π fix p ⟨H, e, m⟩
  have eq : π x = x := fix x (by simp)
  refine ⟨π • H, ?_, ?_⟩
  · change (π • p.1).val x = _
    rw [← eq, Store.smul_val_apply, e]
    rfl
  · intro t v K msg
    rw [Hist.smul_msg] at msg
    have back := congrArg (fun a => π⁻¹ • a) msg
    rw [inv_smul_smul] at back
    obtain ⟨hv, stamp⟩ := m t (π⁻¹ • v) (π⁻¹ • K) back
    have ret := Supports.smul_mem sp (π := π) (fun y hy => fix y (by simp [hy])) hv
    rw [smul_inv_smul] at ret
    refine ⟨ret, ?_⟩
    rw [← eq, ← smul_inv_smul π K, View.smul_ts_apply]
    exact stamp

theorem threads_triple {s : Finset A} (sp : Supports (↑s : Set A) {v | P v})
    (l : Acts (Access τ x P) c) (r : Acts (Access ρ x P) d)
    (sc : Supports (↑D : Set A) c) (sd : Supports (↑D : Set A) d) (U T : View A) :
    (raW A V).Triple (raWSched.inter c d) (star (star (Own τ U) (Own ρ T)) (Shared x P))
      (starPost (parPost A {q | q.2 ∈ Own τ U} {q | q.2 ∈ Own ρ T}) (Shared x P)) := by
  have sq := supports_parPost (supports_snd_mem (B := X) (own_support (V := V) τ U))
    (supports_snd_mem (B := Y) (own_support (V := V) ρ T))
  rw [← Finset.coe_union] at sq
  apply Safe.triple raW_equivariant (shared_support sp) sq
  rintro z ⟨h, k, hu, ht, j⟩
  exact ⟨D, threads_safe l r sc sd hu ht j⟩

end SSA.SeparationComparison.History.Proofs
