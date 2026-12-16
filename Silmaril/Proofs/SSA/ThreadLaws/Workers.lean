module

public import Silmaril.Proofs.SSA.ThreadLaws.Plain
public import Silmaril.Proofs.SSA.ThreadLaws.Scope

/-! Change the worker and its frame without changing the remainder of a scoped region. -/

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

open Silmaril.SSA.ThreadLaws

/-- Cancel a common outer frame to relate the two updated workers. -/
theorem span_update {L : Type} [SepAlg L] {x y e f z x' y' z' g : L}
    (h : Join x g y) (he : Join x e z) (hf : Join y f z)
    (he' : Join x' e z') (hf' : Join y' f z') : Join x' g y' := by
  obtain ⟨r, hr, hr'⟩ := join_assoc h hf
  obtain rfl := join_cancel (join_comm he) (join_comm hr')
  obtain ⟨w, hw, hw'⟩ := join_assoc' he' hr
  rwa [join_cancel hw' hf'] at hw

theorem span_base {x y f g : Resource} {e r z x' y' z' : W} (h : Span x f y g)
    (h₀ : f.1 = emp ∨ g.1 = emp) (he : Join x.1 e z) (hr : Join y.1 r z)
    (he' : Join x' e z') (hr' : Join y' r z') : Span (x', x.2) f (y', y.2) g := by
  obtain ⟨w, hx, hy⟩ := h
  rcases h₀ with hf | hg
  · have h₁ := hx.1
    rw [hf] at h₁
    have hh := span_update (by rw [← join_func h₁ (join_emp _)]; exact hy.1) hr he hr' he'
    exact ⟨(x', w.2), ⟨hf ▸ join_emp _, hx.2⟩, ⟨hh, hy.2⟩⟩
  · have h₁ := hy.1
    rw [hg] at h₁
    have hh := span_update (by rw [← join_func h₁ (join_emp _)]; exact hx.1) he hr he' hr'
    exact ⟨(y', w.2), ⟨hh, hx.2⟩, ⟨hg ▸ join_emp _, hy.2⟩⟩

theorem span_fork {x y f g u v u' child child' h : Resource} {P : Fml}
    (hp : Precise sem P) (hx : child ∈ sem P) (hy : child' ∈ sem P)
    (hj : Span x f y g) (hu : Join child u x) (hv : Join child' v y)
    (hu' : Join u h u') (hf : ∃ w, Join u' f w) :
    child = child' ∧ ∃ v', Join v h v' ∧ Span u' f v' g := by
  obtain ⟨z, hxz, hyz⟩ := hj
  obtain ⟨i, hi, hi'⟩ := join_assoc hu hxz
  obtain ⟨j, hj, hj'⟩ := join_assoc hv hyz
  obtain ⟨rfl, rfl⟩ := split_unique hp hx hi' hy hj'
  obtain ⟨w, hw⟩ := hf
  obtain ⟨i', hi'', hh⟩ := join_xchg hu' hw
  obtain rfl := join_func hi'' hi
  obtain ⟨v', hv', hv''⟩ := join_xchg hj hh
  exact ⟨rfl, v', hv', w, hw, hv''⟩

variable {Y : Type} {i j : 𝔸} {x y f r : Part 𝔸 W Fml} {o : Option (Fml × ThrE (Part 𝔸 W Fml))}
  {R : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X → Prop} {u v : Cfg 𝔸 S W Fml X}

local notation "Segment" => Tree (ActSig.R (thrSigF 𝔸 Fml S)) Y

/-- The initial worker and its peer may have different ids and continuations. -/
structure Workers (M : Machine 𝔸 S W) (sem : Fml → Set Resource) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (σ τ : PoolCfg)
    (i j : 𝔸) (x y f r : Resource) (R : PoolCfg → PoolCfg → Prop) (t a : 𝔸) (o : SlotValue) : Prop where
  carry : CarriesTh R (fun s => s ≠ a ∧ s ≠ t) a o
  related : R σ τ
  table : τ.toTbl = σ.toTbl.thSet a o
  privateId : a ∈ D
  parentId : t ∈ D
  span : Span x f y r
  empty : f.1 = emp ∨ r.1 = emp
  known : Known E D τ q
  good : Good M sem D τ (E.part q)
  fits : ∃ z z', FitsAt sem σ (E.part q) z ∧ FitsAt sem τ (E.part q) z' ∧ z.1 = z'.1
  small : Known E (D.erase a) σ q ∨ Known E (D.erase a) τ q
  after : ∀ {ρ ξ b p B N}, R ρ ξ → Step M sem σ (E.part q) i B N (ρ.setThr i b p) →
    Disjoint B D → ∃ z, Join p f z

variable {b : Tree (thrSigF 𝔸 Fml S).R Y} {k l : Y → Tree (thrSigF 𝔸 Fml S).R X}

theorem Workers.follow (h : Workers M sem E D q σ τ i j x y f r R t a o)
    (hb : Form b) (hbot : b ≠ ⊥) (hret : ∀ y, b ≠ Tree.ret y)
    (hx : σ.pool.val i = some (Tree.bind b k, x)) (hy : τ.pool.val j = some (Tree.bind b l, y))
    (hs : Step M sem σ (E.part q) i B N u) (hd : Disjoint B D) :
    ∃ b' : Segment, ∃ ρ ξ x' y', Scoped b' ∧ R ρ ξ ∧ Span x' f y' r ∧
      u = ρ.setThr i (Tree.bind b' k) x' ∧
      Step M sem τ (E.part q) j B N (ξ.setThr j (Tree.bind b' l) y') := by
  obtain ⟨z, z', hz, hz', he⟩ := h.fits
  cases hb with
  | bot => exact (hbot rfl).elim
  | ret y => exact (hret y rfl).elim
  | @node act κ hf hn hh =>
    rw [Tree.bind_node] at hx hy
    obtain ⟨kind, arg⟩ := act
    cases kind with
    | inl g =>
      obtain ⟨e, w, b₀, w', x', he₀, hj, ha, hj', rfl, rfl⟩ := hs.base_inv hx
      have heq : w = z := join_func hj (hz.thr_join hx he₀)
      subst w
      obtain ⟨e', he', hyj⟩ := hz'.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hy))
      rw [Cfg.part_thr_of hy] at hyj
      rw [he] at ha
      obtain ⟨_, hgo⟩ := (h.good.safe _ _ _ hy).unfold.base g arg _ rfl _ _ hyj.1
      obtain ⟨y', hy', _⟩ := hgo _ _ _ ha hd
      have hspan := span_base h.span h.empty hj.1 (he.symm ▸ hyj.1) hj' hy'
      refine ⟨κ b₀, σ, τ, _, _, hh b₀, h.related, hspan, rfl, ?_⟩
      rw [he]
      exact .base hy he' hyj ha hy'
    | inr g =>
      obtain ⟨b₀, lbl, x', T', hpl, ha, rfl⟩ :=
        plain_inv hs hx (fun e => hf (congrArg Sum.inr e)) (fun e => hn (congrArg Sum.inr e))
      have hl : lbl.thrOf ≠ some a := h.small.elim (fun hk => hpl.away hk hx) (fun hk => hpl.away hk hy)
      obtain ⟨ha', hT⟩ := ha.thSet hl o
      rw [← h.table] at ha'
      have hr := h.carry.tbl T' h.related hT
      obtain ⟨w', hw'⟩ := h.after hr hs hd
      obtain ⟨w, hw, hv⟩ := h.span
      obtain ⟨y', hact, hy'⟩ := hpl.unframe hz'.good (h.good.safe _ _ _ hy) hv (ha'.frame hw hw')
      exact ⟨κ b₀, _, _, x', y', hh b₀, hr, ⟨_, hw', hy'⟩, rfl, hpl.step hy hact⟩
  | @fork Z P Q c d hh =>
    rw [bind_spawn] at hx hy
    obtain ⟨pc, pp, pp', _, b₀, _, rfl, rfl, hp, hc, hj, _, _, ha, _, _, rfl⟩ := hs.fork_inv hx
    obtain ⟨_, hj', rfl⟩ := ha.fork_inv
    have hb₀ := Finset.disjoint_singleton_left.mp hd
    have hok : b₀ ≠ a ∧ b₀ ≠ t := ⟨fun e => hb₀ (e ▸ h.privateId), fun e => hb₀ (e ▸ h.parentId)⟩
    let child : Thread := Tree.bind c fun _ => Tree.stopT
    have ht := h.carry.tbl (σ.toTbl.thIns b₀ (Q, .running))
      (h.carry.setThr child pc h.related hok) (FMap.val_insert_of_ne _ hok.1.symm _)
    rw [Tbl.thSet_thIns hok.1, ← h.table] at ht
    have hr := h.carry.setTok Q ht hok
    have hframe := h.after hr hs hd
    obtain ⟨_, pc', py, hc', hyj, _⟩ := (h.good.safe _ _ _ hy).unfold.fork P Q _ rfl
    obtain ⟨rfl, y', hy', hspan⟩ := span_fork hp hc hc' h.span hj hyj hj' hframe
    exact ⟨d b₀, _, _, pp', y', hh b₀, hr, hspan, rfl, park_step h.known hz' hb₀ hy hp hc hyj hy'⟩

end SSA.Pool.ThreadLaws
