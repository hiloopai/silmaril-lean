module

public import Silmaril.SSA.ResumptionModel.Bound.Defs

public section

namespace Silmaril.SSA.ResumptionModel.Proofs

open _root_.SSA _root_.SSA.Nom
universe u
variable {K J A B D : Type*}

theorem bounded_iff (s : Set A) : Bounded K s ↔ Nonempty (s ↪ K) := by
  classical
  constructor
  · rintro ⟨g, hg⟩
    choose k hk using fun x : s => hg x x.2
    exact ⟨⟨k, fun a b e => Subtype.ext (Option.some.inj ((hk a).symm.trans (e ▸ hk b)))⟩⟩
  · rintro ⟨j⟩
    refine ⟨fun k => if h : ∃ a, j a = k then some h.choose.val else none, ?_⟩
    intro a ha
    let x : s := ⟨a, ha⟩
    have h : ∃ b, j b = j x := ⟨x, rfl⟩
    exact ⟨j x, by simp only [dite_eq_left h, j.injective h.choose_spec]; rfl⟩

theorem bounded_nat (s : Set A) : Bounded ℕ s ↔ s.Countable := by
  rw [bounded_iff]
  constructor
  · rintro ⟨j⟩
    exact j.injective.countable
  · intro h
    let _ := h.to_subtype
    exact nonempty_embedding_nat s

theorem bounded_mono {s : Set A} (h : Bounded K s) (j : K ↪ J) : Bounded J s := by
  obtain ⟨i⟩ := (bounded_iff s).mp h
  exact (bounded_iff s).mpr ⟨i.trans j⟩

theorem bounded_map (f : A → B) {o : Seg.Obs D A} (h : Bounded K o.ex) :
    Bounded K (o.map f).ex := by
  obtain ⟨g, hg⟩ := h
  refine ⟨fun i => (g i).map (fun a => (a.1, f a.2)), ?_⟩
  rintro ⟨m, y⟩ ⟨x, hx, rfl⟩
  obtain ⟨i, hi⟩ := hg _ hx
  exact ⟨i, by simp [hi]⟩

theorem bounded_bind (o : Seg.Obs D A) (f : A → Seg.Obs D B)
    (ho : Bounded K o.ex) (hf : ∀ x, Bounded K (f x).ex) :
    Bounded (K × K) (o.bind f).ex := by
  obtain ⟨g, hg⟩ := ho
  choose j hj using hf
  refine ⟨fun i => (g i.1).bind fun a => (j a.2 i.2).map fun b => (a.1 * b.1, b.2), ?_⟩
  rintro ⟨m, b⟩ ⟨m₁, a, m₂, h₁, h₂, rfl⟩
  obtain ⟨i, hi⟩ := hg _ h₁
  obtain ⟨k, hk⟩ := hj a _ h₂
  exact ⟨(i, k), by simp [hi, hk]⟩

private def walk (g : A → K → Option (Seg.Mark × (B ⊕ A))) :
    List K → A → Option (Seg.Mark × B)
  | [], _ => none
  | k :: ks, x => (g x k).bind fun e => match e.2 with
    | .inl y => some (e.1, y)
    | .inr z => (walk g ks z).map fun b => (e.1 * b.1, b.2)

theorem bounded_dagger (lab : D → A → Prop) (f : A → Seg.Obs D (B ⊕ A))
    (hf : ∀ x, Bounded K (f x).ex) (x : A) :
    Bounded (List K) (Seg.Obs.dagger lab f x).ex := by
  choose g hg using hf
  refine ⟨fun ks => walk g ks x, ?_⟩
  rintro ⟨m, b⟩ ⟨m₁, a, m₂, hr, he, rfl⟩
  induction hr with
  | refl z =>
    obtain ⟨k, hk⟩ := hg z _ he
    exact ⟨[k], by simp [walk, hk]⟩
  | head hs _ ih =>
    obtain ⟨k, hk⟩ := hg _ _ hs
    obtain ⟨ks, hks⟩ := ih he
    exact ⟨k :: ks, by simp [walk, hk, hks, mul_assoc]⟩

variable {𝔸 Fml X Y P L : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 P] [Nominal 𝔸 L]

private theorem bounded_ext {f : X → P → Seg.NObs 𝔸 P L Y} {s : Finset 𝔸}
    (hs : Seg.NSupp s f) (hf : ∀ x p, Bounded K (f x p).ex) (o : Res 𝔸 (X × P)) :
    Bounded K (Seg.ext f o).ex := by
  obtain ⟨b, ⟨x, p⟩, rfl, hb⟩ := o.exists_rep_disjoint s
  rw [Seg.ext_mk hs hb]
  exact bounded_map (Res.nu b) (hf x p)

theorem bounded_nbind {f : X → P → Seg.NObs 𝔸 P L Y} {s : Finset 𝔸} (hs : Seg.NSupp s f)
    (hf : ∀ x p, Bounded K (f x p).ex) (o : P → Seg.NObs 𝔸 P L X)
    (p : P) (ho : Bounded K (o p).ex) : Bounded (K × K) (Seg.nbind o f p).ex := by
  exact bounded_bind _ _ ho (bounded_ext hs hf)

theorem bounded_ndagger (δ : Seg.DeadAt 𝔸 P L) {f : X → P → Seg.NObs 𝔸 P L (Y ⊕ X)}
    {s : Finset 𝔸} (hs : Seg.NSupp s f) (hf : ∀ x p, Bounded K (f x p).ex) (x : X) (p : P) :
    Bounded (List K) (Seg.ndagger δ f x p).ex := by
  exact bounded_dagger _ _ (fun k => bounded_map Seg.split (bounded_ext hs hf k)) _

variable {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {W : Type u} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}

theorem exit_path {E : Env 𝔸 W} {H B' N : Finset 𝔸} {t : Tree S.R X} {x : X}
    {w w' : W} {q q' : E.Q} (h : M.AExits E H t w q B' N x w' q') :
    ∃ p, Sum.inl x ∈ t.val p := by
  induction h with
  | ret => exact ⟨[], Part.mem_some _⟩
  | move _ _ _ _ _ ih => exact ih
  | step _ hs _ _ _ ih =>
    obtain ⟨a, κ, _, r, rfl, _, _, _, _, _, rfl⟩ := hs
    obtain ⟨p, hp⟩ := ih
    refine ⟨⟨a, r⟩ :: p, ?_⟩
    change _ ∈ ((SSA.Tree.node a κ).sub a r).val p
    rw [Tree.node_sub]
    exact hp

theorem bounded_segFam (M : Machine 𝔸 S W) (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q]
    (G : Finset 𝔸) (t : FsTree 𝔸 S X) (p : W × E.FsQ) :
    Bounded (ExitCode 𝔸 S (W × E.FsQ)) (M.segFam E G t p).ex := by
  classical
  let decode := fun (i : ExitCode 𝔸 S (W × E.FsQ)) =>
    if h : ∃ x, Sum.inl x ∈ t.1.val i.2.2.1 then some (i.1, Res.mk i.2.1 (h.choose, i.2.2.2)) else none
  refine ⟨decode, ?_⟩
  rintro ⟨m, o⟩ ⟨b, n, x, w, q, e, rfl⟩
  obtain ⟨l, hl⟩ := exit_path e
  have h : ∃ x, Sum.inl x ∈ t.1.val l := ⟨x, hl⟩
  have ex := Sum.inl.inj (Part.mem_unique h.choose_spec hl)
  exact ⟨(m, b ∪ n, l, (w, q)), by simp only [decode, dite_eq_left h, ex]⟩

theorem bounded_out (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (q : Classes hE hI hW Fml X) (i : Test 𝔸 W) :
    Bounded (ExitCode 𝔸 S (W × i.env.FsQ)) (out hE hI hW q i).ex := by
  exact bounded_map _ (bounded_map _ (bounded_segFam M i.env i.names _ i.pos))

end Silmaril.SSA.ResumptionModel.Proofs
