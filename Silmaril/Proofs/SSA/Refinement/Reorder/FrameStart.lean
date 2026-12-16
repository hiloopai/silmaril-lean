module

public import Silmaril.SSA.Refinement.Reorder.Principal.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms

/-! Frame starts and fault transport after Neel Krishnaswami’s `PoolValidFrame`. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable {D s : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
  {p f pf : Part 𝔸 W Fml} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

variable (hw : NomSepAlg.W1 𝔸 W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))

include hw hs in
omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem frame_start (hpf : Join p f pf)
    (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
    (T : Tbl 𝔸 W Fml) (o : Option Fml) :
    Start E D₁ T t pf o q → Fits sem (Cfg.one T t c pf o) (E.part q) →
      ∃ gf, Join (E.part q) f gf ∧ Start (E.framed sem t f) D₁ T t p o (q, some gf) ∧
        Fits sem (Cfg.one T t c p o) ((E.framed sem t f).part (q, some gf)) := by
  have hW' := part_W1 (Fml := Fml) hw
  intro hK ⟨z, hF⟩
  obtain ⟨gf, hgf⟩ := hF.join_of_thr (FMap.val_single_self _ _) hpf
  have hp : supp p ⊆ D₁ := fun a ha => hK.part (by
    rw [hW' _ _ _ hpf]
    exact Finset.mem_union_left _ ha)
  have hf : supp f ⊆ D₁ := fun a ha => hK.part (by
    rw [hW' _ _ _ hpf]
    exact Finset.mem_union_right _ ha)
  have hgf' : supp gf ⊆ D₁ := by
    rw [hW' _ _ _ hgf]
    exact Finset.union_subset (hK.env.supp_part (Finset.Subset.refl _) hK.state) hf
  refine ⟨gf, hgf, ⟨hK.env.framed hw hs hK.id hf, hK.id, hK.tbl, hp, hK.tok,
    supports_pair hK.state fun π hπ => congrArg some (supports_iff_supp.2 hgf' π hπ)⟩, z, ?_⟩
  rw [← Cfg.one_setThr T t c p pf o] at hF
  exact (fitsAt_thr_iff (FMap.val_single_self _ _) hpf hgf).1 hF

variable {B : Finset 𝔸} {T : Tbl 𝔸 W Fml} {q : E.Q} {t : 𝔸} {o : Option Fml}
  {gf : Part 𝔸 W Fml}

include hw hs in
theorem frame_sound [MulAction (FinPerm 𝔸) E.Q] (dom : Domain M sem (fun _ => ∅) D c p)
    (sub : D ⊆ B) (start : Start (E.framed sem t f) B T t p o (q, some gf))
    (tok : StopOk sem (fun _ => ∅) o) (fit : Fits sem (Cfg.one T t c p o) gf) :
    FrSound M sem E t f B (Cfg.one T t c p o) (q, some gf) := by
  have nf := dom.free (E.framed sem t f) B (q, some gf) t T o sub start tok fit
  have good := Sound.of_known hw (E := E.framed sem t f) (u := (B, Cfg.one T t c p o, (q, some gf)))
    (start.known (dom.supports.mono sub)) fit (free_iff_no_lFault.mp nf)
  rintro ⟨K, σ, r⟩ run
  refine ⟨good _ run, fun κ x ent => ?_⟩
  exact Reorder.no_principal_stop hw hs dom (E.framed sem t f) B (q, some gf) t T o
    sub start tok fit K σ r run κ x ent K (Finset.Subset.refl _)

include hw hs in
theorem domain_frame (dom : Domain M sem (fun _ => ∅) D c p) (join : Join p f pf) :
    Domain M sem (fun _ => ∅) D c pf := by
  refine ⟨dom.supports, fun E _ B q t T o sub start tok fit => free_iff_no_lFault.mpr ?_⟩
  obtain ⟨gf, gfJoin, named, fits⟩ := frame_start hw hs join E B q t T o start fit
  have ok := frame_sound hw hs dom sub named tok fits
  intro u run
  obtain ⟨v, path, rel⟩ := (frame_sim_of frInv_sound).reach
    (FrRelOf.one (I := fun K σ x _ _ => FrSound M sem E t f K σ x) ok join gfJoin) run
  obtain ⟨safe, noStop⟩ := ok v path
  cases rel with
  | @thr K σ q' a r rf g ht hf _ _ =>
    rintro ⟨i, a', p', ent, fault⟩
    by_cases same : i = t
    · subst i
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((FMap.val_insert_self _ _ _).symm.trans ent))
      exact safe.nofault ⟨t, a, r, ht, fault.unframe hf (fun κ e => noStop κ r (e ▸ ht))⟩
    · exact safe.nofault ⟨i, a', p', (FMap.val_insert_of_ne _ same _).symm.trans ent, fault⟩
  | out _ _ _ => exact safe.nofault
  | done => exact safe.nofault

end SSA.Refinement.Reorder.Proofs
