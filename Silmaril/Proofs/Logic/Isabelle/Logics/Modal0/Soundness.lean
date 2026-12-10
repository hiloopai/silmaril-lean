module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Semantics

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Modal0

open Silmaril.Logic Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.Modal0
open Form Judgment
variable {k : Frame} {m : Model k} {M : Modal.Model atoms} {L R : Context} {w : M.World}

private theorem seq_iff :
    sat m (.seq L R) ↔ ∀ w, AllTrue m.val w L → AllFalse m.val w R → False := by
  simp [sat, LK0.Holds, AllTrue, AllFalse]

@[local simp] private theorem pos_append : AllTrue M w (L ++ R) ↔ AllTrue M w L ∧ AllTrue M w R := by
  simp [AllTrue, or_imp, forall_and]
@[local simp] private theorem neg_append : AllFalse M w (L ++ R) ↔ AllFalse M w L ∧ AllFalse M w R := by
  simp [AllFalse, or_imp, forall_and]
@[local simp] private theorem pos_cons {p} : AllTrue M w (p :: L) ↔ p.holds M w ∧ AllTrue M w L := by
  simp [AllTrue]
@[local simp] private theorem neg_cons {p} : AllFalse M w (p :: L) ↔ ¬ p.holds M w ∧ AllFalse M w L := by
  simp [AllFalse]

private theorem left {w v} (h : m.val.accessible w v) (e : Star k .left L R) :
    AllTrue m.val w L → AllTrue m.val v R := by
  induction e with
  | nil => simp [AllTrue]
  | skip _ _ ih => exact fun hl => ih (pos_cons.mp hl).2
  | take p _ ih =>
    intro hl
    obtain ⟨b, g⟩ := pos_cons.mp hl
    apply pos_cons.mpr
    refine ⟨?_, ih g⟩
    unfold Frame.take
    split
    · exact b v h
    · rename_i tr
      exact fun u hu => b u (m.property.2.1 tr w v u h hu)

private theorem right {w v} (h : m.val.accessible w v) (e : Star k .right L R) :
    AllFalse m.val w L → AllFalse m.val v R := by
  induction e with
  | nil => simp [AllFalse]
  | skip _ _ ih => exact fun hl => ih (neg_cons.mp hl).2
  | take p _ ih =>
    intro hl
    obtain ⟨d, g⟩ := neg_cons.mp hl
    apply neg_cons.mpr
    refine ⟨?_, ih g⟩
    unfold Frame.take
    split
    · exact fun hv => d ⟨v, h, hv⟩
    · rename_i tr
      rintro ⟨u, hu, hp⟩
      exact d ⟨u, m.property.2.1 tr w v u h hu, hp⟩

private theorem selected {s} (e : Star .s43 s L R) :
    R ⊆ L ∧ ∃ ps : Context, R = ps.map s.modal := by
  induction e with
  | nil => exact ⟨fun _ h => h, [], rfl⟩
  | skip p _ ih => exact ⟨fun _ h => List.mem_cons_of_mem _ (ih.1 h), ih.2⟩
  | take p _ ih =>
    obtain ⟨sub, ps, rfl⟩ := ih
    exact ⟨by simpa [Frame.take] using List.cons_subset_cons (s.modal p) sub, p :: ps, rfl⟩

/-- Among finitely many requested witnesses, one is accessible from the
origin and can still reach a witness for every request. No well-order is needed. -/
private theorem earliest (m : Model .s43) (w : m.val.World) (ps : Context)
    (ne : ps ≠ []) (h : ∀ p ∈ ps, (dia p).holds m.val w) :
    ∃ v, m.val.accessible w v ∧ (∃ p ∈ ps, p.holds m.val v) ∧
      ∀ p ∈ ps, (dia p).holds m.val v := by
  induction ps with
  | nil => exact (ne rfl).elim
  | cons p ps ih =>
    obtain ⟨u, hu, hp⟩ := h p (by simp)
    have hd : (dia p).holds m.val u := ⟨u, m.property.1 u, hp⟩
    by_cases e : ps = []
    · subst ps
      exact ⟨u, hu, ⟨p, by simp, hp⟩, by simpa using hd⟩
    obtain ⟨v, hv, ⟨q, hq, hqv⟩, hall⟩ := ih e (fun a ha => h a (by simp [ha]))
    rcases m.property.2.2 rfl w u v hu hv with huv | hvu
    · refine ⟨u, hu, ⟨p, by simp, hp⟩, ?_⟩
      simp only [List.forall_mem_cons]
      refine ⟨hd, fun a ha => ?_⟩
      obtain ⟨z, hz, haz⟩ := hall a ha
      exact ⟨z, m.property.2.1 (by decide) u v z huv hz, haz⟩
    · exact ⟨v, hv, ⟨q, by simp [hq], hqv⟩,
        List.forall_mem_cons.mpr ⟨⟨u, hvu, hp⟩, hall⟩⟩

private theorem pi_sound (m : Model .s43) {B X Y D : Context}
    (ne : X ++ Y ≠ []) (b : Star .s43 .left L B) (x : Star .s43 .right L X)
    (y : Star .s43 .left R Y) (d : Star .s43 .right R D)
    (hp : sat m (.pi [] X [] Y B D)) : sat m (.seq L R) := by
  obtain ⟨sx, ps, rfl⟩ := selected x
  obtain ⟨sy, qs, rfl⟩ := selected y
  simp only [Side.modal] at *
  apply seq_iff.mpr
  intro w hl hr
  have hn : ps ++ qs.map neg ≠ [] := by simpa using ne
  have requests : ∀ p ∈ ps ++ qs.map neg, (dia p).holds m.val w := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hl _ (sx (List.mem_map_of_mem ha))
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      have hq' := hr _ (sy (List.mem_map_of_mem hq))
      simpa [Form.holds] using hq'
  obtain ⟨v, hv, ⟨p, hpm, hpv⟩, ha⟩ := earliest m w _ hn requests
  have hx : AllTrue m.val v (ps.map dia) := by
    intro a hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    exact ha q (List.mem_append_left _ hq)
  have hy : AllFalse m.val v (qs.map box) := by
    intro a hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    obtain ⟨u, hu, hnq⟩ := ha (neg q) (List.mem_append_right _ (List.mem_map_of_mem hq))
    exact fun hb => hnq (hb u hu)
  obtain ⟨nx, ny⟩ := hp v (pos_append.mpr ⟨hx, left hv b hl⟩) (neg_append.mpr ⟨hy, right hv d hr⟩)
  rcases List.mem_append.mp hpm with hm | hm
  · exact nx p (List.mem_map_of_mem hm) hpv
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    exact hpv (ny q (List.mem_map_of_mem hq))

theorem locallySound (k : Frame) : (system (.regular k)).LocallySound (@sat k) := by
  intro m r ps c h hp
  cases h with
  | lk step =>
    intro w
    apply LK0.step_sound (v := fun p => p.holds m.val w)
      ⟨id, fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩ step
    exact fun z hz => hp _ (List.mem_map_of_mem hz) w
  | star0 => exact .nil
  | star1 s p => exact .take p (hp _ (List.mem_cons_self ..))
  | star2 s p => exact .skip p (hp _ (List.mem_cons_self ..))
  | boxL E p F G =>
    simp only [List.forall_mem_singleton, seq_iff, pos_append, pos_cons] at hp ⊢
    rintro w ⟨he, hb, hf⟩ hg
    refine hp w ⟨⟨he, hb w (m.property.1 w), hf⟩, ?_⟩ hg
    unfold Frame.copy
    split <;> simp [AllTrue, hb]
  | diaR E F p G =>
    simp only [List.forall_mem_singleton, seq_iff, neg_append, neg_cons] at hp ⊢
    rintro w he ⟨hf, hd, hg⟩
    refine hp w he ⟨⟨hf, fun h => hd ⟨w, m.property.1 w, h⟩, hg⟩, ?_⟩
    unfold Frame.copy
    split <;> simp [AllFalse, hd]
  | boxR _ E F G E' F' G' p =>
    simp only [List.forall_mem_cons, seq_iff, neg_append, neg_cons] at hp ⊢
    obtain ⟨e, f, g, z, _⟩ := hp
    rintro w he ⟨hf, hb, hg⟩
    apply hb
    intro v hv
    by_contra hn
    exact z v (left hv e he) ⟨right hv f hf, hn, right hv g hg⟩
  | diaL _ E F G E' F' G' p =>
    simp only [List.forall_mem_cons, seq_iff, pos_append, pos_cons] at hp ⊢
    obtain ⟨e, f, g, z, _⟩ := hp
    rintro w ⟨he, ⟨v, hv, hd⟩, hf⟩ hg
    exact z v ⟨left hv e he, hd, left hv f hf⟩ (right hv g hg)
  | s43pi0 => simp [sat, PiHolds]
  | s43pi1 _ p L' L R B D =>
    simp only [List.forall_mem_cons, seq_iff] at hp
    obtain ⟨pi, z, _⟩ := hp
    simp only [sat, PiHolds, List.nil_append, pos_append, pos_cons, neg_append] at pi z ⊢
    rintro w ⟨⟨hl', hd, hl⟩, hb⟩ hr
    obtain ⟨a, b⟩ := pi w ⟨⟨⟨hd, hl'⟩, hl⟩, hb⟩ hr
    refine ⟨fun q h hq => ?_, b⟩
    rcases List.mem_cons.mp h with eq | hm
    · cases eq
      exact z w ⟨⟨hl', hq, hl⟩, hb⟩ hr
    · exact a q hm hq
  | s43pi2 _ p L R' R B D =>
    simp only [List.forall_mem_cons, seq_iff] at hp
    obtain ⟨pi, z, _⟩ := hp
    simp only [sat, PiHolds, List.append_nil, neg_append, neg_cons, pos_append] at pi z ⊢
    rintro w hl ⟨⟨hr', hb, hr⟩, hd⟩
    obtain ⟨a, b⟩ := pi w hl ⟨⟨⟨hb, hr'⟩, hr⟩, hd⟩
    refine ⟨a, fun q h => ?_⟩
    rcases List.mem_cons.mp h with eq | hm
    · cases eq
      by_contra hn
      exact z w hl ⟨⟨hr', hn, hr⟩, hd⟩
    · exact b q hm
  | pi1 eq _ _ _ _ _ _ _ _ active | pi2 eq _ _ _ _ _ _ _ _ active =>
    change k = .s43 at eq
    subst k
    simp only [List.forall_mem_cons] at hp
    obtain ⟨b, x, y, d, pi, _⟩ := hp
    exact pi_sound m (active.resolve_left (by decide)) b x y d pi

theorem literal_sound : (system .literal).LocallySound literalSat := by
  intro m r ps c h hp
  cases h with
  | star0 => exact .nil
  | star1 _ p => exact .take p (hp _ (List.mem_cons_self ..))
  | star2 _ p => exact .skip p (hp _ (List.mem_cons_self ..))
  | _ => trivial

end Silmaril.Proofs.Logic.Isabelle.Logics.Modal0
