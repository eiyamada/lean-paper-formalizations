import StabilizationAndConvergence.Basic
import ClassificationSigmaValidity.FiniteDynamics
import ClassificationSigmaValidity.Frames
import ClassificationSigmaValidity.Reduction

/-!
# Dynamics of belief, possibility and knowledge

The first three parts of Theorem 28. All hypotheses on
frames concern the initial model. The finite-successor hypothesis in the
knowledge result is local to one state and one agent.
-/

namespace StabilizationAndConvergence.BeliefDynamics

open ClassificationSigmaValidity

universe u v z
variable {World : Type u} {Atom : Type v} {Agent : Type z} {M N : Model World Atom Agent}
  {w : World} {i : Agent} {φ : Formula Atom Agent}

/-- Part 1. Belief inclusion reverses possibility inclusion. -/
theorem belief_subset_iff_possible_subset :
    belief M w i ⊆ belief N w i ↔ possible N w i ⊆ possible M w i := by
  constructor
  · intro h χ hχ hneg
    exact hχ (h hneg)
  · intro h χ hχ y hy
    by_contra hn
    have hp : Formula.neg χ ∈ possible N w i :=
      (N.satisfies_dia w i (.neg χ)).mpr ⟨y, hy, hn⟩
    obtain ⟨x, hx, hneg⟩ := (M.satisfies_dia w i (.neg χ)).mp (h hp)
    exact hneg (hχ x hx)

theorem possible_eq_of_belief_eq (h : belief M w i = belief N w i) :
    possible M w i = possible N w i :=
  Set.Subset.antisymm (belief_subset_iff_possible_subset.mp h.ge)
    (belief_subset_iff_possible_subset.mp h.le)

/-- The monotone operation F of the manuscript, written as a preimage. -/
def advance (φ : Formula Atom Agent) (A : Set (Formula Atom Agent)) :
    Set (Formula Atom Agent) :=
  {χ | Formula.imp φ (Formula.announcementReduce φ χ) ∈ A}

theorem advance_mono (φ : Formula Atom Agent) : Monotone (advance φ) := by
  intro _ _ h _ hx
  exact h hx

theorem belief_update (M : Model World Atom Agent) (w : World) (i : Agent)
    (φ : Formula Atom Agent) : belief (M.update φ) w i = advance φ (belief M w i) := by
  ext χ
  exact M.satisfies_announcementReduce w φ (.box i χ)

theorem knowledge_update_subset (M : Model World Atom Agent) (w : World) (i : Agent)
    (φ : Formula Atom Agent) : knowledge (M.update φ) w i ⊆ advance φ (knowledge M w i) := by
  intro χ hχ
  exact ⟨(M.satisfies_imp w _ _).mpr fun _ =>
      (M.satisfies_announcementReduce w φ χ).mp hχ.1,
    (belief_update M w i φ ▸ hχ.2 : χ ∈ advance φ (belief M w i))⟩

theorem knowledge_update (i : Agent) (h : M.Satisfies w φ) :
    knowledge (M.update φ) w i = advance φ (knowledge M w i) := by
  refine Set.Subset.antisymm (knowledge_update_subset _ _ _ _) ?_
  intro χ hχ
  refine ⟨(M.satisfies_announcementReduce w φ χ).mpr
    ((M.satisfies_imp w _ _).mp hχ.1 h), ?_⟩
  rw [belief_update]
  exact hχ.2

private theorem transfer (hM : IsK45 M) (v : World)
    (h : knowledge M w i ⊆ truth N v)
    (hv : ∀ χ, N.Satisfies v (.box i χ) ↔ N.Satisfies w (.box i χ)) :
    belief M w i = belief N w i := by
  ext χ
  constructor
  · intro hχ
    exact (hv χ).mp (h (show Formula.box i χ ∈ knowledge M w i from
      ⟨hχ, fun _ hy => (Model.modalAgreement_box hM hy χ).mp hχ⟩))
  · intro hχ
    by_contra hn
    have hk : Formula.neg (.box i χ) ∈ knowledge M w i :=
      ⟨hn, fun _ hy hb => hn ((Model.modalAgreement_box hM hy χ).mpr hb)⟩
    exact h hk ((hv χ).mpr hχ)

private theorem belief_eq_of_subset (hM : IsK45 M) (hN : IsK45 N)
    (h : belief M w i ⊆ belief N w i) (v : World) (hv : N.rel i w v) :
    belief M w i = belief N w i :=
  transfer hM v (fun ⦃_⦄ hχ => h hχ.2 v hv)
    (fun χ => (Model.modalAgreement_box hN hv χ).symm)

private theorem belief_eq_of_knowledge_subset (hM : IsK45 M)
    (h : knowledge M w i ⊆ knowledge N w i) : belief M w i = belief N w i :=
  transfer hM w (fun ⦃_⦄ hχ => (h hχ).1) (fun _ => Iff.rfl)

/-- When two truth sets differ, inclusion of knowledge forces every belief
from the first model to be true at the second point. -/
private theorem belief_subset_truth (h : knowledge M w i ⊆ knowledge N w i)
    (hne : truth M w ≠ truth N w) : belief M w i ⊆ truth N w := by
  intro χ hχ
  by_contra hn
  have ht : truth M w ⊆ truth N w := by
    intro η hη
    have hk : Formula.or χ η ∈ knowledge M w i :=
      ⟨(M.satisfies_or w χ η).mpr (.inr hη),
        fun y hy => (M.satisfies_or y χ η).mpr (.inl (hχ y hy))⟩
    exact ((N.satisfies_or w χ η).mp (h hk).1).resolve_left hn
  apply hne
  refine Set.Subset.antisymm ht ?_
  intro η hη
  by_contra hneg
  exact ht (show Formula.neg η ∈ truth M w from hneg) hη

/-- Remark 29. For the announcement itself, impossibility makes the entire possibility
set empty and belief universal at every strictly later stage. -/
theorem impossible_tail (M : Model World Atom Agent) (w : World) (i : Agent)
    (φ : Formula Atom Agent) (n : Nat)
    (h : φ ∉ possible (M.iterateUpdate φ n) w i) (m : Nat) (hm : n < m) :
    possible (M.iterateUpdate φ m) w i = ∅ ∧ belief (M.iterateUpdate φ m) w i = Set.univ := by
  have empty (y : World) (hy : (M.iterateUpdate φ m).rel i w y) : False := by
    have hs := M.iterateUpdate_rel_antitone φ (Nat.succ_le_of_lt hm) hy
    exact h (((M.iterateUpdate φ n).satisfies_dia w i φ).mpr ⟨y, hs⟩)
  constructor
  · ext χ
    exact iff_of_false (fun hχ => hχ fun y hy => (empty y hy).elim) id
  · exact Set.eq_univ_of_forall fun _ y hy => (empty y hy).elim

section Stages

variable (M : Model World Atom Agent) (w : World) (i : Agent) (φ : Formula Atom Agent)

local notation "B" n:max => belief (M.iterateUpdate φ n) w i
local notation "D" n:max => possible (M.iterateUpdate φ n) w i
local notation "K" n:max => knowledge (M.iterateUpdate φ n) w i
local notation "T" n:max => truth (M.iterateUpdate φ n) w

/-- Part 2, both directions of propagation, starting with the given step. -/
theorem belief_monotonicity (n : Nat) :
    (B n ⊆ B (n+1) → ∀ m ≥ n, B m ⊆ B (m+1)) ∧
    (B (n+1) ⊆ B n → ∀ m ≥ n, B (m+1) ⊆ B m) := by
  have step (r : Nat) : B (r+1) = advance φ (B r) :=
    belief_update _ _ _ _
  constructor <;> intro h m hm <;> induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    rw [step m, step (m+1)]
    exact advance_mono φ ih

theorem possible_monotonicity (n : Nat) :
    (D n ⊆ D (n+1) → ∀ m ≥ n, D m ⊆ D (m+1)) ∧
    (D (n+1) ⊆ D n → ∀ m ≥ n, D (m+1) ⊆ D m) := by
  simp only [← belief_subset_iff_possible_subset]
  exact (belief_monotonicity M w i φ n).symm

theorem belief_constant (n : Nat) (h : B n = B (n+1)) :
    ∀ m ≥ n, B m = B n := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    calc
      B (m+1) = advance φ (B m) := belief_update _ _ _ _
      _ = advance φ (B n) := congrArg (advance φ) ih
      _ = B n := (belief_update _ _ _ _).symm.trans h.symm

/-- Part 2, K45. A comparison in either direction, of either family,
fixes both families from the following step. -/
theorem belief_possible_stable_k45 (hM : IsK45 M) (n : Nat)
    (h : B n ⊆ B (n+1) ∨ B (n+1) ⊆ B n ∨
         D n ⊆ D (n+1) ∨ D (n+1) ⊆ D n) :
    ∀ m ≥ n+1, B m = B (n+1) ∧ D m = D (n+1) := by
  intro m hm
  suffices hb : B m = B (n+1) from ⟨hb, possible_eq_of_belief_eq hb⟩
  by_cases hv : ∃ y, (M.iterateUpdate φ (n+1)).rel i w y
  · obtain ⟨y, hy⟩ := hv
    have h₀ := Model.iterateUpdate_isK45 hM φ n
    have h₁ := Model.iterateUpdate_isK45 hM φ (n+1)
    have hcomp : B n ⊆ B (n+1) ∨ B (n+1) ⊆ B n := by
      simp only [← belief_subset_iff_possible_subset] at h
      exact h.elim Or.inl (fun h' => h'.elim Or.inr Or.symm)
    have he : B n = B (n+1) := by
      rcases hcomp with hf | hr
      · exact belief_eq_of_subset h₀ h₁ hf y hy
      · exact (belief_eq_of_subset h₁ h₀ hr y hy.1).symm
    exact (belief_constant M w i φ n he m (by omega)).trans he
  · ext χ
    exact iff_of_true (fun y hy => (hv ⟨y, M.iterateUpdate_rel_antitone φ hm hy⟩).elim)
      (fun y hy => (hv ⟨y, hy⟩).elim)

/-- Part 3. The increasing and decreasing cases require different starting
indices for the truth assumption. -/
theorem knowledge_monotonicity (n : Nat) :
    (K n ⊆ K (n+1) → (∀ m ≥ n+1, φ ∈ T m) →
      ∀ m ≥ n, K m ⊆ K (m+1)) ∧
    (K (n+1) ⊆ K n → (∀ m ≥ n, φ ∈ T m) →
      ∀ m ≥ n, K (m+1) ⊆ K m) := by
  have step (s t : Nat) (h : K s ⊆ K t) (ht : φ ∈ T t) :
      K (s+1) ⊆ K (t+1) := by
    have he : K (t+1) = advance φ (K t) := knowledge_update i ht
    rw [he]
    exact Set.Subset.trans (knowledge_update_subset _ _ _ _) (advance_mono φ h)
  constructor <;> intro h ht m hm <;> induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m hm ih => exact step _ _ ih (ht _ (by omega))

private theorem eventually_believes (hfin : {y | M.rel i w y}.Finite) :
    ∃ q, ∀ r ≥ q, φ ∈ B r := by
  let S := {y | M.rel i w y}
  letI : Finite S := hfin
  let s : Nat → Set S := fun r => {y | (M.iterateUpdate φ r).rel i w y.val}
  have hs : Antitone s := by
    intro _ _ h _ hy
    exact M.iterateUpdate_rel_antitone φ h hy
  obtain ⟨q, hq⟩ := FiniteDynamics.antitoneSet_eventually_constant s hs
  refine ⟨q, fun r hr y hy => ?_⟩
  let v : S := ⟨y, (M.iterateUpdate_rel_iff φ r i w y).mp hy |>.1⟩
  have hv : v ∈ s (r+1) := by rw [hq _ (by omega), ← hq r hr]; exact hy
  exact (show (M.iterateUpdate φ (r+1)).rel i w y from hv).2

/-- Part 3, K45. Only the *initial* successor set at the selected point
for this agent is assumed finite. -/
theorem knowledge_stable_k45 (hM : IsK45 M) (hfin : {y | M.rel i w y}.Finite)
    (n : Nat) (h : K n ⊆ K (n+1) ∨ K (n+1) ⊆ K n) :
    ∀ m ≥ n+1, K m = K (n+1) := by
  have he : B n = B (n+1) :=
    h.elim (belief_eq_of_knowledge_subset (Model.iterateUpdate_isK45 hM φ n))
      (fun hr => (belief_eq_of_knowledge_subset (Model.iterateUpdate_isK45 hM φ (n+1)) hr).symm)
  have hb := belief_constant M w i φ n he
  by_cases ht : T n = T (n+1)
  · have ht' (m : Nat) (hm : n ≤ m) : T m = T n := by
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m _ ih =>
        refine Eq.trans ?_ ht.symm
        ext χ
        exact ((M.iterateUpdate φ m).satisfies_announcementReduce w φ χ).trans
          ((Set.ext_iff.mp ih _).trans
            ((M.iterateUpdate φ n).satisfies_announcementReduce w φ χ).symm)
    intro m hm
    change T m ∩ B m = T (n+1) ∩ B (n+1)
    rw [ht' m (by omega), ht, hb m (by omega), he]
  obtain ⟨q, hq⟩ := eventually_believes M w i φ hfin
  have hφ : φ ∈ B n := by rw [← hb (max n q) (le_max_left n q)]; exact hq _ (le_max_right n q)
  have persist (t : Nat) (hk : K t = B n) (m : Nat) (hm : t ≤ m) :
      K m = B n := by
    induction m, hm using Nat.le_induction with
    | base => exact hk
    | succ m _ ih =>
      have hkm : φ ∈ K m := ih.symm ▸ hφ
      calc
        K (m+1) = advance φ (K m) := knowledge_update i hkm.1
        _ = advance φ (B n) := congrArg (advance φ) ih
        _ = B n := (belief_update _ _ _ _).symm.trans he.symm
  have hnext : K (n+1) = B n := by
    rcases h with hf | hr
    · change T (n+1) ∩ B (n+1) = B n
      rw [← he]
      exact Set.inter_eq_self_of_subset_right (belief_subset_truth hf ht)
    · apply persist n _ _ (Nat.le_succ n)
      change T n ∩ B n = B n
      rw [he]
      exact Set.inter_eq_self_of_subset_right (belief_subset_truth hr (Ne.symm ht))
  exact fun m hm => (persist (n+1) hnext m hm).trans hnext.symm

end Stages

end StabilizationAndConvergence.BeliefDynamics
