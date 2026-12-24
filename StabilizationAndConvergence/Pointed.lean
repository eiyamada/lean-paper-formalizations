import StabilizationAndConvergence.Compactness
import StabilizationAndConvergence.Iteration

/-! # Theorem 21. Stabilization at a distinguished world -/

namespace StabilizationAndConvergence

open ClassificationSigmaValidity
open EventualAndStrongEventualNotionsInPublicAnnouncements
open PropertiesOfPublicAnnouncementsAsOperators

variable {World Atom Agent Other : Type} {M : Model World Atom Agent}
  {A : Model Other Atom Agent} {φ : Formula Atom Agent} {x : World} {a : Other}

def EventuallyCommon (M : Model World Atom Agent) (x : World) (φ : Formula Atom Agent) :=
  ∃ N, Common (M.iterateUpdate φ N) x φ

def GeneratedStable (M : Model World Atom Agent) (x : World) (φ : Formula Atom Agent) :=
  ∃ N, ∀ n, N ≤ n → SameGenerated (M.iterateUpdate φ N) (M.iterateUpdate φ n) x

theorem generatedStable_iff : GeneratedStable M x φ ↔ EventuallyCommon M x φ := by
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, generated_step_iff_common.mp (hN (N+1) (Nat.le_succ _))⟩
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Model.iterateUpdate_add]
    simpa only [ordinalUpdate_natCast] using common_sameGenerated hN (k : Ordinal)

theorem EventuallyCommon.stable (h : EventuallyCommon M x φ) : PointStable M x φ := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Model.iterateUpdate_add]
  exact common_finite_permanent hN k

theorem PointStable.pointwise (h : PointStable M x φ) : Pointwise M x φ := by
  obtain ⟨N, hN⟩ := h
  exact fun ψ => ⟨N, fun n hn => hN n hn ψ⟩

/-- Transfer the nested boxes along the particular positive path being tested.
This avoids a finite conjunction over all agents. -/
theorem EquivalentAt.common (he : EquivalentAt M x A a) (hc : Common A a φ) :
    Common M x φ := by
  intro y path
  induction path generalizing φ with
  | single e =>
    obtain ⟨i, hi⟩ := e
    exact (he (.box i φ)).mpr (fun z hz => hc z (.single ⟨i, hz⟩)) _ hi
  | tail _ e ih =>
    obtain ⟨i, hi⟩ := e
    exact ih (φ := .box i φ) (fun z hz t ht => hc t (hz.tail ⟨i, ht⟩)) _ hi

/-- The hypothesis concerns only the submodel generated from the initial point. -/
theorem generated_imageFinite (hf : ImageFinite (M.generatedSubmodel x))
    (φ : Formula Atom Agent) :
    LogicalLimit M x φ (ordinalUpdate M φ Ordinal.omega0) x ∧
    Common (ordinalUpdate M φ Ordinal.omega0) x φ := by
  have hu : M.ForwardClosed (M.generatedSet x) := M.generatedSet_forwardClosed x
  have huω : (ordinalUpdate M φ Ordinal.omega0).ForwardClosed (M.generatedSet x) :=
    forwardClosed_ordinal hu φ Ordinal.omega0
  obtain ⟨hlim, hfix⟩ := imageFinite_omega hf φ
  have hrest : ordinalUpdate (M.generatedSubmodel x) φ Ordinal.omega0 =
      (ordinalUpdate M φ Ordinal.omega0).restrict (M.generatedSet x) :=
    ordinal_restrict hu φ _
  constructor
  · intro ψ
    obtain ⟨N, hN⟩ := hlim (M.generatedPoint x) ψ
    refine ⟨N, fun n hn => ?_⟩
    have H := hN n hn
    change ((M.restrict (M.generatedSet x)).iterateUpdate φ n).Satisfies (M.generatedPoint x) ψ ↔
      (ordinalUpdate (M.generatedSubmodel x) φ Ordinal.omega0).Satisfies (M.generatedPoint x) ψ at H
    rw [hrest, ← M.restrict_iterateUpdate_eq _ hu φ n,
      Model.restrict_satisfies_iff _ _ huω,
      Model.restrict_satisfies_iff _ _ (Model.forwardClosed_iterateUpdate hu φ n)] at H
    exact H
  · have hmut := (stable_iff_mutual _).mp hfix
    rw [hrest] at hmut
    intro y hy
    obtain ⟨z, hz, i, hzy⟩ := Relation.TransGen.tail'_iff.mp hy
    have hsub : ∀ t, (ordinalUpdate M φ Ordinal.omega0).Reachable x t → t ∈ M.generatedSet x :=
      fun _ => Relation.ReflTransGen.mono fun u v ⟨j, e⟩ =>
        ⟨j, ((ordinalUpdate_rel_iff M φ _ j u v).mp e).1⟩
    let Y : M.generatedSet x := ⟨y, hsub y hy.to_reflTransGen⟩
    exact (Model.restrict_satisfies_iff _ _ huω Y φ).mp (hmut i ⟨z, hsub z hz⟩ Y hzy)

theorem pointStable_iff_of_imageFinite (hf : ImageFinite (M.generatedSubmodel x)) :
    PointStable M x φ ↔ EventuallyCommon M x φ := by
  refine ⟨?_, EventuallyCommon.stable⟩
  rintro ⟨N, hN⟩
  obtain ⟨hl, hc⟩ := generated_imageFinite hf φ
  refine ⟨N, EquivalentAt.common ?_ hc⟩
  intro ψ
  obtain ⟨K, hK⟩ := hl ψ
  exact (hN (max N K) (le_max_left _ _) ψ).symm.trans (hK _ (le_max_right _ _))

theorem pointed_stabilization (M : Model World Atom Agent) (x : World) (φ : Formula Atom Agent) :
    (HasLimit M x φ ↔ Pointwise M x φ) ∧
    (PointStable M x φ → Pointwise M x φ) ∧
    (EventuallyCommon M x φ → PointStable M x φ) ∧
    (EventuallyCommon M x φ ↔ GeneratedStable M x φ) :=
  ⟨hasLimit_iff_pointwise, PointStable.pointwise, EventuallyCommon.stable, generatedStable_iff.symm⟩

end StabilizationAndConvergence
