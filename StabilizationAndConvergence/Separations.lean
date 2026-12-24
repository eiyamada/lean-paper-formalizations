import StabilizationAndConvergence.Paths
import StabilizationAndConvergence.Models
import StabilizationAndConvergence.LogicalConvergence

/-! # The strict implications and the comparisons at the limit -/

namespace StabilizationAndConvergence

open ClassificationSigmaValidity
open EventualAndStrongEventualNotionsInPublicAnnouncements
open Examples Examples.State Paths

/-- Definition 25 asks for a positive threshold. Allowing zero gives the same
predicate, since a constant tail can always be shortened. -/
theorem positive_threshold {α : Type*} (s : Nat → α) :
    StableModulo Eq s ↔ ∃ N, 1 ≤ N ∧ ∀ n ≥ N, s n = s N := by
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N+1, by omega, fun n hn => (hN n (by omega)).trans (hN _ (Nat.le_succ N)).symm⟩
  · rintro ⟨N, _, h⟩
    exact ⟨N, h⟩

/-- Remark 16. Convergence at the centre coexists with failure even of
global logical stabilization. -/
theorem marked_separation {Agent : Type} (i : Agent) :
    HasLimit (stage i false true 0) c (live i) ∧
    ¬ PointStable (stage i false true 0) c (live i) ∧
    ¬ StableModulo GloballyEquivalent ((stage i false true 0).iterateUpdate (live i)) := by
  refine ⟨⟨_, _, _, marked_logical_limit i⟩, (pointwise_without_stabilization i).2, ?_⟩
  rintro ⟨N, hN⟩
  obtain ⟨hn, hp⟩ := marker_global_change i N
  exact hn ((hN _ (Nat.le_succ N) _).mp hp)

/-- Remarks 19 and 20. The same example separates all three comparisons
at finite stages from equality, and from the comparison at omega. -/
theorem path_separation :
    let f := (path 0).iterateUpdate (live ())
    let L := ordinalUpdate (path 0) (live ()) Ordinal.omega0
    StableModulo Isomorphic f ∧ StableModulo TotallyBisimilar f ∧
      StableModulo GloballyEquivalent f ∧ ¬ StableModulo Eq f ∧
      ¬ Isomorphic L (path 0) ∧ ¬ TotallyBisimilar L (path 0) ∧
      ¬ GloballyEquivalent L (path 0) := by
  have h : ¬ GloballyEquivalent (ordinalUpdate (path 0) (live ()) Ordinal.omega0) (path 0) :=
    fun he => path_limit_change.2 ((he _).mp path_limit_change.1)
  exact ⟨path_stable_modulo, ⟨0, fun n _ => (path_isomorphic n).total⟩,
    ⟨0, fun n _ => (path_isomorphic n).total.global⟩,
    point_stable_without_model_stability.2, fun hi => h hi.total.global,
    fun hb => h hb.global, h⟩

/-- Theorem 26 (5) does not imply (4), even allowing the putative
knowledge limit to have a different underlying frame. -/
theorem whether_not_knowledge {Agent : Type} (i : Agent) :
    HasObservation .W (stage i true false 0) w (live i) ∧
    ¬ HasObservation .K (stage i true false 0) w (live i) := by
  obtain ⟨hw, hk⟩ := whether_without_knowledge i
  refine ⟨⟨State, stage i true false 0, w, hw⟩, ?_⟩
  rintro ⟨V, M, x, hx⟩
  exact hk (knowledge M x i) (hx i)

end StabilizationAndConvergence
