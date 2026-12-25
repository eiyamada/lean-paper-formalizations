import StabilizationAndConvergence.Prescribed
import ClassificationSigmaValidity.Reduction

/-!
# Anticipating each finite observation

In the construction of Theorem 28(4), the root and its unique successor
agree on the observation at every stage. The concluding remarks use this
agreement to evaluate knowledge of each future observation at stage zero.
-/

namespace StabilizationAndConvergence.Prescribed

open ClassificationSigmaValidity State

universe u v
variable {Atom : Type u} {Agent : Type v}
  (p : Atom) (i : Agent) (a : Nat → Bool) (n : Nat)

/-- The static reduction of the manuscript's χₙ = [↑φ]ⁿψ. -/
def forecast : Formula Atom Agent :=
  Formula.iteratedAnnouncementReduce (alive p i) n (observe p i)

/-- The announcement is known throughout the orbit, including at stage zero. -/
theorem announcement_known :
    alive p i ∈ knowledge ((model p i true a 0).iterateUpdate (alive p i) n) root i := by
  rw [iterate_alive]
  refine ⟨?_, (box_at_root p i a n _).mpr (alive_hub p i true a n)⟩
  exact (Model.satisfies_dia _ _ _ _).mpr
    ⟨hub, ⟨rfl, rfl, rfl⟩, (Model.satisfies_imp _ _ _ _).mpr id⟩

/-- The agent's knowledge of ψ at stage n follows the prescribed bit. -/
theorem observation_known_iff :
    observe p i ∈ knowledge ((model p i true a 0).iterateUpdate (alive p i) n) root i ↔
      a n = true := by
  rw [iterate_alive]
  obtain ⟨hr, hh⟩ := observation_agreement p i a n
  exact ⟨fun h => hr.mp h.1, fun h =>
    ⟨hr.mpr h, (box_at_root p i a n _).mpr (hh.mpr h)⟩⟩

/-- Both signs of the prediction are evaluated in the original model. -/
theorem anticipation_iff :
    (forecast p i n ∈ knowledge (model p i true a 0) root i ↔ a n = true) ∧
    ((forecast p i n).neg ∈ knowledge (model p i true a 0) root i ↔ a n = false) := by
  have reduce (x : State) :
      (model p i true a 0).Satisfies x (forecast p i n) ↔
      (model p i true a n).Satisfies x (observe p i) := by
    rw [forecast, ← Model.satisfies_iteratedAnnouncementReduce, iterate_alive]
  obtain ⟨hr, hh⟩ := observation_agreement p i a n
  simp only [knowledge, Set.mem_inter_iff, truth, belief, Set.mem_setOf_eq,
    box_at_root, Model.satisfies_neg, reduce, hr, hh, and_self]
  cases a n <;> simp

/-- Concluding remarks, Kᵢχₙ ∨ Kᵢ¬χₙ for every finite n. -/
theorem anticipation :
    forecast p i n ∈ knowledge (model p i true a 0) root i ∨
    (forecast p i n).neg ∈ knowledge (model p i true a 0) root i := by
  rw [(anticipation_iff p i a n).1, (anticipation_iff p i a n).2]
  cases a n <;> simp

end StabilizationAndConvergence.Prescribed
