import StabilizationAndConvergence.Paths
import StabilizationAndConvergence.Models
import StabilizationAndConvergence.LogicalConvergence

/-! # The strict implications and the comparisons at the limit -/

namespace StabilizationAndConvergence

open ClassificationSigmaValidity
open EventualAndStrongEventualNotionsInPublicAnnouncements
open Examples Examples.State Paths

/-- Definition 25 allows stage zero. One can also take a positive threshold
by shortening a constant tail. -/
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

/-- The concluding remarks on Remark 16. Each truthful announcement
brings a new item of knowledge to the centre. -/
theorem marked_knowledge_gain {Agent : Type} (i : Agent) (n : Nat) :
    let f := (stage i false true 0).iterateUpdate (live i)
    (f n).Satisfies c (live i) ∧
      Formula.neg (.atom n) ∈ knowledge (f (n+1)) c i \ knowledge (f n) c i := by
  dsimp only
  refine ⟨?_, ⟨?_, (marker_global_change i n).2 c⟩, ?_⟩
  · rw [orbit]
    exact live_centre i false true n
  · rw [orbit]
    exact fun h => State.noConfusion h.2
  · exact fun h => (marker i n n).mpr le_rfl h.2

section Marked

variable {Agent : Type} (i : Agent)

/-- A state with an outgoing arrow but no path of length two. -/
private def oneStep : Formula Nat Agent :=
  .conj (live i) (.neg (.dia i (live i)))

private theorem centre_sees_oneStep (n : Nat) :
    (stage i false true n).Satisfies c (.dia i (oneStep i)) ∧
    ¬ (stage i false true n).Satisfies c (oneStep i) := by
  have e : (stage i false true n).rel i c (u (n+1)) :=
    ⟨rfl, Nat.le_succ n, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  have hv := (live_height i false true n (n+1)).mpr (Nat.lt_succ_self n)
  refine ⟨(Model.satisfies_dia _ _ _ _).mpr ⟨u (n+1), e, hv, ?_⟩,
    fun h => h.2 ((Model.satisfies_dia _ _ _ _).mpr ⟨u (n+1), e, hv⟩)⟩
  rintro hd
  obtain ⟨y, hy, hl⟩ := (Model.satisfies_dia _ _ _ _).mp hd
  cases y with
  | w | c => simp [stage] at hy
  | u k =>
    have hk := (live_height i false true n k).mp hl
    simp [stage] at hy
    omega

private theorem eventually_not_oneStep (x : State) :
    ∃ N, ∀ n ≥ N, ¬ (stage i false true n).Satisfies x (oneStep i) := by
  cases x with
  | c => exact ⟨0, fun n _ => (centre_sees_oneStep i n).2⟩
  | w =>
    refine ⟨0, fun n _ h => ?_⟩
    obtain ⟨y, hy, _⟩ := (Model.satisfies_dia _ _ _ _).mp h.1
    exact outer_isolated i true n i y hy
  | u k => exact ⟨k, fun n hn h => (Nat.not_lt_of_le hn) ((live_height i false true n k).mp h.1)⟩

/-- Theorem 18. Each state eventually falsifies χ, yet the centre always
satisfies ◇ᵢχ. No single model on this carrier can realize both facts. -/
theorem marked_no_statewise_limit : ¬ HasStatewiseLimit (stage i false true 0) (live i) := by
  rintro ⟨B, hB⟩
  obtain ⟨N, hN⟩ := hB c (.dia i (oneStep i))
  have hd : B.Satisfies c (.dia i (oneStep i)) := by
    apply (hN N le_rfl).mp
    change ((stage i false true 0).iterateUpdate (live i) N).Satisfies c (.dia i (oneStep i))
    rw [orbit]
    exact (centre_sees_oneStep i N).1
  obtain ⟨x, _, hx⟩ := (Model.satisfies_dia _ _ _ _).mp hd
  obtain ⟨K, hK⟩ := hB x (oneStep i)
  obtain ⟨L, hL⟩ := eventually_not_oneStep i x
  have ht : ((stage i false true 0).iterateUpdate (live i) (max K L)).Satisfies x (oneStep i) :=
    (hK _ (le_max_left _ _)).mpr hx
  rw [orbit] at ht
  exact hL _ (le_max_right _ _) ht

/-- Theorem 18. The same model separates (2) → (1) and (8) → (1). -/
theorem marked_strictness :
    let A := stage i false true 0
    (∀ x, Pointwise A x (live i)) ∧ ¬ (∀ x, PointStable A x (live i)) ∧
      ¬ HasStatewiseLimit A (live i) :=
  ⟨marked_pointwise i, fun h => marked_not_stable i (h c), marked_no_statewise_limit i⟩

end Marked

theorem path_imageFinite : PropertiesOfPublicAnnouncementsAsOperators.ImageFinite (path 0) := by
  intro i x
  apply (Set.finite_singleton (x.1 + 1, x.2.1, x.2.2 - 1)).subset
  rintro y ⟨hd, hm, hj, _⟩
  have height : y.2.2 = x.2.2 - 1 := by rw [hj, Nat.add_sub_cancel]
  exact Prod.ext hd (Prod.ext hm height)

/-- Theorem 18. The disjoint paths separate (4) → (2) and (9) → (8).
The statewise limit is the actual model at omega. -/
theorem path_strictness :
    let M := path 0
    let φ := live ()
    (∀ x, PointStable M x φ) ∧ ¬ AcrossBoth M φ ∧
      HasStatewiseLimit M φ ∧ ¬ HasUniformLimit M φ := by
  have h : ¬ FiniteFixed (path 0) (live ()) := fun ⟨N, hN⟩ => path_unequal N hN
  exact ⟨path_stable, fun hb => h ((model_stabilization _ _).2.1.mp hb),
    ⟨ordinalUpdate (path 0) (live ()) Ordinal.omega0, (imageFinite_omega path_imageFinite (live ())).1⟩,
    fun hu => h (uniformLimit_iff_fixed.mp hu)⟩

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
