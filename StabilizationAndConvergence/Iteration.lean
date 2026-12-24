import StabilizationAndConvergence.Basic
import ClassificationSigmaValidity.Reduction
import PropertiesOfPublicAnnouncementsAsOperators.ImageFinite

/-! # Lemma 17. Fixed stages, generated submodels and logical limits -/

namespace StabilizationAndConvergence

open ClassificationSigmaValidity
open EventualAndStrongEventualNotionsInPublicAnnouncements
open PropertiesOfPublicAnnouncementsAsOperators

universe u v w z
variable {World : Type u} {Atom : Type v} {Agent : Type w} {Other : Type z}
  {M : Model World Atom Agent} {A : Model Other Atom Agent} {φ : Formula Atom Agent}
  {x : World} {a : Other}

def Mutual (M : Model World Atom Agent) (φ : Formula Atom Agent) : Prop :=
  ∀ i x, M.Satisfies x (.box i φ)

theorem fixed_iff_mutual : M.update φ = M ↔ Mutual M φ := by
  constructor
  · intro h i x y hxy
    have : (M.update φ).rel i x y := by rw [h]; exact hxy
    exact this.2
  · intro h
    exact Model.ext' (fun i x y => ⟨And.left, fun e => ⟨e, h i x y e⟩⟩) (fun _ _ => Iff.rfl)

theorem stable_iff_mutual (α : Ordinal.{max u w}) :
    BPALStable M φ α ↔ Mutual (ordinalUpdate M φ α) φ := by
  rw [BPALStable, ordinalUpdate_succ, fixed_iff_mutual]

theorem forwardClosed_ordinal {U : Set World} (hu : M.ForwardClosed U)
    (φ : Formula Atom Agent) (α : Ordinal.{max u w}) :
    (ordinalUpdate M φ α).ForwardClosed U :=
  hu.mono_rel fun i x y h => ((ordinalUpdate_rel_iff M φ α i x y).mp h).1

/-- The carrier is the *initial* closed set at every stage. -/
theorem ordinal_restrict {U : Set World} (hu : M.ForwardClosed U)
    (φ : Formula Atom Agent) (α : Ordinal.{max u w}) :
    ordinalUpdate (M.restrict U) φ α = (ordinalUpdate M φ α).restrict U := by
  induction α using Ordinal.induction with
  | h α ih =>
    apply Model.ext'
    · intro i x y
      rw [ordinalUpdate_rel_iff, Model.restrict_rel, Model.restrict_rel, ordinalUpdate_rel_iff]
      refine and_congr_right fun _ => forall_congr' fun β => forall_congr' fun hβ => ?_
      rw [ih β hβ]
      exact Model.restrict_satisfies_iff _ _ (forwardClosed_ordinal hu φ β) y φ
    · intro p x
      simp

/-- Equality on the ambient carrier of the two generated submodels. -/
def SameGenerated (M N : Model World Atom Agent) (x : World) : Prop :=
  N.generatedSet x = M.generatedSet x ∧ M.LocallyAgrees N (M.generatedSet x)

theorem common_iff_generated_fixed :
    Common M x φ ↔ (M.generatedSubmodel x).update φ = M.generatedSubmodel x := by
  refine ⟨common_generated_fixed, fun h y hy => ?_⟩
  obtain ⟨z, hz, i, hzy⟩ := Relation.TransGen.tail'_iff.mp hy
  let Y : M.generatedSet x := ⟨y, hy.to_reflTransGen⟩
  exact (M.generatedSubmodel_satisfies_iff x Y φ).mp
    (fixed_iff_mutual.mp h i ⟨z, hz⟩ Y hzy)

theorem generated_step_iff_common :
    SameGenerated M (M.update φ) x ↔ Common M x φ :=
  generatedUnchanged_iff_common M x φ

theorem common_sameGenerated (h : Common M x φ) (α : Ordinal.{max u w}) :
    SameGenerated M (ordinalUpdate M φ α) x := by
  have hzero : Common (ordinalUpdate M φ 0) x φ := by simpa
  have hlocal : M.LocallyAgrees (ordinalUpdate M φ α) (M.generatedSet x) := by
    simpa only [ordinalUpdate_zero] using common_ordinal_locallyAgrees M φ hzero (Ordinal.zero_le α)
  refine ⟨Set.ext fun y => ?_, hlocal⟩
  change (ordinalUpdate M φ α).Reachable x y ↔ M.Reachable x y
  constructor
  · exact Relation.ReflTransGen.mono fun u v ⟨i, e⟩ =>
      ⟨i, ((ordinalUpdate_rel_iff M φ α i u v).mp e).1⟩
  · intro hy
    induction hy with
    | refl => exact .refl
    | @tail u v hu huv ih =>
      obtain ⟨i, e⟩ := huv
      exact Relation.ReflTransGen.tail ih
        ⟨i, (hlocal.2 i u hu v (Model.Reachable.tail hu i e)).mp e⟩

theorem EquivalentAt.update (h : EquivalentAt M x A a) (φ : Formula Atom Agent) :
    EquivalentAt (M.update φ) x (A.update φ) a := by
  intro ψ
  rw [Model.satisfies_announcementReduce, Model.satisfies_announcementReduce]
  exact h _

/-- A logical limit need only be fixed up to pointed logical equivalence. -/
theorem LogicalLimit.fixed (h : LogicalLimit M x φ A a) : EquivalentAt A a (A.update φ) a := by
  intro ψ
  obtain ⟨N, hN⟩ := h ψ
  obtain ⟨K, hK⟩ := h (φ.announcementReduce ψ)
  let n := max N K
  rw [Model.satisfies_announcementReduce]
  exact (hN (n+1) (Nat.le_succ_of_le (le_max_left _ _))).symm.trans
    (((M.iterateUpdate φ n).satisfies_announcementReduce x φ ψ).trans (hK n (le_max_right _ _)))

theorem imageFinite_omega (hf : ImageFinite M) (φ : Formula Atom Agent) :
    (∀ x, LogicalLimit M x φ (ordinalUpdate M φ Ordinal.omega0) x) ∧
    BPALStable M φ Ordinal.omega0 :=
  ⟨fun x ψ => eventually_omega_satisfies M φ hf ψ x,
    bpalStable_of_palStable M φ (palStable_omega_of_imageFinite M φ hf)⟩

end StabilizationAndConvergence
