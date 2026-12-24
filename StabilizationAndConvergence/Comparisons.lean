import StabilizationAndConvergence.Models

/-! # Model comparisons in Definitions 10–13 -/

namespace StabilizationAndConvergence

open ClassificationSigmaValidity
open PropertiesOfPublicAnnouncementsAsOperators

variable {World Other Atom Agent : Type}

/-- A single related pair suffices for a nonempty bisimulation. -/
def Bisimilar (M : Model World Atom Agent) (A : Model Other Atom Agent) :=
  ∃ x a, PointedBisimilar M x A a

/-- The example following Definition 10. The middle model has one point
of each colour. Its two bisimulations need not select the same point. -/
theorem bisimilar_not_transitive :
    ∃ (A : Model Unit Nat Unit) (B : Model Bool Nat Unit) (C : Model Unit Nat Unit),
      Bisimilar A B ∧ Bisimilar B C ∧ ¬ Bisimilar A C := by
  let A : Model Unit Nat Unit := ⟨fun _ _ _ => False, fun p _ => p = 0⟩
  let B : Model Bool Nat Unit := ⟨fun _ _ _ => False, fun p y => p = 0 ∧ y = true⟩
  let C : Model Unit Nat Unit := ⟨fun _ _ _ => False, fun _ _ => False⟩
  have ab : Bisimulates A B (fun _ y => y = true) := by
    have hv : ∀ x y, y = true → ∀ p, A.val p x ↔ B.val p y := by simp [A, B]
    exact ⟨⟨hv, fun _ _ _ _ _ h => h.elim⟩, ⟨hv, fun _ _ _ _ _ h => h.elim⟩⟩
  have bc : Bisimulates B C (fun x _ => x = false) := by
    have hv : ∀ x y, x = false → ∀ p, B.val p x ↔ C.val p y := by simp [B, C]
    exact ⟨⟨hv, fun _ _ _ _ _ h => h.elim⟩, ⟨hv, fun _ _ _ _ _ h => h.elim⟩⟩
  refine ⟨A, B, C, ⟨(), true, _, ab, rfl⟩, ⟨false, (), _, bc, rfl⟩, ?_⟩
  rintro ⟨x, y, Z, h, hxy⟩
  exact (h.refinement.atoms x y hxy 0).mp rfl

/-- The initial segment version of Definition 11 uses the inherited order
on the ordinals below the limit. -/
theorem stable_below_iff {α : Type*} (R : α → α → Prop) (δ : Ordinal.{0})
    (f : Ordinal.{0} → α) :
    StableModulo R (fun β : Set.Iio δ => f β) ↔
      ∃ γ < δ, ∀ β < δ, γ ≤ β → R (f β) (f γ) := by
  constructor
  · rintro ⟨γ, h⟩
    exact ⟨γ, γ.property, fun β hb => h ⟨β, hb⟩⟩
  · rintro ⟨γ, hg, h⟩
    exact ⟨⟨γ, hg⟩, fun β => h β β.property⟩

/-- Holding the point fixed makes stabilization of the pair under literal
equality equivalent to stabilization of the model. -/
theorem pointed_equality {ι : Type*} [LE ι] (f : ι → Model World Atom Agent) (x : World) :
    StableModulo Eq (fun n => (f n, x)) ↔ StableModulo Eq f := by
  constructor
  · rintro ⟨N, h⟩
    exact ⟨N, fun n hn => congrArg Prod.fst (h n hn)⟩
  · rintro ⟨N, h⟩
    exact ⟨N, fun n hn => congrArg (fun M => (M, x)) (h n hn)⟩

end StabilizationAndConvergence
