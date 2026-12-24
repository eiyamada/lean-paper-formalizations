import StabilizationAndConvergence.Basic
import EventualAndStrongEventualNotionsInPublicAnnouncements.OrdinalDynamics
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Truth values, discrete convergence and varying pointed carriers -/

namespace StabilizationAndConvergence

open ClassificationSigmaValidity
open EventualAndStrongEventualNotionsInPublicAnnouncements
open Filter

variable {World Other Atom Agent : Type}

/-- Definition 9. True and false stand for the bits one and zero. -/
noncomputable def bit (M : Model World Atom Agent) (x : World) (ψ : Formula Atom Agent) : Bool :=
  by classical exact decide (M.Satisfies x ψ)

noncomputable def sigma (M : Model World Atom Agent) (x : World) (φ ψ : Formula Atom Agent)
    (α : Ordinal.{0}) : Bool := bit (ordinalUpdate M φ α) x ψ

theorem bit_eq_iff {M : Model World Atom Agent} {A : Model Other Atom Agent}
    {x : World} {a : Other} {ψ : Formula Atom Agent} :
    bit M x ψ = bit A a ψ ↔ (M.Satisfies x ψ ↔ A.Satisfies a ψ) := by
  classical
  simp [bit]

theorem sigma_nat (M : Model World Atom Agent) (x : World) (φ ψ : Formula Atom Agent)
    (n N : Nat) :
    sigma M x φ ψ n = sigma M x φ ψ N ↔
      ((M.iterateUpdate φ n).Satisfies x ψ ↔ (M.iterateUpdate φ N).Satisfies x ψ) := by
  simp only [sigma, bit_eq_iff, ordinalUpdate_natCast]

/-- Definition 14 permits a new carrier and a new point at each stage. -/
def PointedLimit {ι : Type*} [LE ι] {W : ι → Type}
    (Ms : ∀ n, Model (W n) Atom Agent) (xs : ∀ n, W n)
    (A : Model Other Atom Agent) (a : Other) :=
  SetLimit (fun n => truth (Ms n) (xs n)) (truth A a)

theorem pointedLimit_orbit (M : Model World Atom Agent) (x : World) (φ : Formula Atom Agent)
    (A : Model Other Atom Agent) (a : Other) :
    PointedLimit (W := fun _ : Nat => World) (M.iterateUpdate φ) (fun _ => x) A a ↔
      LogicalLimit M x φ A a := Iff.rfl

/-- In the discrete space of bits the neighbourhood filter of b is pure b.
A threshold can be taken inside the constant tail. -/
theorem bit_convergence {ι : Type*} [LinearOrder ι] [Nonempty ι] {W : ι → Type}
    (Ms : ∀ n, Model (W n) Atom Agent) (xs : ∀ n, W n) (ψ : Formula Atom Agent) :
    (∃ b : Bool, Tendsto (fun n => bit (Ms n) (xs n) ψ) atTop (pure b)) ↔
      ∃ N, ∀ n, N ≤ n → ((Ms n).Satisfies (xs n) ψ ↔ (Ms N).Satisfies (xs N) ψ) := by
  simp only [tendsto_pure, eventually_atTop]
  constructor
  · rintro ⟨b, N, h⟩
    exact ⟨N, fun n hn => bit_eq_iff.mp ((h n hn).trans (h N le_rfl).symm)⟩
  · rintro ⟨N, h⟩
    exact ⟨_, N, fun n hn => bit_eq_iff.mpr (h n hn)⟩

end StabilizationAndConvergence
