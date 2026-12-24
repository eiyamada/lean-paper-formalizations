import StabilizationAndConvergence.Examples
import PropertiesOfPublicAnnouncementsAsOperators.FiniteStabilization

/-! # Theorem 22. Three different choices of bound for a single test -/

namespace StabilizationAndConvergence.SingleFormula

open ClassificationSigmaValidity
open EventualAndStrongEventualNotionsInPublicAnnouncements
open PropertiesOfPublicAnnouncementsAsOperators

variable {Atom Agent : Type} {φ ψ : Formula Atom Agent}

def Uniform (φ ψ : Formula Atom Agent) :=
  ∃ N, ∀ {W : Type} (M : Model W Atom Agent) x n, N ≤ n →
    ((M.iterateUpdate φ n).Satisfies x ψ ↔ (M.iterateUpdate φ N).Satisfies x ψ)

def Modelwise (φ ψ : Formula Atom Agent) :=
  ∀ {W : Type} (M : Model W Atom Agent), ∃ N, ∀ x n, N ≤ n →
    ((M.iterateUpdate φ n).Satisfies x ψ ↔ (M.iterateUpdate φ N).Satisfies x ψ)

def AtEachPoint (φ ψ : Formula Atom Agent) :=
  ∀ {W : Type} (M : Model W Atom Agent) x, ∃ N, ∀ n, N ≤ n →
    ((M.iterateUpdate φ n).Satisfies x ψ ↔ (M.iterateUpdate φ N).Satisfies x ψ)

/-- A failure at each candidate threshold can be collected in one sum model. -/
theorem finite : (Uniform φ ψ ↔ Modelwise φ ψ) ∧ (Modelwise φ ψ → AtEachPoint φ ψ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨N, hN⟩ W M
    exact ⟨N, hN M⟩
  · intro h
    unfold Uniform
    by_contra hn
    have bad (k : Nat) : ∃ (W : Type) (M : Model W Atom Agent) (x : W) (n : Nat),
        k ≤ n ∧ ¬ ((M.iterateUpdate φ n).Satisfies x ψ ↔
          (M.iterateUpdate φ k).Satisfies x ψ) := by
      by_contra! h'
      exact hn ⟨k, fun {W} M x n hkn => h' W M x n hkn⟩
    choose W models x n hle hne using bad
    obtain ⟨N, hN⟩ := h (sumModel models)
    have ht := hN ⟨N, x N⟩ (n N) (hle N)
    rw [sumModel_iterate, sumModel_iterate, sumModel_satisfies, sumModel_satisfies] at ht
    exact hne N ht
  · intro h W M x
    obtain ⟨N, hN⟩ := h M
    exact ⟨N, hN x⟩

theorem finite_strict (i : Agent) :
    AtEachPoint (Examples.live i) (Examples.live i) ∧
    ¬ Modelwise (Examples.live i) (Examples.live i) := by
  refine ⟨?_, fun h => Examples.live_unbounded i (h (Examples.stage i false false 0))⟩
  intro W M x
  let φ := Examples.live i
  by_cases h : ∀ n, (M.iterateUpdate φ n).Satisfies x φ
  · exact ⟨0, fun n _ => iff_of_true (h n) (h 0)⟩
  obtain ⟨N, hN⟩ := not_forall.mp h
  refine ⟨N, fun n hn => iff_of_false (fun ht => hN ?_) hN⟩
  obtain ⟨y, e, _⟩ := (Model.satisfies_dia _ _ _ _).mp ht
  exact (Model.satisfies_dia _ _ _ _).mpr
    ⟨y, M.iterateUpdate_rel_antitone φ hn e, Model.satisfies_verum _ _⟩

def OrdUniform (φ ψ : Formula Atom Agent) :=
  ∃ α : Ordinal.{0}, ∀ {W : Type} (M : Model W Atom Agent) x β, α ≤ β →
    ((ordinalUpdate M φ β).Satisfies x ψ ↔ (ordinalUpdate M φ α).Satisfies x ψ)

def OrdModelwise (φ ψ : Formula Atom Agent) :=
  ∀ {W : Type} (M : Model W Atom Agent), ∃ α, ∀ x β, α ≤ β →
    ((ordinalUpdate M φ β).Satisfies x ψ ↔ (ordinalUpdate M φ α).Satisfies x ψ)

def OrdAtEachPoint (φ ψ : Formula Atom Agent) :=
  ∀ {W : Type} (M : Model W Atom Agent) x, ∃ α, ∀ β, α ≤ β →
    ((ordinalUpdate M φ β).Satisfies x ψ ↔ (ordinalUpdate M φ α).Satisfies x ψ)

theorem transfinite (φ ψ : Formula Atom Agent) :
    (OrdUniform φ ψ → OrdModelwise φ ψ) ∧
    (OrdModelwise φ ψ ↔ OrdAtEachPoint φ ψ) ∧ OrdModelwise φ ψ := by
  have hm : OrdModelwise φ ψ := by
    intro W M
    obtain ⟨α, hα⟩ := exists_ordinalUpdate_stableStep M φ
    exact ⟨α, fun x _ hβ =>
      Model.satisfies_congr (ordinalUpdate_eq_of_ge_of_step M φ hα hβ) x ψ⟩
  refine ⟨fun _ => hm, ⟨?_, fun _ => hm⟩, hm⟩
  intro h W M x
  obtain ⟨α, hα⟩ := h M
  exact ⟨α, hα x⟩

theorem transfinite_strict (i : Agent) :
    OrdModelwise (Examples.live i) (Examples.live i) ∧
    ¬ OrdUniform (Examples.live i) (Examples.live i) :=
  ⟨(transfinite _ _).2.2, Examples.live_no_uniform_ordinal i⟩

end StabilizationAndConvergence.SingleFormula
