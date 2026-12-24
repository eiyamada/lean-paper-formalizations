import StabilizationAndConvergence.Basic
import EventualAndStrongEventualNotionsInPublicAnnouncements.FirstOrder

/-! # A logical limit for an eventually decided theory on arbitrary K frames -/

namespace StabilizationAndConvergence

open ClassificationSigmaValidity
open EventualAndStrongEventualNotionsInPublicAnnouncements.FirstOrderEncoding

variable {World Atom Agent : Type} {M : Model World Atom Agent}
  {x : World} {φ : Formula Atom Agent}

def HasLimit (M : Model World Atom Agent) (x : World) (φ : Formula Atom Agent) : Prop :=
  ∃ (V : Type) (A : Model V Atom Agent) (a : V), LogicalLimit M x φ A a

/-- Here the first-order theory contains just the translated modal sentences.
In particular compactness imposes no transitivity or Euclidean axioms. -/
theorem realize_eventual_theory (M : Model World Atom Agent) (x : World)
    (φ : Formula Atom Agent) :
    ∃ (V : Type) (A : Model V Atom Agent) (a : V), ∀ ψ,
      (∃ N, ∀ n, N ≤ n → (M.iterateUpdate φ n).Satisfies x ψ) → A.Satisfies a ψ := by
  let T : Nat → (language Atom Agent).Theory :=
    fun N => atPoint '' {ψ | ∀ n, N ≤ n → (M.iterateUpdate φ n).Satisfies x ψ}
  have hmono : Monotone T := by
    rintro N K hNK _ ⟨ψ, hψ, rfl⟩
    exact ⟨ψ, fun n hn => hψ n (le_trans hNK hn), rfl⟩
  have hsat (N : Nat) : (T N).IsSatisfiable := by
    letI := structureOf (M.iterateUpdate φ N) x
    letI : Nonempty World := ⟨x⟩
    haveI : (T N).Model World := by
      constructor
      rintro _ ⟨ψ, hψ, rfl⟩
      exact (realize_atPoint (World := World) ψ).mpr (hψ N le_rfl)
    exact FirstOrder.Language.Theory.Model.isSatisfiable World
  have hs : FirstOrder.Language.Theory.IsSatisfiable (⋃ N, T N) :=
    (FirstOrder.Language.Theory.isSatisfiable_directed_union_iff hmono.directed_le).mpr hsat
  let A := hs.some
  refine ⟨A, toModel (Atom := Atom) (Agent := Agent) A, point (Atom := Atom) (Agent := Agent) A, ?_⟩
  rintro ψ ⟨N, hN⟩
  apply (realize_atPoint ψ).mp
  exact FirstOrder.Language.Theory.realize_sentence_of_mem (⋃ N, T N)
    (Set.mem_iUnion.mpr ⟨N, ψ, hN, rfl⟩)

/-- Theorem 21 (1) ↔ (2). The limit point can have a different carrier. -/
theorem hasLimit_iff_pointwise : HasLimit M x φ ↔ Pointwise M x φ := by
  constructor
  · rintro ⟨V, A, a, h⟩ ψ
    obtain ⟨N, hN⟩ := h ψ
    exact ⟨N, fun n hn => (hN n hn).trans (hN N le_rfl).symm⟩
  · intro h
    obtain ⟨V, A, a, ha⟩ := realize_eventual_theory M x φ
    refine ⟨V, A, a, fun ψ => ?_⟩
    obtain ⟨N, hN⟩ := h ψ
    refine ⟨N, fun n hn => (hN n hn).trans ?_⟩
    change _ ↔ A.Satisfies a ψ
    constructor
    · exact fun hψ => ha ψ ⟨N, fun m hm => (hN m hm).mpr hψ⟩
    · intro hψ
      by_contra hfalse
      exact ha (.neg ψ) ⟨N, fun m hm ht => hfalse ((hN m hm).mp ht)⟩ hψ

end StabilizationAndConvergence
