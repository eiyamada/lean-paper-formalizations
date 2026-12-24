import EventualAndStrongEventualNotionsInPublicAnnouncements.Definitions

/-! # Observations along a sequence of Kripke models

A stage is a natural number or an ordinal. Truth values are propositions,
so equality of the paper's two bits is expressed by logical equivalence.
-/

namespace StabilizationAndConvergence

open ClassificationSigmaValidity

universe u v w z
variable {World : Type u} {Atom : Type v} {Agent : Type w} {Other : Type z}

def truth (M : Model World Atom Agent) (w : World) : Set (Formula Atom Agent) :=
  {χ | M.Satisfies w χ}

def belief (M : Model World Atom Agent) (w : World) (i : Agent) : Set (Formula Atom Agent) :=
  {χ | M.Satisfies w (.box i χ)}

def possible (M : Model World Atom Agent) (w : World) (i : Agent) : Set (Formula Atom Agent) :=
  {χ | M.Satisfies w (.dia i χ)}

def knowledge (M : Model World Atom Agent) (w : World) (i : Agent) : Set (Formula Atom Agent) :=
  truth M w ∩ belief M w i

def whether (M : Model World Atom Agent) (w : World) (i : Agent) : Set (Formula Atom Agent) :=
  {χ | χ ∈ belief M w i ∨ χ.neg ∈ belief M w i}

def ignorance (M : Model World Atom Agent) (w : World) (i : Agent) : Set (Formula Atom Agent) :=
  (whether M w i)ᶜ

def SetLimit {ι α : Type*} [LE ι] (S : ι → Set α) (T : Set α) : Prop :=
  ∀ ψ, ∃ N, ∀ n, N ≤ n → (ψ ∈ S n ↔ ψ ∈ T)

def StableModulo {ι α : Type*} [LE ι] (R : α → α → Prop) (f : ι → α) : Prop :=
  ∃ N, ∀ n, N ≤ n → R (f n) (f N)

def Isomorphic (M : Model World Atom Agent) (A : Model Other Atom Agent) : Prop :=
  ∃ f : World ≃ Other, (∀ p x, M.val p x ↔ A.val p (f x)) ∧
    (∀ i x y, M.rel i x y ↔ A.rel i (f x) (f y))

def EquivalentAt (M : Model World Atom Agent) (x : World)
    (A : Model Other Atom Agent) (a : Other) : Prop :=
  ∀ ψ, M.Satisfies x ψ ↔ A.Satisfies a ψ

def Pointwise (M : Model World Atom Agent) (x : World) (φ : Formula Atom Agent) : Prop :=
  ∀ ψ, ∃ N, ∀ n, N ≤ n →
    ((M.iterateUpdate φ n).Satisfies x ψ ↔ (M.iterateUpdate φ N).Satisfies x ψ)

def PointStable (M : Model World Atom Agent) (x : World) (φ : Formula Atom Agent) : Prop :=
  ∃ N, ∀ n, N ≤ n → EquivalentAt (M.iterateUpdate φ n) x (M.iterateUpdate φ N) x

def LogicalLimit (M : Model World Atom Agent) (x : World) (φ : Formula Atom Agent)
    (A : Model Other Atom Agent) (a : Other) : Prop :=
  SetLimit (fun n => truth (M.iterateUpdate φ n) x) (truth A a)

end StabilizationAndConvergence
