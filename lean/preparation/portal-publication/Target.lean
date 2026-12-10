import Mathlib

open Matrix
open scoped BigOperators

def wishpool_target_prop : Prop := by
  let Positive {E : Type} (w : E → ℝ) : Prop := ∀ e, 0 < w e

  -- Weighted undirected matrices.
  let weightedAdj {n : ℕ} (G : SimpleGraph (Fin n))
      (w : G.edgeSet → ℝ) : Matrix (Fin n) (Fin n) ℝ := by
    classical
    exact fun i j => if h : G.Adj i j then w ⟨s(i, j), h⟩ else 0
  let normLap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    1 - Matrix.of fun i j => A i j / (Real.sqrt (∑ k, A i k) * Real.sqrt (∑ k, A j k))

  -- Directed matrices with rows receiving arcs.
  let Arc {n : ℕ} (G : Digraph (Fin n)) :=
    {ij : Fin n × Fin n // G.Adj ij.1 ij.2}
  let graphQuiver {n : ℕ} (G : Digraph (Fin n)) : Quiver (Fin n) :=
    { Hom := fun i j => PLift (G.Adj i j) }
  let HasSpanningOutArborescence {n : ℕ} (G : Digraph (Fin n)) : Prop :=
    ∃ T : Digraph (Fin n), T ≤ G ∧ Nonempty (@Quiver.Arborescence (Fin n) (graphQuiver T))
  let receivingAdj {n : ℕ} (G : Digraph (Fin n))
      (w : Arc G → ℝ) : Matrix (Fin n) (Fin n) ℝ := by
    classical
    exact fun i j => if h : G.Adj j i then w ⟨(j, i), h⟩ else 0
  let receivingLap {n : ℕ} (G : Digraph (Fin n))
      (w : Arc G → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    diagonal (fun i => ∑ j, receivingAdj G w i j) - receivingAdj G w
  let complexified {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℂ :=
    M.map Complex.ofReal

  -- Separation conditions and the choice of modes for S3.
  let Separating {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
      (S3Mode : K → (Fin n → K) → Prop) : Prop :=
    M.charpoly.Separable ∧
    (∀ lam x, Module.End.HasEigenvector M.mulVecLin lam x → ∀ i, x i ≠ 0) ∧
    (∀ lam x, Module.End.HasEigenvector M.mulVecLin lam x →
      S3Mode lam x → Function.Injective x)
  let normalizedSep {n : ℕ} (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℝ) : Prop :=
    Separating (normLap (weightedAdj G w))
      (fun _ x => ∑ i, Real.sqrt (∑ j, weightedAdj G w i j) * x i = 0)
  let adjacencySep {n : ℕ} (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℝ) : Prop :=
    Separating (weightedAdj G w)
      (fun lam _ => ∃ μ, Module.End.HasEigenvalue (weightedAdj G w).mulVecLin μ ∧ lam < μ)
  let directedSep {n : ℕ} (G : Digraph (Fin n)) (w : Arc G → ℝ) : Prop :=
    Separating (complexified (receivingLap G w)) (fun lam _ => lam ≠ 0)

  -- Universal polynomial certificates for the three operators.
  let NormalizedClaim : Prop :=
    ∀ (n : ℕ), 2 ≤ n → ∀ G : SimpleGraph (Fin n), G.Connected →
      ∃ (degree : ℕ) (P : MvPolynomial (G.edgeSet) ℤ), P ≠ 0 ∧ P.IsHomogeneous degree ∧
        ∀ w, Positive w → (normalizedSep G w ↔ MvPolynomial.eval₂ (Int.castRingHom ℝ) w P ≠ 0)
  let AdjacencyClaim : Prop :=
    ∀ (n : ℕ), 2 ≤ n → ∀ G : SimpleGraph (Fin n), G.Connected →
      ∃ (degree : ℕ) (P : MvPolynomial (G.edgeSet) ℤ), P ≠ 0 ∧ P.IsHomogeneous degree ∧
        ∀ w, Positive w → (adjacencySep G w ↔ MvPolynomial.eval₂ (Int.castRingHom ℝ) w P ≠ 0)
  let DirectedClaim : Prop :=
    ∀ (n : ℕ), 2 ≤ n → ∀ G : Digraph (Fin n), (∀ i, ¬ G.Adj i i) →
      HasSpanningOutArborescence G →
      ∃ (degree : ℕ) (P : MvPolynomial (Arc G) ℤ), P ≠ 0 ∧ P.IsHomogeneous degree ∧
        ∀ w, Positive w → (directedSep G w ↔ MvPolynomial.eval₂ (Int.castRingHom ℝ) w P ≠ 0)
  exact NormalizedClaim ∨ AdjacencyClaim ∨ DirectedClaim
