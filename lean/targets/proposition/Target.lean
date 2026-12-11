import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℝ), 1 ≤ k → k ≤ (n : ℝ) →
    let sumEntries : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X =>
      Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j => X i j))
    let edgeZeros : Matrix (Fin n) (Fin n) ℝ → Prop := fun X =>
      ∀ i j, G.Adj i j → X i j = 0
    let symmetric : Matrix (Fin n) (Fin n) ℝ → Prop := fun X =>
      ∀ i j, X i j = X j i
    let theta : ℝ := sSup {t : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ,
      X.PosSemidef ∧ edgeZeros X ∧ X.trace = 1 ∧ t = sumEntries X}
    let thetaFold : ℝ := sSup {t : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ,
      X.PosSemidef ∧ (1 - X).PosSemidef ∧ edgeZeros X ∧ X.trace = k ∧
        t = sumEntries X}
    let thetaProduct : ℝ := sSup {t : ℝ | ∃ X Y : Matrix (Fin n) (Fin n) ℝ,
      symmetric X ∧ symmetric Y ∧ (X - Y).PosSemidef ∧
        (X + (k - 1) • Y).PosSemidef ∧ edgeZeros X ∧
        (∀ i, Y i i = 0) ∧ k * X.trace = 1 ∧
        t = k * sumEntries X + k * (k - 1) * sumEntries Y}
    thetaFold = k * theta → thetaProduct = thetaFold
