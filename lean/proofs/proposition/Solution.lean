import Mathlib
import Target
import LevProof.Uniform

theorem Lev.prob_bound (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (r : ℕ)
    (B : Fin (Fintype.card G) → Fin (r + 1)) (R : Fin (r + 1)) (u : Fin (r + 1) → G) (m : ℕ)
    (hm : ∀ i, m ≤ levBlockSize B i) (hm8 : m ≤ Fintype.card G / 8) :
    |levBlockProb G B R u - 1 / (Fintype.card G : ℝ) ^ r| ≤ ((3 : ℝ) / 4) ^ m := by
  have h8 : 8 * m ≤ Fintype.card G := by omega
  have key := LevProof.block_estimate (G := G) B R u m hm h8
  have hE : (Finset.univ.erase R : Finset (Fin (r + 1))).card = r := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ R), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  have hcard : Fintype.card (Fin (Fintype.card G) ≃ G) = Nat.factorial (Fintype.card G) := by
    rw [Fintype.card_equiv (Fintype.equivFin G).symm, Fintype.card_fin]
  have hset : ((Finset.univ : Finset (Fin (Fintype.card G) ≃ G)).filter fun σ =>
      ∀ i : Fin (r + 1), i ≠ R →
        (∑ j : Fin (Fintype.card G), if B j = i then σ j else 0) = u i) =
      (Finset.univ.filter fun σ : Fin (Fintype.card G) ≃ G => ∀ i ∈ Finset.univ.erase R,
        (∑ j : Fin (Fintype.card G), if B j = i then σ j else 0) = u i) := by
    refine Finset.filter_congr fun σ _ => ?_
    constructor
    · intro h i hi
      exact h i (Finset.ne_of_mem_erase hi)
    · intro h i hi
      exact h i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have hpos : (0 : ℝ) < (Nat.factorial (Fintype.card G) : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) ^ r := by
    have : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    positivity
  unfold levBlockProb
  rw [hset]
  rw [hE, hcard] at key
  have hrw : ∀ a : ℝ, a / (Nat.factorial (Fintype.card G) : ℝ) - 1 / (Fintype.card G : ℝ) ^ r =
      (a - (Nat.factorial (Fintype.card G) : ℝ) / (Fintype.card G : ℝ) ^ r) /
        (Nat.factorial (Fintype.card G) : ℝ) := by
    intro a
    field_simp
  rw [hrw, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact key

theorem wishpool_solution : wishpool_target_prop := by
  intro G _ _ _ r B R u _ _ _ m hm hm8
  exact Lev.prob_bound G r B R u m hm hm8
