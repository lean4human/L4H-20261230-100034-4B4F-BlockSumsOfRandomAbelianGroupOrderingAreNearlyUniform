import Mathlib
import LevProof.Pair

open scoped BigOperators

namespace LevProof

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]

theorem bsum_swap_other {n r : ℕ}
    (B : Fin n → Fin (r + 1)) (σ : Fin n ≃ G) (p q : Fin n) (i : Fin (r + 1))
    (hp : B p ≠ i) (hq : B q ≠ i) :
    (∑ j : Fin n, if B j = i then ((Equiv.swap p q).trans σ) j else 0) =
      ∑ j : Fin n, if B j = i then σ j else 0 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : B j = i
  · have hjp : j ≠ p := fun h => hp (h ▸ hj)
    have hjq : j ≠ q := fun h => hq (h ▸ hj)
    simp [hj, Equiv.swap_apply_of_ne_of_ne hjp hjq]
  · simp [hj]

theorem bsum_swap_cross {n r : ℕ}
    (B : Fin n → Fin (r + 1)) (σ : Fin n ≃ G) (p q : Fin n) (i : Fin (r + 1))
    (hp : B p = i) (hq : B q ≠ i) :
    (∑ j : Fin n, if B j = i then ((Equiv.swap p q).trans σ) j else 0) + σ p =
      (∑ j : Fin n, if B j = i then σ j else 0) + σ q := by
  have hpt : ∀ j : Fin n, (if B j = i then ((Equiv.swap p q).trans σ) j else 0) =
      (if B j = i then σ j else 0) + (if j = p then σ q - σ p else 0) := by
    intro j
    by_cases hjp : j = p
    · subst hjp
      simp [hp]
    · by_cases hj : B j = i
      · have hjq : j ≠ q := fun h => hq (h ▸ hj)
        simp [hj, hjp, Equiv.swap_apply_of_ne_of_ne hjp hjq]
      · simp [hj, hjp]
  rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ p (fun _ => σ q - σ p)]
  simp only [Finset.mem_univ, ite_true]
  abel

theorem block_points {n r : ℕ} (B : Fin n → Fin (r + 1)) (i : Fin (r + 1)) (m : ℕ)
    (hm : m ≤ (Finset.univ.filter fun j => B j = i).card) :
    ∃ f : Fin m → Fin n, Function.Injective f ∧ ∀ k, B (f k) = i := by
  refine ⟨fun k => (Finset.univ.filter fun j => B j = i).orderEmbOfFin rfl (Fin.castLE hm k),
    ?_, ?_⟩
  · intro a b hab
    have h1 := ((Finset.univ.filter fun j => B j = i).orderEmbOfFin rfl).injective hab
    exact Fin.castLE_injective hm h1
  · intro k
    have hmem := Finset.orderEmbOfFin_mem (Finset.univ.filter fun j => B j = i) rfl
      (Fin.castLE hm k)
    exact (Finset.mem_filter.mp hmem).2

theorem coeff_sum_bound {n r : ℕ} (B : Fin n → Fin (r + 1)) (R : Fin (r + 1))
    (χ : Fin (r + 1) → AddChar G ℂ) (hR : χ R = 1) (i0 : Fin (r + 1)) (hi0 : χ i0 ≠ 1) (m : ℕ)
    (hm : ∀ i, m ≤ (Finset.univ.filter fun j => B j = i).card) (h8 : 8 * m ≤ n) :
    ‖∑ σ : Fin n ≃ G, ∏ i : Fin (r + 1), χ i (∑ j : Fin n, if B j = i then σ j else 0)‖ ≤
      (3 / 4 : ℝ) ^ m * (Fintype.card (Fin n ≃ G) : ℝ) := by
  have hne : i0 ≠ R := fun h => hi0 (h ▸ hR)
  obtain ⟨p, hpinj, hpB⟩ := block_points B i0 m (hm i0)
  obtain ⟨q, hqinj, hqB⟩ := block_points B R m (hm R)
  have key := twisted_sum_bound (P := Fin n) (G := G) (χ i0) hi0 p q
    (Finset.univ : Finset (Fin m))
    (by
      intro i _ j _ heq
      have h1 := congrArg B heq
      rw [hpB, hqB] at h1
      exact hne h1)
    (by
      intro i _ j _ hij heq
      exact hij (hpinj heq))
    (by
      intro i _ j _ hij heq
      exact hij (hqinj heq))
    (by simpa using h8)
    (fun σ => ∏ i : Fin (r + 1), χ i (∑ j : Fin n, if B j = i then σ j else 0))
    (by
      intro σ
      rw [norm_prod]
      refine le_of_eq (Finset.prod_eq_one fun i _ => ?_)
      exact AddChar.norm_apply _ _)
    (by
      intro k _ σ
      rw [← Finset.mul_prod_erase Finset.univ
          (fun i : Fin (r + 1) => χ i (∑ j : Fin n,
            if B j = i then ((Equiv.swap (p k) (q k)).trans σ) j else 0))
          (Finset.mem_univ i0),
        ← Finset.mul_prod_erase Finset.univ
          (fun i : Fin (r + 1) => χ i (∑ j : Fin n, if B j = i then σ j else 0))
          (Finset.mem_univ i0)]
      have hrest : ∏ i ∈ (Finset.univ : Finset (Fin (r + 1))).erase i0,
            χ i (∑ j : Fin n,
              if B j = i then ((Equiv.swap (p k) (q k)).trans σ) j else 0) =
          ∏ i ∈ (Finset.univ : Finset (Fin (r + 1))).erase i0,
            χ i (∑ j : Fin n, if B j = i then σ j else 0) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hii0 : i ≠ i0 := Finset.ne_of_mem_erase hi
        by_cases hiR : i = R
        · rw [hiR, hR, AddChar.one_apply, AddChar.one_apply]
        · rw [bsum_swap_other B σ (p k) (q k) i (by rw [hpB]; exact fun h => hii0 h.symm)
            (by rw [hqB]; exact fun h => hiR h.symm)]
      have hcross := bsum_swap_cross B σ (p k) (q k) i0 (hpB k)
        (by rw [hqB]; exact fun h => hne h.symm)
      have hmain : χ i0 (∑ j : Fin n,
            if B j = i0 then ((Equiv.swap (p k) (q k)).trans σ) j else 0) * χ i0 (σ (p k)) =
          χ i0 (∑ j : Fin n, if B j = i0 then σ j else 0) * χ i0 (σ (q k)) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hcross]
      rw [hrest]
      linear_combination
        (∏ i ∈ (Finset.univ : Finset (Fin (r + 1))).erase i0,
          χ i (∑ j : Fin n, if B j = i then σ j else 0)) * hmain)
  simpa using key

theorem delta_fourier (x g : G) :
    (if x = g then (1 : ℂ) else 0) =
      (Fintype.card G : ℂ)⁻¹ * ∑ ψ : AddChar G ℂ, ψ (x - g) := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := by
    have : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast this.ne'
  rw [AddChar.sum_apply_eq_ite]
  by_cases h : x = g
  · simp [h, hN]
  · have h' : x - g ≠ 0 := sub_ne_zero.mpr h
    simp [h, h']

theorem count_fourier {Ω ι : Type} [Fintype Ω] [DecidableEq ι] (S : Ω → ι → G) (u : ι → G)
    (E : Finset ι) :
    ((Finset.univ.filter fun ω : Ω => ∀ i ∈ E, S ω i = u i).card : ℂ) =
      ((Fintype.card G : ℂ)⁻¹) ^ E.card *
        ∑ Ψ : E → AddChar G ℂ, ∑ ω : Ω, ∏ t : E, Ψ t (S ω t.val - u t.val) := by
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h1 : (if ∀ i ∈ E, S ω i = u i then (1 : ℂ) else 0) =
      ∏ i ∈ E, (if S ω i = u i then (1 : ℂ) else 0) := by
    rw [Finset.prod_ite_zero]
    simp
  rw [h1]
  simp_rw [delta_fourier]
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  rw [← Finset.prod_coe_sort E (fun i => ∑ ψ : AddChar G ℂ, ψ (S ω i - u i))]
  rw [Finset.prod_univ_sum (fun _ : E => (Finset.univ : Finset (AddChar G ℂ)))
    (fun (t : E) ψ => ψ (S ω t.val - u t.val))]
  rw [Fintype.piFinset_univ]

theorem count_estimate {Ω ι : Type} [Fintype Ω] [DecidableEq ι] (S : Ω → ι → G) (u : ι → G)
    (E : Finset ι) (c : ℝ) (hc0 : 0 ≤ c)
    (hb : ∀ Ψ : E → AddChar G ℂ, Ψ ≠ 1 → ‖∑ ω : Ω, ∏ t : E, Ψ t (S ω t.val)‖ ≤ c) :
    |((Finset.univ.filter fun ω : Ω => ∀ i ∈ E, S ω i = u i).card : ℝ) -
        (Fintype.card Ω : ℝ) / (Fintype.card G : ℝ) ^ E.card| ≤ c := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc := count_fourier S u E
  have hone : ∑ ω : Ω, ∏ t : E, (1 : E → AddChar G ℂ) t (S ω t.val - u t.val) =
      (Fintype.card Ω : ℂ) := by
    simp
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : E → AddChar G ℂ)), hone] at hc
  have hshift : ∀ Ψ : E → AddChar G ℂ, ‖∑ ω : Ω, ∏ t : E, Ψ t (S ω t.val - u t.val)‖ =
      ‖∑ ω : Ω, ∏ t : E, Ψ t (S ω t.val)‖ := by
    intro Ψ
    have h1 : ∀ ω : Ω, ∏ t : E, Ψ t (S ω t.val - u t.val) =
        (∏ t : E, Ψ t (S ω t.val)) * ∏ t : E, Ψ t (-u t.val) := by
      intro ω
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    rw [Finset.sum_congr rfl (fun ω _ => h1 ω), ← Finset.sum_mul, norm_mul, norm_prod,
      Finset.prod_eq_one (fun t _ => AddChar.norm_apply _ _), mul_one]
  have hZ : ‖∑ Ψ ∈ (Finset.univ : Finset (E → AddChar G ℂ)).erase 1,
      ∑ ω : Ω, ∏ t : E, Ψ t (S ω t.val - u t.val)‖ ≤ (Fintype.card G : ℝ) ^ E.card * c := by
    have hcardle : (((Finset.univ : Finset (E → AddChar G ℂ)).erase 1).card : ℝ) ≤
        (Fintype.card G : ℝ) ^ E.card := by
      have h1 : ((Finset.univ : Finset (E → AddChar G ℂ)).erase 1).card ≤
          Fintype.card (E → AddChar G ℂ) := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card (Finset.erase_subset _ _)
      have h2 : Fintype.card (E → AddChar G ℂ) = Fintype.card G ^ E.card := by
        rw [Fintype.card_fun, AddChar.card_eq, Fintype.card_coe]
      rw [h2] at h1
      exact_mod_cast h1
    calc ‖∑ Ψ ∈ (Finset.univ : Finset (E → AddChar G ℂ)).erase 1,
          ∑ ω : Ω, ∏ t : E, Ψ t (S ω t.val - u t.val)‖
        ≤ ∑ Ψ ∈ (Finset.univ : Finset (E → AddChar G ℂ)).erase 1,
          ‖∑ ω : Ω, ∏ t : E, Ψ t (S ω t.val - u t.val)‖ := norm_sum_le _ _
      _ ≤ ∑ _Ψ ∈ (Finset.univ : Finset (E → AddChar G ℂ)).erase 1, c := by
          refine Finset.sum_le_sum fun Ψ hΨ => ?_
          rw [hshift]
          exact hb Ψ (Finset.ne_of_mem_erase hΨ)
      _ = (((Finset.univ : Finset (E → AddChar G ℂ)).erase 1).card : ℝ) * c := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card G : ℝ) ^ E.card * c := mul_le_mul_of_nonneg_right hcardle hc0
  have hd : |((Finset.univ.filter fun ω : Ω => ∀ i ∈ E, S ω i = u i).card : ℝ) -
        (Fintype.card Ω : ℝ) / (Fintype.card G : ℝ) ^ E.card| =
      ‖((Fintype.card G : ℂ)⁻¹) ^ E.card *
        ∑ Ψ ∈ (Finset.univ : Finset (E → AddChar G ℂ)).erase 1,
          ∑ ω : Ω, ∏ t : E, Ψ t (S ω t.val - u t.val)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    push_cast
    rw [hc, div_eq_mul_inv, ← inv_pow]
    ring
  rw [hd, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  calc ((Fintype.card G : ℝ)⁻¹) ^ E.card *
        ‖∑ Ψ ∈ (Finset.univ : Finset (E → AddChar G ℂ)).erase 1,
          ∑ ω : Ω, ∏ t : E, Ψ t (S ω t.val - u t.val)‖
      ≤ ((Fintype.card G : ℝ)⁻¹) ^ E.card * ((Fintype.card G : ℝ) ^ E.card * c) :=
        mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = c := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hNpos.ne', one_pow, one_mul]

theorem block_coeff {n r : ℕ} (B : Fin n → Fin (r + 1)) (R : Fin (r + 1)) (m : ℕ)
    (hm : ∀ i, m ≤ (Finset.univ.filter fun j => B j = i).card) (h8 : 8 * m ≤ n)
    (Ψ : {x : Fin (r + 1) // x ∈ Finset.univ.erase R} → AddChar G ℂ) (hΨ : Ψ ≠ 1) :
    ‖∑ σ : Fin n ≃ G, ∏ t : {x : Fin (r + 1) // x ∈ Finset.univ.erase R},
        Ψ t (∑ j : Fin n, if B j = t.val then σ j else 0)‖ ≤
      (3 / 4 : ℝ) ^ m * (Fintype.card (Fin n ≃ G) : ℝ) := by
  obtain ⟨t0, ht0⟩ := Function.ne_iff.mp hΨ
  let χ : Fin (r + 1) → AddChar G ℂ := fun i =>
    if h : i ∈ (Finset.univ.erase R : Finset (Fin (r + 1))) then Ψ ⟨i, h⟩ else 1
  have hχR : χ R = 1 := dif_neg (Finset.notMem_erase R Finset.univ)
  have hχt : ∀ t : {x : Fin (r + 1) // x ∈ Finset.univ.erase R}, χ t.val = Ψ t :=
    fun t => dif_pos t.2
  have hprod : ∀ σ : Fin n ≃ G,
      ∏ t : {x : Fin (r + 1) // x ∈ Finset.univ.erase R},
        Ψ t (∑ j : Fin n, if B j = t.val then σ j else 0) =
      ∏ i : Fin (r + 1), χ i (∑ j : Fin n, if B j = i then σ j else 0) := by
    intro σ
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin (r + 1) => χ i (∑ j : Fin n, if B j = i then σ j else 0))
      (Finset.mem_univ R), hχR, AddChar.one_apply, one_mul,
      ← Finset.prod_coe_sort (Finset.univ.erase R)]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [hχt]
  rw [Finset.sum_congr rfl (fun σ _ => hprod σ)]
  refine coeff_sum_bound B R χ hχR t0.val ?_ m hm h8
  rw [hχt]
  simpa using ht0

theorem block_estimate {n r : ℕ} (B : Fin n → Fin (r + 1)) (R : Fin (r + 1))
    (u : Fin (r + 1) → G) (m : ℕ)
    (hm : ∀ i, m ≤ (Finset.univ.filter fun j => B j = i).card) (h8 : 8 * m ≤ n) :
    |((Finset.univ.filter fun σ : Fin n ≃ G => ∀ i ∈ Finset.univ.erase R,
          (∑ j : Fin n, if B j = i then σ j else 0) = u i).card : ℝ) -
        (Fintype.card (Fin n ≃ G) : ℝ) /
          (Fintype.card G : ℝ) ^ (Finset.univ.erase R : Finset (Fin (r + 1))).card| ≤
      (3 / 4 : ℝ) ^ m * (Fintype.card (Fin n ≃ G) : ℝ) := by
  have hb : ∀ Ψ : {x : Fin (r + 1) // x ∈ Finset.univ.erase R} → AddChar G ℂ, Ψ ≠ 1 →
      ‖∑ σ : Fin n ≃ G, ∏ t : {x : Fin (r + 1) // x ∈ Finset.univ.erase R},
        Ψ t (∑ j : Fin n, if B j = t.val then σ j else 0)‖ ≤
      (3 / 4 : ℝ) ^ m * (Fintype.card (Fin n ≃ G) : ℝ) := by
    intro Ψ hΨ
    exact block_coeff B R m hm h8 Ψ hΨ
  have hc0 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ m * (Fintype.card (Fin n ≃ G) : ℝ) := by positivity
  have key := count_estimate (Ω := Fin n ≃ G) (ι := Fin (r + 1))
    (fun σ i => ∑ j : Fin n, if B j = i then σ j else 0) u
    (Finset.univ.erase R) ((3 / 4 : ℝ) ^ m * (Fintype.card (Fin n ≃ G) : ℝ)) hc0 hb
  convert key

end LevProof
