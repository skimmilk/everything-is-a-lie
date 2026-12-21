/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.LieExp

/-!
# Hunt Variational Cartan Conjugacy and Closed Dominant Weyl-Chamber Inequalities for Compact `F₄`

Builds on `CompactF4LieExp` (`52D` real derivation algebra `f₄ = Der(J₃(𝕆))`, Lie exponential
`f4Exp : F4LieAlg → ℝ → CompactF4`, rank-4 Cartan subalgebra `f4OfCartan`, and `f4AdO52`) and
`HuntCartanConjugacy` to prove:
1. **Explicit Regular Cartan Element (`f4RhoVec = ![11, 5, 3, 1]`):** the centralizer of
   `f4RegCartan := f4OfCartan f4RhoVec` in `F4LieAlg` is identically `range f4OfCartan`.
2. **Hunt Variational Cartan & Exponential Torus Conjugacy:** every `D ∈ F4LieAlg` is
   `CompactF4`-conjugate to `f4OfCartan ψ` in the closed dominant `F₄` Weyl chamber, and every
   `f4Exp D t` is `CompactF4`-conjugate to `f4TorusSO8 ψ`.
3. **Real Closed Dominant Weyl-Chamber Geometry:** real strict chamber disjointness
   (`f4_real_strict_chamber_eq_one`), the closed dominant chamber dominance inequality
   `⟨w • x, z⟩ ≤ ⟨x, z⟩` for all closed dominant `x, z` and all `w ∈ W(F₄)` (`|W(F₄)| = 1152`),
   and closed dominant Weyl-orbit uniqueness (`f4_weyl_dominant_unique`).
-/

namespace EverythingIsALie.CompactLie.F4Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group EverythingIsALie.CompactLie.F4Weyl
noncomputable section

/-! ### 1. Dominant Weyl Chamber, Regular Cartan Element `f4RegCartan`, and Exact Centralizer -/

/-- The 4 simple roots of `F₄` in `SO(8)` Cartan coordinates `ψ : Fin 4 → ℝ` (`2` long + `2` short). -/
def f4SimpleRootVec : Fin 4 → (Fin 4 → ℝ)
  | 0 => ![0, 1, -1, 0]
  | 1 => ![0, 0, 1, -1]
  | 2 => ![0, 0, 0, 1]
  | 3 => ![1 / 2, -(1 / 2), -(1 / 2), -(1 / 2)]

/-- Closed dominant `F₄` Weyl chamber in `SO(8)` Cartan coordinates `ψ : Fin 4 → ℝ`. -/
def IsDominantF4Cartan (ψ : Fin 4 → ℝ) : Prop :=
  ψ 1 ≥ ψ 2 ∧ ψ 2 ≥ ψ 3 ∧ ψ 3 ≥ 0 ∧ ψ 0 ≥ ψ 1 + ψ 2 + ψ 3

/-- Open (strictly) dominant `F₄` Weyl chamber in `SO(8)` Cartan coordinates. -/
def IsStrictDominantF4Cartan (ψ : Fin 4 → ℝ) : Prop :=
  ψ 1 > ψ 2 ∧ ψ 2 > ψ 3 ∧ ψ 3 > 0 ∧ ψ 0 > ψ 1 + ψ 2 + ψ 3

lemma isDominantF4Cartan_iff_simpleRoots (ψ : Fin 4 → ℝ) :
    IsDominantF4Cartan ψ ↔ ∀ k : Fin 4, 0 ≤ dotProduct (f4SimpleRootVec k) ψ := by
  constructor
  · rintro ⟨h1, h2, h3, h0⟩ k; fin_cases k <;> (simp [f4SimpleRootVec, dotProduct, Fin.sum_univ_four]; linarith)
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp [f4SimpleRootVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Explicit regular Weyl vector `2 ρ_{F₄} = ![11, 5, 3, 1]` pairing strictly positively with all 24 positive roots. -/
def f4RhoVec : Fin 4 → ℝ := ![11, 5, 3, 1]

lemma f4RhoVec_strictDominant : IsStrictDominantF4Cartan f4RhoVec := by
  simp [IsStrictDominantF4Cartan, f4RhoVec]; norm_num

/-- Explicit regular Cartan element `f4RegCartan := f4OfCartan ![11, 5, 3, 1] ∈ F4LieAlg`. -/
def f4RegCartan : F4LieAlg := f4OfCartan f4RhoVec

private lemma jMat8_mulVec_eq_zero_of_ne {a : Fin 4 → ℝ} (ha : ∀ k : Fin 4, a k ≠ 0) {u : OctR}
    (hu : (jMat8 a).1 *ᵥ u = 0) : u = 0 := by
  apply toC4_injective; funext k
  have hk := congrFun (congrArg toC4 hu) k
  rw [jMat8_val, toC4_jMat8Raw_mulVec] at hk
  have hzero : toC4 (0 : OctR) k = 0 := by fin_cases k <;> exact Complex.ext rfl rfl
  rw [hzero] at hk
  have hne : (a k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (ha k)) Complex.I_ne_zero
  exact (mul_eq_zero.mp hk).resolve_left hne |>.trans hzero.symm

private lemma block2_comm_zero {r₁ r₂ a b c d : ℝ} (h1 : r₁ ≠ r₂) (h2 : r₁ ≠ -r₂)
    (e1 : -r₁ * c = b * r₂) (e2 : -r₁ * d = -a * r₂) (e3 : r₁ * a = d * r₂) (e4 : r₁ * b = -c * r₂) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hm : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr h1
  have hp : r₁ + r₂ ≠ 0 := by intro h; exact h2 (by linarith)
  have had1 : (r₁ - r₂) * (a + d) = 0 := by linear_combination e3 - e2
  have had2 : (r₁ + r₂) * (a - d) = 0 := by linear_combination e3 + e2
  have hbc1 : (r₁ - r₂) * (b - c) = 0 := by linear_combination e4 + e1
  have hbc2 : (r₁ + r₂) * (b + c) = 0 := by linear_combination e4 - e1
  have ha1 : a + d = 0 := (mul_eq_zero.mp had1).resolve_left hm
  have ha2 : a - d = 0 := (mul_eq_zero.mp had2).resolve_left hp
  have hb1 : b - c = 0 := (mul_eq_zero.mp hbc1).resolve_left hm
  have hb2 : b + c = 0 := (mul_eq_zero.mp hbc2).resolve_left hp
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma so8_comm_reg_eq_jMat8 (A : SO8R) (hA : ⁅jMat8 f4RhoVec, A⁆ = 0) : ∃ ψ : Fin 4 → ℝ, A = jMat8 ψ := by
  let r := f4RhoVec
  let ψ : Fin 4 → ℝ := ![A.1 1 0, A.1 3 2, A.1 5 4, A.1 7 6]
  have hcomm : (jMat8 r).1 * A.1 = A.1 * (jMat8 r).1 := sub_eq_zero.mp (congrArg Subtype.val hA)
  have hanti (i j : Fin 8) : A.1 j i = -A.1 i j := by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrArg (fun M : Mat8R => M i j) ((LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mp A.2)
  have hdiag (i : Fin 8) : A.1 i i = 0 := by linarith [hanti i i]
  have hent (i j : Fin 8) : ((jMat8 r).1 * A.1) i j = (A.1 * (jMat8 r).1) i j := congrFun (congrFun hcomm i) j
  have hJ (a : Fin 4 → ℝ) (i j : Fin 8) : (jMat8 a).1 i j =
      if i.val / 2 = j.val / 2 then
        if i.val % 2 = 0 ∧ j.val % 2 = 1 then -a ⟨i.val / 2, by omega⟩
        else if i.val % 2 = 1 ∧ j.val % 2 = 0 then a ⟨i.val / 2, by omega⟩ else 0
      else 0 := by fin_cases i <;> fin_cases j <;> simp [jMat8Raw, ofC4, toC4]
  have hblock (p q : Fin 4) (hpq : p ≠ q) :
      A.1 ⟨2 * p.val, by omega⟩ ⟨2 * q.val, by omega⟩ = 0 ∧ A.1 ⟨2 * p.val, by omega⟩ ⟨2 * q.val + 1, by omega⟩ = 0 ∧
      A.1 ⟨2 * p.val + 1, by omega⟩ ⟨2 * q.val, by omega⟩ = 0 ∧ A.1 ⟨2 * p.val + 1, by omega⟩ ⟨2 * q.val + 1, by omega⟩ = 0 := by
    let i₀ : Fin 8 := ⟨2 * p.val, by omega⟩; let i₁ : Fin 8 := ⟨2 * p.val + 1, by omega⟩
    let j₀ : Fin 8 := ⟨2 * q.val, by omega⟩; let j₁ : Fin 8 := ⟨2 * q.val + 1, by omega⟩
    have hi0 (k : Fin 8) : (jMat8 r).1 i₀ k = if k = i₁ then -r p else 0 := by
      rw [hJ]; by_cases hk : k = i₁
      · subst hk; simp [i₀, i₁, Nat.mul_add_div]
      · rw [if_neg hk]; split_ifs with h1 h2 h3
        · exfalso; apply hk; ext; dsimp [i₀, i₁] at h1 h2 ⊢; omega
        · dsimp [i₀, i₁] at h3; omega
        · rfl
        · rfl
    have hi1 (k : Fin 8) : (jMat8 r).1 i₁ k = if k = i₀ then r p else 0 := by
      rw [hJ]; by_cases hk : k = i₀
      · subst hk; simp [i₀, i₁, Nat.mul_add_div]
      · rw [if_neg hk]; split_ifs with h1 h2 h3
        · dsimp [i₀, i₁] at h2; omega
        · exfalso; apply hk; ext; dsimp [i₀, i₁] at h1 h3 ⊢; omega
        · rfl
        · rfl
    have hj0 (k : Fin 8) : (jMat8 r).1 k j₀ = if k = j₁ then r q else 0 := by
      rw [hJ]; by_cases hk : k = j₁
      · subst hk; simp [j₀, j₁, Nat.mul_add_div]
      · rw [if_neg hk]; split_ifs with h1 h2 h3
        · dsimp [j₀, j₁] at h2; omega
        · exfalso; apply hk; ext; dsimp [j₀, j₁] at h1 h3 ⊢; omega
        · rfl
        · rfl
    have hj1 (k : Fin 8) : (jMat8 r).1 k j₁ = if k = j₀ then -r q else 0 := by
      rw [hJ]; by_cases hk : k = j₀
      · subst hk; simp [j₀, j₁, Nat.mul_add_div]
      · rw [if_neg hk]; split_ifs with h1 h2 h3
        · exfalso; apply hk; ext; dsimp [j₀, j₁] at h1 h2 ⊢; omega
        · dsimp [j₀, j₁] at h3; omega
        · rfl
        · rfl
    have hne : r p ≠ r q ∧ r p ≠ -r q := by fin_cases p <;> fin_cases q <;> first | exact absurd rfl hpq | (simp [r, f4RhoVec]; norm_num)
    have e1 := hent i₀ j₀; have e2 := hent i₀ j₁; have e3 := hent i₁ j₀; have e4 := hent i₁ j₁
    simp only [Matrix.mul_apply, hi0, hi1, hj0, hj1, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e1 e2 e3 e4
    exact block2_comm_zero hne.1 hne.2 e1 (by linarith) e3 (by linarith)
  refine ⟨ψ, Subtype.ext ?_⟩
  ext i j; rw [hJ]; by_cases hdiv : i.val / 2 = j.val / 2
  · rw [if_pos hdiv]
    have hsub : ∀ p : Fin 4, ∀ a b : Fin 2, A.1 ⟨2 * p.val + a.val, by omega⟩ ⟨2 * p.val + b.val, by omega⟩ =
        if a = 0 ∧ b = 1 then -ψ p else if a = 1 ∧ b = 0 then ψ p else 0 := fun p a b => by
      fin_cases p <;> fin_cases a <;> fin_cases b <;> simp [ψ, hdiag, hanti 1 0, hanti 3 2, hanti 5 4, hanti 7 6]
    have hi : i = ⟨2 * (i.val / 2) + i.val % 2, by omega⟩ := by ext; dsimp; omega
    have hj : j = ⟨2 * (i.val / 2) + j.val % 2, by omega⟩ := by ext; dsimp; omega
    have hspec := hsub ⟨i.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩
    conv_lhs => rw [hi, hj]
    simpa [Fin.ext_iff] using hspec
  · rw [if_neg hdiv]
    have hpq : (⟨i.val / 2, by omega⟩ : Fin 4) ≠ ⟨j.val / 2, by omega⟩ := fun h => hdiv (congrArg Fin.val h)
    have hb := hblock ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ hpq
    rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi <;> rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj
    · convert hb.1 using 2 <;> ext <;> dsimp <;> omega
    · convert hb.2.1 using 2 <;> ext <;> dsimp <;> omega
    · convert hb.2.2.1 using 2 <;> ext <;> dsimp <;> omega
    · convert hb.2.2.2 using 2 <;> ext <;> dsimp <;> omega

/-- **Exact Centralizer of `f4RegCartan`:** `[D, f4RegCartan] = 0 ↔ D ∈ range f4OfCartan`. -/
theorem f4_bracket_reg_eq_zero_iff (D : F4LieAlg) :
    f4Bracket D f4RegCartan = 0 ↔ ∃ ψ : Fin 4 → ℝ, D = f4OfCartan ψ := by
  constructor
  · intro h
    obtain ⟨⟨A, u₁, u₂, u₃⟩, rfl⟩ := f4ParamEquiv.surjective D
    have hneg : f4Bracket f4RegCartan (f4ParamMap (A, u₁, u₂, u₃)) = 0 := by
      have h' : f4Bracket (f4ParamMap (A, u₁, u₂, u₃)) f4RegCartan = 0 := h
      apply Subtype.ext; have h'' := congrArg Subtype.val h'
      change f4RegCartan.1 * _ - _ * f4RegCartan.1 = 0
      change _ * f4RegCartan.1 - f4RegCartan.1 * _ = 0 at h''
      exact neg_eq_zero.mp (by rw [← h'']; abel)
    rw [f4RegCartan, f4Bracket_cartan, ← map_zero f4ParamMap] at hneg
    have htuple := f4ParamMap_bijective.1 hneg
    have hA : ⁅jMat8 f4RhoVec, A⁆ = 0 := congrArg Prod.fst htuple
    have hu1 : (jMat8 f4RhoVec).1 *ᵥ u₁ = 0 := congrArg (fun p : F4ParamR => p.2.1) htuple
    have hu2 : (jMat8 (f4Ang2SO8 f4RhoVec)).1 *ᵥ u₂ = 0 := congrArg (fun p : F4ParamR => p.2.2.1) htuple
    have hu3 : (jMat8 (f4Ang3SO8 f4RhoVec)).1 *ᵥ u₃ = 0 := congrArg (fun p : F4ParamR => p.2.2.2) htuple
    have h1 : u₁ = 0 := jMat8_mulVec_eq_zero_of_ne (fun k => by fin_cases k <;> simp [f4RhoVec]) hu1
    have h2 : u₂ = 0 := jMat8_mulVec_eq_zero_of_ne (fun k => by fin_cases k <;> (simp [f4Ang2SO8, f4Ang2, f4SO8ToTorus, f4RhoVec]; norm_num)) hu2
    have h3 : u₃ = 0 := jMat8_mulVec_eq_zero_of_ne (fun k => by fin_cases k <;> (simp [f4Ang3SO8, f4Ang3, f4SO8ToTorus, f4RhoVec]; norm_num)) hu3
    obtain ⟨ψ, rfl⟩ := so8_comm_reg_eq_jMat8 A hA
    exact ⟨ψ, by subst h1 h2 h3; exact f4ParamMap_d0 (jMat8 ψ)⟩
  · rintro ⟨ψ, rfl⟩
    rw [f4RegCartan, f4OfCartan, f4OfCartan, f4Bracket_d0_d0]
    have hcomm : ⁅jMat8 ψ, jMat8 f4RhoVec⁆ = 0 := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => toC4_injective <| by
      change toC4 ((jMat8Raw ψ * jMat8Raw f4RhoVec - jMat8Raw f4RhoVec * jMat8Raw ψ) *ᵥ Pi.single j 1) = toC4 ((0 : Mat8R) *ᵥ Pi.single j 1)
      have hsub (x y : OctR) : toC4 (x - y) = toC4 x - toC4 y := funext fun k => by fin_cases k <;> exact Complex.ext rfl rfl
      rw [Matrix.sub_mulVec, hsub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, toC4_jMat8Raw_mulVec, toC4_jMat8Raw_mulVec,
        toC4_jMat8Raw_mulVec, toC4_jMat8Raw_mulVec, Matrix.zero_mulVec]
      funext k; have hz : toC4 (0 : OctR) k = 0 := by fin_cases k <;> exact Complex.ext rfl rfl
      rw [hz]; simp only [Pi.sub_apply]; ring
    rw [hcomm, map_zero]

/-! ### 2. Hunt Variational Cartan Conjugacy & Exponential Maximal-Torus Conjugacy -/

private lemma f4_hunt_conjugate_to_cartan (D : F4LieAlg) :
    ∃ (g : CompactF4) (ψ : Fin 4 → ℝ), f4AdAct g D = f4OfCartan ψ ∧
      ∀ h : CompactF4, dotProduct (f4ToVec52 (f4AdAct h D)) (f4ToVec52 f4RegCartan) ≤
        dotProduct (f4ToVec52 (f4OfCartan ψ)) (f4ToVec52 f4RegCartan) := by
  obtain ⟨h, ⟨g, rfl⟩, hmax, hcomm⟩ := hunt_variational_commuting f4Bracket52 f4Bracket52_add_right
    f4Bracket52_smul_right f4Bracket52_skew dotProduct_f4Bracket52_skew f4AdO52.range isCompact_f4AdO52_range
    (fun z t => ⟨f4AdO52 (f4Exp (f4ToVec52.symm z) t), ⟨f4Exp (f4ToVec52.symm z) t, rfl⟩, f4AdO52_f4Exp_eq z t⟩)
    (f4ToVec52 D) (f4ToVec52 f4RegCartan)
  have hact : (f4AdO52 g).1 *ᵥ f4ToVec52 D = f4ToVec52 (f4AdAct g D) := by
    change f4AdO52Mat g *ᵥ f4ToVec52 D = _; rw [f4AdO52Mat_mulVec, LinearEquiv.symm_apply_apply]
  rw [hact] at hcomm
  have hbr : f4Bracket (f4AdAct g D) f4RegCartan = 0 := f4ToVec52.injective <| by
    simpa [f4Bracket52, map_zero] using hcomm
  obtain ⟨ψ, hψ⟩ := (f4_bracket_reg_eq_zero_iff (f4AdAct g D)).mp hbr
  refine ⟨g, ψ, hψ, fun k => ?_⟩
  have hk := hmax (f4AdO52 k) ⟨k, rfl⟩
  have hactk : (f4AdO52 k).1 *ᵥ f4ToVec52 D = f4ToVec52 (f4AdAct k D) := by
    change f4AdO52Mat k *ᵥ f4ToVec52 D = _; rw [f4AdO52Mat_mulVec, LinearEquiv.symm_apply_apply]
  rwa [hactk, hact, hψ] at hk

/-- **Cartan Subalgebra Conjugacy for `f₄`:** every derivation `D ∈ Der(J₃(𝕆))` is `CompactF4`-conjugate to `f4OfCartan ψ`. -/
theorem f4_exists_conj_cartan (D : F4LieAlg) :
    ∃ (g : CompactF4) (ψ : Fin 4 → ℝ), f4AdAct g D = f4OfCartan ψ := by
  obtain ⟨g, ψ, hψ, _⟩ := f4_hunt_conjugate_to_cartan D; exact ⟨g, ψ, hψ⟩

/-- **Exponential Maximal-Torus Conjugacy for `CompactF4`:** every `f4Exp D t` is `CompactF4`-conjugate to `f4TorusSO8 ψ`. -/
theorem f4_exp_exists_conj_torus (D : F4LieAlg) (t : ℝ) :
    ∃ (g : CompactF4) (ψ : Fin 4 → ℝ), g * f4Exp D t * g⁻¹ = f4TorusSO8 ψ := by
  obtain ⟨g, ψ, hψ⟩ := f4_exists_conj_cartan D
  exact ⟨g, t • ψ, by rw [f4Exp_conj, hψ, f4Exp_ofCartan]⟩

/-! ### 3. Closed Dominant Weyl-Chamber Existence, Dominance Inequality, and Weyl-Orbit Uniqueness -/

private def f4Refl3Mat : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![2, 1, 1, 1], ![-1, 0, -1, -1], ![-1, -1, 0, -1], ![-1, -1, -1, 0]]

private def f4SimpleRefl : Fin 4 → F4Weyl
  | 0 => b4ToF4Weyl 1 (Equiv.swap 1 2)
  | 1 => b4ToF4Weyl 1 (Equiv.swap 2 3)
  | 2 => b4ToF4Weyl ![1, 1, 1, -1] 1
  | 3 => ⟨f4Refl3Mat, by decide⟩

def f4PMatR : Matrix (Fin 4) (Fin 4) ℝ := ![![1, 0, 0, 0], ![1, 2, 0, 0], ![1, 0, 2, 0], ![1, 0, 0, 2]]
def f4PInvMatR : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, 0, 0], ![-(1 / 2), 1 / 2, 0, 0], ![-(1 / 2), 0, 1 / 2, 0], ![-(1 / 2), 0, 0, 1 / 2]]

lemma f4PMatR_mul_inv : f4PMatR * f4PInvMatR = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> (simp [f4PMatR, f4PInvMatR]; try norm_num)
lemma f4PInvMatR_mul : f4PInvMatR * f4PMatR = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> (simp [f4PMatR, f4PInvMatR]; try norm_num)
lemma f4PMatR_t_mul : f4PMatRᵀ * f4PMatR = f4Gram.map (Int.cast : ℤ → ℝ) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply]; simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> (simp [f4PMatR, f4Gram]; try norm_num)

private lemma f4WeylMat_simpleRefl_dot (k : Fin 4) (y z : Fin 4 → ℝ) :
    dotProduct ((f4WeylMat (f4SimpleRefl k)).1 *ᵥ y) z = dotProduct y z -
      match k with
      | 0 => (y 1 - y 2) * (z 1 - z 2)
      | 1 => (y 2 - y 3) * (z 2 - z 3)
      | 2 => 2 * y 3 * z 3
      | 3 => (1 / 2 : ℝ) * (y 0 - y 1 - y 2 - y 3) * (z 0 - z 1 - z 2 - z 3) := by
  fin_cases k
  · simp only [f4SimpleRefl, f4WeylMat_b4ToF4Weyl, dotProduct, Fin.sum_univ_four, Pi.one_apply, Units.val_one, Int.cast_one, one_mul,
      show (Equiv.swap (1 : Fin 4) 2).symm 0 = 0 by decide, show (Equiv.swap (1 : Fin 4) 2).symm 1 = 2 by decide,
      show (Equiv.swap (1 : Fin 4) 2).symm 2 = 1 by decide, show (Equiv.swap (1 : Fin 4) 2).symm 3 = 3 by decide]; ring
  · simp only [f4SimpleRefl, f4WeylMat_b4ToF4Weyl, dotProduct, Fin.sum_univ_four, Pi.one_apply, Units.val_one, Int.cast_one, one_mul,
      show (Equiv.swap (2 : Fin 4) 3).symm 0 = 0 by decide, show (Equiv.swap (2 : Fin 4) 3).symm 1 = 1 by decide,
      show (Equiv.swap (2 : Fin 4) 3).symm 2 = 3 by decide, show (Equiv.swap (2 : Fin 4) 3).symm 3 = 2 by decide]; ring
  · simp only [f4SimpleRefl, f4WeylMat_b4ToF4Weyl, dotProduct, Fin.sum_univ_four, show (1 : Equiv.Perm (Fin 4)).symm = 1 from rfl,
      Equiv.Perm.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]; ring
  · change dotProduct ((f4WeylMat (f4SimpleRefl 3)).1 *ᵥ y) z = dotProduct y z - (1 / 2 : ℝ) * (y 0 - y 1 - y 2 - y 3) * (z 0 - z 1 - z 2 - z 3)
    have hm3 : (f4WeylMat (f4SimpleRefl 3)).1 =
        ![![1 / 2, 1 / 2, 1 / 2, 1 / 2], ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)],
          ![1 / 2, -(1 / 2), 1 / 2, -(1 / 2)], ![1 / 2, -(1 / 2), -(1 / 2), 1 / 2]] := by
      change f4PMatR * f4Refl3Mat.map (Int.cast : ℤ → ℝ) * f4PInvMatR = _
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply]
      fin_cases i <;> fin_cases j <;> (simp [f4PMatR, f4Refl3Mat, f4PInvMatR]; try norm_num)
    rw [hm3]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

private lemma isDominant_of_max_dot_strict {y z : Fin 4 → ℝ} (hz : IsStrictDominantF4Cartan z)
    (hmax : ∀ k : Fin 4, dotProduct ((f4WeylMat (f4SimpleRefl k)).1 *ᵥ y) z ≤ dotProduct y z) :
    IsDominantF4Cartan y := by
  have h0 := hmax 0; have h1 := hmax 1; have h2 := hmax 2; have h3 := hmax 3
  rw [f4WeylMat_simpleRefl_dot] at h0 h1 h2 h3
  rcases hz with ⟨hz1, hz2, hz3, hz0⟩
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- **Existence in the Closed Dominant Weyl Chamber:** every `D ∈ F4LieAlg` is `CompactF4`-conjugate to a dominant Cartan element. -/
theorem f4_exists_conj_dominant_cartan (D : F4LieAlg) :
    ∃ (g : CompactF4) (ψ : Fin 4 → ℝ), IsDominantF4Cartan ψ ∧ f4AdAct g D = f4OfCartan ψ := by
  obtain ⟨g, ψ, hψ, hmax⟩ := f4_hunt_conjugate_to_cartan D
  refine ⟨g, ψ, isDominant_of_max_dot_strict f4RhoVec_strictDominant fun k => ?_, hψ⟩
  obtain ⟨n, hn⟩ := compactF4_realizes_all_weyl_cartan (f4SimpleRefl k)
  have hk := hmax (n * g)
  rw [f4AdAct_mul, hψ, hn, f4RegCartan, dotProduct_f4ToVec52_cartan, dotProduct_f4ToVec52_cartan] at hk
  exact hk

private lemma f4WeylMat_mulVec_toU (w : F4Weyl) (c : Fin 4 → ℤ) :
    (f4WeylMat w).1 *ᵥ (fun i => (f4ToU c i : ℝ)) = fun i => (f4ToU (w.val *ᵥ c) i : ℝ) := by
  have hP (v : Fin 4 → ℤ) : (fun i => (f4ToU v i : ℝ)) = f4PMatR *ᵥ (fun i => (v i : ℝ)) := funext fun i => by
    fin_cases i <;> (simp [f4ToU, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try ring)
  rw [hP c, hP (w.val *ᵥ c)]
  change (f4PMatR * w.val.map (Int.cast : ℤ → ℝ) * f4PInvMatR) *ᵥ (f4PMatR *ᵥ fun i => (c i : ℝ)) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, f4PInvMatR_mul, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  congr 1; funext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private def f4E0Int : Fin 4 → ℤ := ![2, -1, -1, -1]

private lemma mem_f4ShortRoots_of_norm4 {c : Fin 4 → ℤ} (h : f4ToU c ⬝ᵥ f4ToU c = 4) : c ∈ f4ShortRoots := by
  have hsq : f4ToU c 0 * f4ToU c 0 + f4ToU c 1 * f4ToU c 1 + f4ToU c 2 * f4ToU c 2 + f4ToU c 3 * f4ToU c 3 ≤ 4 := by
    simpa [dotProduct, Fin.sum_univ_four] using le_of_eq h
  have hbnd (k : Fin 4) : -2 ≤ f4ToU c k ∧ f4ToU c k ≤ 2 := by
    have hk : f4ToU c k * f4ToU c k ≤ 4 := by fin_cases k <;> dsimp <;> nlinarith [mul_self_nonneg (f4ToU c 0), mul_self_nonneg (f4ToU c 1), mul_self_nonneg (f4ToU c 2), mul_self_nonneg (f4ToU c 3)]
    exact ⟨by by_contra; nlinarith, by by_contra; nlinarith⟩
  have h0 := hbnd 0; have h1 := hbnd 1; have h2 := hbnd 2; have h3 := hbnd 3
  simp only [f4ToU, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  let g : Fin 4 → Fin 5 := fun k => ⟨(c k + 2).toNat, by fin_cases k <;> dsimp <;> omega⟩
  have hceq : c = ![(g 0 : ℤ) - 2, (g 1 : ℤ) - 2, (g 2 : ℤ) - 2, (g 3 : ℤ) - 2] := funext fun k => by fin_cases k <;> simp [g] <;> omega
  rw [hceq]
  exact (show ∀ a0 a1 a2 a3 : Fin 5, let v : Fin 4 → ℤ := ![(a0 : ℤ) - 2, (a1 : ℤ) - 2, (a2 : ℤ) - 2, (a3 : ℤ) - 2]
    f4ToU v ⬝ᵥ f4ToU v = 4 → v ∈ f4ShortRoots by decide) (g 0) (g 1) (g 2) (g 3) (hceq ▸ h)

private lemma f4_coord0_le_of_dominant {x : Fin 4 → ℝ} (hx : IsDominantF4Cartan x) (w : F4Weyl) :
    ((f4WeylMat w).1 *ᵥ x) 0 ≤ x 0 ∧
      (IsStrictDominantF4Cartan x → ((f4WeylMat w).1 *ᵥ x) 0 = x 0 → (w⁻¹).val *ᵥ f4E0Int = f4E0Int) := by
  have he0 : (fun i => (f4ToU f4E0Int i : ℝ)) = ![2, 0, 0, 0] := funext fun i => by fin_cases i <;> simp [f4ToU, f4E0Int]
  have hdot : 2 * ((f4WeylMat w).1 *ᵥ x) 0 = dotProduct x (fun i => (f4ToU ((w⁻¹).val *ᵥ f4E0Int) i : ℝ)) := by
    have h1 : dotProduct ((f4WeylMat w).1 *ᵥ x) ![2, 0, 0, 0] = 2 * ((f4WeylMat w).1 *ᵥ x) 0 := by simp [dotProduct, Fin.sum_univ_four]; ring
    rw [← h1, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm, ← orth_inv_val (f4WeylMat w), ← map_inv, ← he0, f4WeylMat_mulVec_toU]
  have hmem : (w⁻¹).val *ᵥ f4E0Int ∈ f4ShortRoots := mem_f4ShortRoots_of_norm4 <| by
    have hfu (a : Fin 4 → ℤ) : f4ToU a ⬝ᵥ f4ToU a = a ⬝ᵥ (f4Gram *ᵥ a) := by simp [f4ToU, f4Gram, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
    rw [hfu, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (w⁻¹).orth, dotProduct_comm, ← hfu]
    decide
  have hpos : ∀ r ∈ f4ShortRoots, r = f4E0Int ∨ (2 - f4ToU r 0 ≥ 1 ∧ 2 - f4ToU r 0 - f4ToU r 1 ≥ 0 ∧
      4 - 2 * f4ToU r 0 - f4ToU r 1 - f4ToU r 2 ≥ 0 ∧ 6 - 3 * f4ToU r 0 - f4ToU r 1 - f4ToU r 2 - f4ToU r 3 ≥ 0) := by decide
  rcases hpos _ hmem with heq | ⟨ca, cb, cc, cd⟩
  · rw [heq, he0] at hdot; have h2 : dotProduct x ![2, 0, 0, 0] = 2 * x 0 := by simp [dotProduct, Fin.sum_univ_four]; ring
    rw [h2] at hdot; exact ⟨by linarith, fun _ _ => heq⟩
  · set v : Fin 4 → ℝ := fun i => (f4ToU ((w⁻¹).val *ᵥ f4E0Int) i : ℝ)
    have hca : (1 : ℝ) ≤ 2 - v 0 := by dsimp only [v]; exact_mod_cast ca
    have hcb : (0 : ℝ) ≤ 2 - v 0 - v 1 := by dsimp only [v]; exact_mod_cast cb
    have hcc : (0 : ℝ) ≤ 4 - 2 * v 0 - v 1 - v 2 := by dsimp only [v]; exact_mod_cast cc
    have hcd : (0 : ℝ) ≤ 6 - 3 * v 0 - v 1 - v 2 - v 3 := by dsimp only [v]; exact_mod_cast cd
    have hid : 2 * x 0 - dotProduct x v = (2 - v 0) * (x 0 - x 1 - x 2 - x 3) + (2 - v 0 - v 1) * (x 1 - x 2) +
        (4 - 2 * v 0 - v 1 - v 2) * (x 2 - x 3) + (6 - 3 * v 0 - v 1 - v 2 - v 3) * x 3 := by simp [dotProduct, Fin.sum_univ_four]; ring
    rcases hx with ⟨h1, h2, h3, h0⟩
    refine ⟨by nlinarith [hdot, hid], fun hs he => ?_⟩
    rcases hs with ⟨hs1, hs2, hs3, hs0⟩; exfalso; nlinarith [hdot, hid]

/-- **Real Strict Chamber Disjointness:** if `x` is strictly dominant and `w • x` is closed dominant, then `w = 1`. -/
theorem f4_real_strict_chamber_eq_one {x : Fin 4 → ℝ} (hx : IsStrictDominantF4Cartan x) (w : F4Weyl)
    (hwx : IsDominantF4Cartan ((f4WeylMat w).1 *ᵥ x)) : w = 1 := by
  have hxdom : IsDominantF4Cartan x := ⟨le_of_lt hx.1, le_of_lt hx.2.1, le_of_lt hx.2.2.1, le_of_lt hx.2.2.2⟩
  have h1 := f4_coord0_le_of_dominant hxdom w
  have h2 := (f4_coord0_le_of_dominant hwx w⁻¹).1
  rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one, OneMemClass.coe_one, Matrix.one_mulVec] at h2
  have hfix : w.val *ᵥ f4E0Int = f4E0Int := by
    have hinv := h1.2 hx (le_antisymm h1.1 h2)
    have h := congrArg (w.val *ᵥ ·) hinv
    rw [Matrix.mulVec_mulVec, show w.val * (w⁻¹).val = 1 from congrArg F4Weyl.val (mul_inv_cancel w), Matrix.one_mulVec] at h
    exact h.symm
  let ej (j : Fin 3) : Fin 4 → ℤ := Pi.single j.succ 1
  have he (j : Fin 3) : ∃ (p : Fin 3) (ε : ℤˣ), f4ToU (w.val *ᵥ ej j) = Pi.single p.succ (2 * (ε : ℤ)) := by
    have hfu (a b : Fin 4 → ℤ) : f4ToU a ⬝ᵥ f4ToU b = a ⬝ᵥ (f4Gram *ᵥ b) := by simp [f4ToU, f4Gram, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
    have hsm (a b : Fin 4 → ℤ) : f4ToU (w.val *ᵥ a) ⬝ᵥ f4ToU (w.val *ᵥ b) = f4ToU a ⬝ᵥ f4ToU b := by
      rw [hfu, hfu, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, w.orth, dotProduct_comm]
    have hnorm : f4ToU (w.val *ᵥ ej j) ⬝ᵥ f4ToU (w.val *ᵥ ej j) = 4 := by rw [hsm]; fin_cases j <;> decide
    have horth : f4ToU (w.val *ᵥ ej j) 0 = 0 := by
      have h0 : f4ToU (w.val *ᵥ ej j) ⬝ᵥ f4ToU (w.val *ᵥ f4E0Int) = 0 := by rw [hsm]; fin_cases j <;> decide
      rw [hfix] at h0; simp [f4ToU, f4E0Int, dotProduct, Fin.sum_univ_four] at h0; change (w.val *ᵥ ej j) 0 = 0; omega
    exact (show ∀ c ∈ f4ShortRoots, f4ToU c 0 = 0 → ∃ (p : Fin 3) (ε : ℤˣ), f4ToU c = Pi.single p.succ (2 * (ε : ℤ)) by decide) _ (mem_f4ShortRoots_of_norm4 hnorm) horth
  choose p ε hp using he
  have hcol (j : Fin 3) : (f4WeylMat w).1 *ᵥ Pi.single j.succ (1 : ℝ) = Pi.single (p j).succ (ε j : ℝ) := by
    have h2u : (fun i => (f4ToU (ej j) i : ℝ)) = (2 : ℝ) • Pi.single j.succ 1 := funext fun i => by fin_cases j <;> fin_cases i <;> simp [ej, f4ToU]
    have h2p : (fun i => (f4ToU (w.val *ᵥ ej j) i : ℝ)) = (2 : ℝ) • Pi.single (p j).succ (ε j : ℝ) := funext fun i => by
      rw [hp j]; simp only [Pi.single_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
    have hm := f4WeylMat_mulVec_toU w (ej j); rw [h2u, Matrix.mulVec_smul, h2p] at hm
    exact smul_right_injective (Fin 4 → ℝ) (by norm_num : (2 : ℝ) ≠ 0) hm
  have hcol0 : (f4WeylMat w).1 *ᵥ Pi.single 0 (1 : ℝ) = Pi.single 0 1 := by
    have he0 : (fun i => (f4ToU f4E0Int i : ℝ)) = (2 : ℝ) • Pi.single 0 1 := funext fun i => by fin_cases i <;> simp [f4ToU, f4E0Int]
    have hm := f4WeylMat_mulVec_toU w f4E0Int; rw [hfix, he0, Matrix.mulVec_smul] at hm
    exact smul_right_injective (Fin 4 → ℝ) (by norm_num : (2 : ℝ) ≠ 0) hm
  have hpinj : Function.Injective p := fun a b hab => by
    by_contra hne
    have hd := orth_dot (f4WeylMat w) (Pi.single a.succ (1 : ℝ)) (Pi.single b.succ 1)
    rw [hcol a, hcol b, hab, dotProduct_single, Pi.single_eq_same, dotProduct_single, Pi.single_eq_of_ne (fun h => hne (Fin.succ_injective _ h).symm)] at hd
    rcases Int.units_eq_one_or (ε a) with h1 | h1 <;> rcases Int.units_eq_one_or (ε b) with h2 | h2 <;> simp [h1, h2] at hd
  have hy_val (j : Fin 3) : ((f4WeylMat w).1 *ᵥ x) (p j).succ = (ε j : ℝ) * x j.succ := by
    have hxexp : x = x 0 • Pi.single 0 1 + x 1 • Pi.single (0 : Fin 3).succ 1 + x 2 • Pi.single (1 : Fin 3).succ 1 + x 3 • Pi.single (2 : Fin 3).succ 1 :=
      funext fun i => by fin_cases i <;> simp
    conv_lhs => rw [hxexp]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hcol0, hcol 0, hcol 1, hcol 2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.succ_ne_zero, ↓reduceIte]
    fin_cases j <;> (simp [hpinj.eq_iff, Fin.succ_inj]; ring)
  have hε1 (j : Fin 3) : ε j = 1 := by
    have hv := hy_val j
    have hpx : 0 < x j.succ := by rcases hx with ⟨h1, h2, h3, _⟩; fin_cases j <;> dsimp <;> linarith
    have hpy : 0 ≤ ((f4WeylMat w).1 *ᵥ x) (p j).succ := by
      rcases hwx with ⟨h1, h2, h3, _⟩; generalize p j = q; fin_cases q <;> dsimp <;> linarith
    rcases Int.units_eq_one_or (ε j) with h | h; · exact h
    · simp [h] at hv; linarith
  have hp_id (j : Fin 3) : p j = j := by
    have hvals : ∀ a : Fin 3, ((f4WeylMat w).1 *ᵥ x) (p a).succ = x a.succ := fun a => by simpa [hε1 a] using hy_val a
    have hmono : ∀ a b : Fin 3, a < b → p a < p b := fun a b hab => by
      have hxa : x b.succ < x a.succ := by rcases hx with ⟨h1, h2, h3, _⟩; fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | (dsimp; linarith)
      by_contra hle; push Not at hle
      have hya : ((f4WeylMat w).1 *ᵥ x) (p a).succ ≤ ((f4WeylMat w).1 *ᵥ x) (p b).succ := by
        rcases hwx with ⟨h1, h2, h3, _⟩
        generalize p a = qa at hle ⊢; generalize p b = qb at hle ⊢
        fin_cases qa <;> fin_cases qb <;> first | exact absurd hle (by decide) | (dsimp; linarith)
      rw [hvals a, hvals b] at hya; linarith
    have h01 : (p 0).val < (p 1).val := hmono 0 1 (by decide)
    have h12 : (p 1).val < (p 2).val := hmono 1 2 (by decide)
    have h2lt : (p 2).val < 3 := (p 2).isLt
    fin_cases j <;> (dsimp; ext; omega)
  exact f4WeylMat_injective <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    rw [map_one, OneMemClass.coe_one, Matrix.one_mulVec]
    exact Fin.cases hcol0 (fun k => by simpa [hp_id k, hε1 k] using hcol k) j

/-- **Closed Dominant Chamber Dominance Inequality:** for ALL closed dominant `x, z` and ALL `w ∈ W(F₄)`,
`⟨w • x, z⟩ ≤ ⟨x, z⟩`. -/
theorem f4_weyl_dominant_dot_le {x z : Fin 4 → ℝ} (hx : IsDominantF4Cartan x) (hz : IsDominantF4Cartan z) (w : F4Weyl) :
    dotProduct ((f4WeylMat w).1 *ᵥ x) z ≤ dotProduct x z := by
  have hstrict (x' z' : Fin 4 → ℝ) (hx' : IsStrictDominantF4Cartan x') (hz' : IsStrictDominantF4Cartan z') :
      dotProduct ((f4WeylMat w).1 *ᵥ x') z' ≤ dotProduct x' z' := by
    obtain ⟨wm, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset F4Weyl) (fun u => dotProduct ((f4WeylMat u).1 *ᵥ x') z') ⟨1, Finset.mem_univ 1⟩
    have hdom : IsDominantF4Cartan ((f4WeylMat wm).1 *ᵥ x') := isDominant_of_max_dot_strict hz' fun k => by
      have hm := hmax (f4SimpleRefl k * wm) (Finset.mem_univ _)
      rwa [map_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec] at hm
    have hwm1 : wm = 1 := f4_real_strict_chamber_eq_one hx' wm hdom
    have hle := hmax w (Finset.mem_univ w); rwa [hwm1, map_one, OneMemClass.coe_one, Matrix.one_mulVec] at hle
  have hxe (e : ℝ) (he : 0 < e) : IsStrictDominantF4Cartan (x + e • f4RhoVec) := by
    rcases hx with ⟨h1, h2, h3, h0⟩; rcases f4RhoVec_strictDominant with ⟨r1, r2, r3, r0⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith
  have hze (e : ℝ) (he : 0 < e) : IsStrictDominantF4Cartan (z + e • f4RhoVec) := by
    rcases hz with ⟨h1, h2, h3, h0⟩; rcases f4RhoVec_strictDominant with ⟨r1, r2, r3, r0⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith
  set A := dotProduct x z - dotProduct ((f4WeylMat w).1 *ᵥ x) z
  set B := dotProduct x f4RhoVec + dotProduct f4RhoVec z - dotProduct ((f4WeylMat w).1 *ᵥ x) f4RhoVec - dotProduct ((f4WeylMat w).1 *ᵥ f4RhoVec) z
  set C := dotProduct f4RhoVec f4RhoVec - dotProduct ((f4WeylMat w).1 *ᵥ f4RhoVec) f4RhoVec
  have hpoly (e : ℝ) (he : 0 < e) : 0 ≤ A + B * e + C * e ^ 2 := by
    have h := hstrict (x + e • f4RhoVec) (z + e • f4RhoVec) (hxe e he) (hze e he)
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
    dsimp only [A, B, C]; nlinarith
  by_contra hlt; push Not at hlt
  have hAneg : A < 0 := sub_lt_zero.mpr hlt
  let M : ℝ := |B| + |C| + 1
  have hMpos : 0 < M := by positivity
  let e : ℝ := min 1 (-A / (2 * M))
  have hepos : 0 < e := lt_min zero_lt_one (div_pos (neg_pos.mpr hAneg) (by linarith))
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : e ≤ -A / (2 * M) := min_le_right _ _
  have hBM : B * e ≤ |B| * e := mul_le_mul_of_nonneg_right (le_abs_self B) (le_of_lt hepos)
  have hCM : C * e ^ 2 ≤ |C| * e := by
    have h1 : C * e ^ 2 ≤ |C| * e ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg e)
    have h2 : e ^ 2 ≤ e := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))
  have hMe : M * e ≤ -A / 2 := by
    have h := mul_le_mul_of_nonneg_left he2 (le_of_lt hMpos)
    have hsimp : M * (-A / (2 * M)) = -A / 2 := by field_simp [ne_of_gt hMpos]
    linarith
  have h0 := hpoly e hepos; dsimp only [M] at hMe; nlinarith

/-- **Closed Dominant Weyl-Orbit Uniqueness:** two closed dominant vectors in the same `W(F₄)`-orbit are equal. -/
theorem f4_weyl_dominant_unique {ψ₁ ψ₂ : Fin 4 → ℝ} (h1 : IsDominantF4Cartan ψ₁) (h2 : IsDominantF4Cartan ψ₂)
    (w : F4Weyl) (hw : (f4WeylMat w).1 *ᵥ ψ₁ = ψ₂) : ψ₁ = ψ₂ := by
  have hle := f4_weyl_dominant_dot_le h1 h2 w; rw [hw] at hle
  have hnorm : dotProduct ψ₂ ψ₂ = dotProduct ψ₁ ψ₁ := by rw [← hw]; exact orth_dot (f4WeylMat w) ψ₁ ψ₁
  have hdiff : dotProduct (ψ₁ - ψ₂) (ψ₁ - ψ₂) ≤ 0 := by
    have h : dotProduct (ψ₁ - ψ₂) (ψ₁ - ψ₂) = dotProduct ψ₁ ψ₁ + dotProduct ψ₂ ψ₂ - 2 * dotProduct ψ₁ ψ₂ := by
      simp [dotProduct, Fin.sum_univ_four]; ring
    linarith
  funext i
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ (ψ₁ - ψ₂) j * (ψ₁ - ψ₂) j := fun j _ => mul_self_nonneg _
  have hzero : dotProduct (ψ₁ - ψ₂) (ψ₁ - ψ₂) = 0 := le_antisymm hdiff (Finset.sum_nonneg hnonneg)
  have hi := mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i (Finset.mem_univ i))
  exact sub_eq_zero.mp hi

end
end EverythingIsALie.CompactLie.F4Group
