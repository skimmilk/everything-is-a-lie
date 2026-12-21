/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Foundations.Parameters.CustodialRhoAndHiggsReps
import EverythingIsALie.Gauge.StandardModel.CertifiedReductiveEnumerator

/-!
# Electroweak SSB, Charge/Color-Breaking Obstructions, and Tree-Level Potential Stability

Machine-checked foundations for spontaneous symmetry breaking (SSB) and tree-level vacuum stability:
1. **Electroweak SSB, Goldstone Theorem, & Custodial `ρ`**:
   - Explicit `4 × 4` `SU(2)_L × U(1)_Y` gauge-boson mass-squared matrix `ewGaugeMassSq` for
     doublets `(I = 1/2, Y = 1/2)`, complex triplets `(I = 1, Y = 1)`, and real triplets
     `(I = 1, Y = 0)`, with exact eigenmodes, 1D unbroken photon kernel (`finrank ker = 1`),
     and 3D massive range (`dim G - dim H = 4 - 1 = 3` eaten Goldstones).
   - Exact custodial `ρ_tree = 1` for arbitrary numbers of `I = 1/2, |Y| = 1/2` doublets, and
     non-custodial shifts `ρ_tree < 1` (`Y = 1` triplet) and `ρ_tree > 1` (`Y = 0` triplet).
2. **Charge- and Color-Breaking (CCB) Obstructions**:
   - Exact photon zero-mode criterion on `neutralSectorMassSq`: `M² *ᵥ v_γ = 0` iff electric charge
     `Q_em = T₃ + Y` annihilates every nonzero VEV; charged VEVs (doubly-charged `Y = 2` or upper
     doublet VEV) give `m_γ² > 0` and break `U(1)_em`.
   - Color-breaking obstruction: every nonzero VEV in `SU(3)_c` representations `3, 3̄, 6, 8` is
     non-annihilated by explicit traceless Hermitian `𝔰𝔲(3)` generators (giving massive gluons),
     matching certified quadratic Casimirs `C₂(3) = C₂(3̄) = 4/3, C₂(6) = 10/3, C₂(8) = 3`.
3. **Tree-Level Stability & Li (1974) `SU(5)` Adjoint `24_H` Minimization**:
   - Exact boundedness-below of `V(H) = μ² |H|² + λ |H|⁴` (iff `λ > 0` when `μ² < 0`) and exact
     2HDM copositivity (`λ₁ > 0 ∧ λ₂ > 0 ∧ λ₃ + √(λ₁ λ₂) > 0`).
   - Exact minimization of `V(Σ) = -(μ²/2) Tr(Σ²) + (a/4)(Tr Σ²)² + (b/2) Tr(Σ⁴)` along
     `SU(3)×SU(2)×U(1)` (`V_321 = -μ⁴ / (4 (a + 7b/15))`) vs. `SU(4)×U(1)`
     (`V_41 = -μ⁴ / (4 (a + 13b/10))`), proving `V_321 < V_41 ↔ b > 0`.
-/

open scoped Matrix
open EverythingIsALie.Gauge.CertifiedReductive
open EverythingIsALie.Foundations

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.Parameters
/-! ## 1. Electroweak SSB, Goldstone Theorem, Custodial `ρ`, and CCB Obstructions -/

section ElectroweakSSBAndCCB
noncomputable section

/-- Explicit `4 × 4` `SU(2)_L × U(1)_Y` gauge-boson mass-squared matrix in the
`(W¹_μ, W²_μ, W³_μ, B_μ)` basis for neutral VEVs `(v_H, v_T, v_ξ)` of a doublet `(1/2, 1/2)`,
complex triplet `(1, 1)`, and real triplet `(1, 0)`. -/
def ewGaugeMassSq (g gp vH vT vξ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let mW2 := g ^ 2 * (vH ^ 2 + 2 * vT ^ 2 + 4 * vξ ^ 2) / 4
  let zCoeff := (vH ^ 2 + 4 * vT ^ 2) / 4
  !![mW2, 0, 0, 0;
     0, mW2, 0, 0;
     0, 0, g ^ 2 * zCoeff, -g * gp * zCoeff;
     0, 0, -g * gp * zCoeff, gp ^ 2 * zCoeff]

/-- Unnormalized photon `(0, 0, g', g)` and `Z`-boson `(0, 0, g, -g')` eigenvectors. -/
def ewPhotonVec (g gp : ℝ) : Fin 4 → ℝ := ![0, 0, gp, g]
def ewZVec (g gp : ℝ) : Fin 4 → ℝ := ![0, 0, g, -gp]
/-- Tree-level `W`, `Z` mass-squared eigenvalues and weak mixing cosine `cos²θ_W`. -/
def ewWMassSq (g vH vT vξ : ℝ) : ℝ := g ^ 2 * (vH ^ 2 + 2 * vT ^ 2 + 4 * vξ ^ 2) / 4
def ewZMassSq (g gp vH vT : ℝ) : ℝ := (g ^ 2 + gp ^ 2) * (vH ^ 2 + 4 * vT ^ 2) / 4
def ewCosSqThetaW (g gp : ℝ) : ℝ := g ^ 2 / (g ^ 2 + gp ^ 2)

/-- Exact symmetry and eigenmodes of `ewGaugeMassSq`: `W¹, W²` have eigenvalue `m_W²`,
`Z` has eigenvalue `m_Z²`, and the photon `v_γ` is an exact zero mode. -/
theorem ewGaugeMassSq_eigenmodes (g gp vH vT vξ : ℝ) :
    let M := ewGaugeMassSq g gp vH vT vξ
    Mᵀ = M ∧
    M *ᵥ ![1, 0, 0, 0] = ewWMassSq g vH vT vξ • ![1, 0, 0, 0] ∧
    M *ᵥ ![0, 1, 0, 0] = ewWMassSq g vH vT vξ • ![0, 1, 0, 0] ∧
    M *ᵥ ewZVec g gp = ewZMassSq g gp vH vT • ewZVec g gp ∧
    M *ᵥ ewPhotonVec g gp = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ewGaugeMassSq]
  · ext i; fin_cases i <;> simp [ewGaugeMassSq, ewWMassSq, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ext i; fin_cases i <;> simp [ewGaugeMassSq, ewWMassSq, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ext i; fin_cases i <;>
      simp [ewGaugeMassSq, ewZVec, ewZMassSq, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  · ext i; fin_cases i <;>
      simp [ewGaugeMassSq, ewPhotonVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- **Electroweak Goldstone Theorem (`dim G - dim H = 4 - 1 = 3`):** whenever `g ≠ 0`, `g' ≠ 0`,
and `v_H² + 4 v_T² > 0`, the kernel of `M²_EW` is the 1-dimensional photon line `ℝ · v_γ`
(`dim H = 1`) and its range has dimension `3` (the 3 eaten Goldstone modes `W±, Z`). -/
theorem ewGaugeMassSq_goldstone_count {g gp vH vT vξ : ℝ}
    (hg : g ≠ 0) (hvev : 0 < vH ^ 2 + 4 * vT ^ 2) :
    let T := Matrix.mulVecLin (ewGaugeMassSq g gp vH vT vξ)
    LinearMap.ker T = Submodule.span ℝ {ewPhotonVec g gp} ∧
    Module.finrank ℝ (LinearMap.ker T) = 1 ∧
    Module.finrank ℝ (LinearMap.range T) = 3 := by
  intro T
  have hmWpos : 0 < ewWMassSq g vH vT vξ := by
    unfold ewWMassSq
    have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hg
    have hv : 0 < vH ^ 2 + 2 * vT ^ 2 + 4 * vξ ^ 2 := by
      nlinarith [sq_nonneg vH, sq_nonneg vT, sq_nonneg vξ]
    positivity
  have hZpos : 0 < (vH ^ 2 + 4 * vT ^ 2) / 4 := by linarith
  have hker : LinearMap.ker T = Submodule.span ℝ {ewPhotonVec g gp} := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hx
      have h0 : ewWMassSq g vH vT vξ * x 0 = 0 := by
        simpa [T, ewGaugeMassSq, ewWMassSq, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hx 0
      have h1 : ewWMassSq g vH vT vξ * x 1 = 0 := by
        simpa [T, ewGaugeMassSq, ewWMassSq, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hx 1
      have h2 : g ^ 2 * ((vH ^ 2 + 4 * vT ^ 2) / 4) * x 2 +
          -(g * gp * ((vH ^ 2 + 4 * vT ^ 2) / 4)) * x 3 = 0 := by
        simpa [T, ewGaugeMassSq, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hx 2
      have hx0 : x 0 = 0 := (mul_eq_zero.mp h0).resolve_left hmWpos.ne'
      have hx1 : x 1 = 0 := (mul_eq_zero.mp h1).resolve_left hmWpos.ne'
      have h2' : g * ((vH ^ 2 + 4 * vT ^ 2) / 4) * (g * x 2 - gp * x 3) = 0 := by linarith
      have hrel : g * x 2 - gp * x 3 = 0 :=
        (mul_eq_zero.mp h2').resolve_left (mul_ne_zero hg hZpos.ne')
      refine ⟨x 3 / g, ?_⟩
      ext i; fin_cases i
      · simp [ewPhotonVec, hx0]
      · simp [ewPhotonVec, hx1]
      · change (x 3 / g) * gp = x 2; field_simp [hg]; linarith
      · change (x 3 / g) * g = x 3; field_simp [hg]
    · rintro ⟨t, rfl⟩
      show ewGaugeMassSq g gp vH vT vξ *ᵥ (t • ewPhotonVec g gp) = 0
      rw [Matrix.mulVec_smul, (ewGaugeMassSq_eigenmodes g gp vH vT vξ).2.2.2.2, smul_zero]
  have hne : ewPhotonVec g gp ≠ 0 := fun h => hg (by simpa [ewPhotonVec] using congrFun h 3)
  have hfinKer : Module.finrank ℝ (LinearMap.ker T) = 1 := by
    rw [hker, finrank_span_singleton hne]
  have hRN := LinearMap.finrank_range_add_finrank_ker T
  rw [Module.finrank_fin_fun, hfinKer] at hRN
  exact ⟨hker, hfinKer, by omega⟩

/-- **Arbitrary Multi-Doublet Custodial Theorem (`ρ_tree = 1`):** for any finite collection of
`I = 1/2, |Y| = 1/2` Higgs doublets with at least one nonzero VEV, `m_W² / (m_Z² cos²θ_W) = 1`. -/
theorem multiDoublet_custodial_rho_eq_one (ds : List ComplexScalarRep)
    (hD : ∀ c ∈ ds, c.twoI = 1 ∧ c.twoY.natAbs = 1) :
    wMassCoeff ds [] = zCosSqMassCoeff ds ∧
    (∀ g gp : ℝ, g ≠ 0 → 0 < zCosSqMassCoeff ds →
      let mW2 := g ^ 2 * wMassCoeff ds []
      let mZ2 := (g ^ 2 + gp ^ 2) * zCosSqMassCoeff ds
      mW2 / (mZ2 * ewCosSqThetaW g gp) = 1 ∧ veltmanRho ds [] = 1) := by
  have heq : wMassCoeff ds [] = zCosSqMassCoeff ds := by
    simp only [wMassCoeff, zCosSqMassCoeff, List.map_nil, List.sum_nil, add_zero]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨hI, hY⟩ := hD c hc
    have hYsq : (c.twoY : ℝ) ^ 2 = 1 := by
      have hZ : c.twoY ^ 2 = 1 := by rw [← Int.natAbs_sq, hY]; rfl
      exact_mod_cast hZ
    simp only [complexWCoeff, complexZCoeff, ComplexScalarRep.isospin, ComplexScalarRep.hypercharge, hI]
    nlinarith [hYsq]
  refine ⟨heq, fun g gp hg hz => ?_⟩
  have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
  have hsum : g ^ 2 + gp ^ 2 ≠ 0 := by nlinarith [sq_pos_of_ne_zero hg, sq_nonneg gp]
  refine ⟨?_, by rw [veltmanRho, heq, div_self hz.ne']⟩
  dsimp only [ewCosSqThetaW]; rw [heq]
  have hden : (g ^ 2 + gp ^ 2) * zCosSqMassCoeff ds * (g ^ 2 / (g ^ 2 + gp ^ 2)) =
      g ^ 2 * zCosSqMassCoeff ds := by field_simp [hsum]
  rw [hden, div_self (mul_ne_zero hg2 hz.ne')]

/-- **Exact Non-Custodial Triplet Shifts from `M²_EW`:** adding a `Y = 1` complex triplet shifts
`ρ_tree = (v_H² + 2 v_T²) / (v_H² + 4 v_T²) < 1`, while adding a `Y = 0` real triplet shifts
`ρ_tree = (v_H² + 4 v_ξ²) / v_H² > 1`. -/
theorem ewGaugeMassSq_noncustodial_triplet_shifts {g gp vH vT vξ : ℝ}
    (hg : g ≠ 0) (hvH : vH ≠ 0) :
    let rho := fun vH' vT' vξ' =>
      ewWMassSq g vH' vT' vξ' / (ewZMassSq g gp vH' vT' * ewCosSqThetaW g gp)
    rho vH 0 0 = 1 ∧
    (vT ≠ 0 → rho vH vT 0 = (vH ^ 2 + 2 * vT ^ 2) / (vH ^ 2 + 4 * vT ^ 2) ∧ rho vH vT 0 < 1) ∧
    (vξ ≠ 0 → rho vH 0 vξ = (vH ^ 2 + 4 * vξ ^ 2) / vH ^ 2 ∧ 1 < rho vH 0 vξ) := by
  intro rho
  have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
  have hsum : g ^ 2 + gp ^ 2 ≠ 0 := by nlinarith [sq_pos_of_ne_zero hg, sq_nonneg gp]
  have hsim : ∀ a b c : ℝ, a ^ 2 + 4 * b ^ 2 ≠ 0 →
      rho a b c = (a ^ 2 + 2 * b ^ 2 + 4 * c ^ 2) / (a ^ 2 + 4 * b ^ 2) := fun a b c hden => by
    dsimp only [rho, ewWMassSq, ewZMassSq, ewCosSqThetaW]
    field_simp [hg2, hsum, hden]
  have hvH2 : 0 < vH ^ 2 := sq_pos_of_ne_zero hvH
  have hvH0 : vH ^ 2 + 4 * (0 : ℝ) ^ 2 ≠ 0 := by simpa using hvH2.ne'
  refine ⟨?_, fun hvT => ?_, fun hvξ => ?_⟩
  · rw [hsim vH 0 0 hvH0]; field_simp [hvH2.ne']; ring
  · have hden : 0 < vH ^ 2 + 4 * vT ^ 2 := by positivity
    have heq : rho vH vT 0 = (vH ^ 2 + 2 * vT ^ 2) / (vH ^ 2 + 4 * vT ^ 2) := by
      rw [hsim vH vT 0 hden.ne']; ring
    exact ⟨heq, by rw [heq, div_lt_one hden]; nlinarith [sq_pos_of_ne_zero hvT]⟩
  · have heq : rho vH 0 vξ = (vH ^ 2 + 4 * vξ ^ 2) / vH ^ 2 := by
      rw [hsim vH 0 vξ hvH0]; ring
    exact ⟨heq, by rw [heq, one_lt_div hvH2]; nlinarith [sq_pos_of_ne_zero hvξ]⟩

/-- Rank-1 `2 × 2` outer product `u uᵀ`. -/
def rankOne2 (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => u i * u j

/-- Neutral `(W³, B)` gauge-boson mass-squared matrix generated by scalar VEV components
`(T₃, Y, v) ∈ cs`. -/
def neutralSectorMassSq (g gp : ℝ) (cs : List (ℝ × ℝ × ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (cs.map fun c => (c.2.2 ^ 2) • rankOne2 ![g * c.1, gp * c.2.1]).sum

private lemma list_sum_eq_zero_of_nonneg {l : List ℝ} (hnn : ∀ x ∈ l, 0 ≤ x) (h0 : l.sum = 0) :
    ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    simp only [List.sum_cons] at h0
    have ha : 0 ≤ a := hnn a List.mem_cons_self
    have hrest : 0 ≤ rest.sum := List.sum_nonneg fun x hx => hnn x (List.mem_cons_of_mem a hx)
    have ha0 : a = 0 := by linarith
    have hr0 : rest.sum = 0 := by linarith
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxm
    · exact ha0
    · exact ih (fun y hy => hnn y (List.mem_cons_of_mem a hy)) hr0 x hxm

private lemma neutralSectorMassSq_quadForm (g gp : ℝ) (cs : List (ℝ × ℝ × ℝ)) (w : Fin 2 → ℝ) :
    w ⬝ᵥ (neutralSectorMassSq g gp cs *ᵥ w) =
      (cs.map fun c => c.2.2 ^ 2 * (g * c.1 * w 0 + gp * c.2.1 * w 1) ^ 2).sum := by
  induction cs with
  | nil => simp [neutralSectorMassSq]
  | cons c rest ih =>
    simp only [neutralSectorMassSq, List.map_cons, List.sum_cons, Matrix.add_mulVec,
      dotProduct_add] at ih ⊢
    rw [ih]; congr 1
    simp [rankOne2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma neutralSectorMassSq_mulVec_photon_eq_zero (g gp : ℝ) (cs : List (ℝ × ℝ × ℝ))
    (hall : ∀ c ∈ cs, c.2.2 = 0 ∨ c.1 + c.2.1 = 0) :
    neutralSectorMassSq g gp cs *ᵥ ![gp, g] = 0 := by
  induction cs with
  | nil => simp [neutralSectorMassSq]
  | cons c rest ih =>
    have hsplit : neutralSectorMassSq g gp (c :: rest) *ᵥ ![gp, g] =
        ((c.2.2 ^ 2) • rankOne2 ![g * c.1, gp * c.2.1]) *ᵥ ![gp, g] +
        neutralSectorMassSq g gp rest *ᵥ ![gp, g] := by
      simp [neutralSectorMassSq, Matrix.add_mulVec]
    rw [hsplit, ih (fun d hd => hall d (List.mem_cons_of_mem c hd)), add_zero]
    rcases hall c List.mem_cons_self with hv | hq
    · simp [hv]
    · ext i; fin_cases i
      · simp [rankOne2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination c.2.2 ^ 2 * g ^ 2 * gp * c.1 * hq
      · simp [rankOne2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination c.2.2 ^ 2 * g * gp ^ 2 * c.2.1 * hq

/-- **Exact Unbroken Photon Zero-Mode Criterion:** for `g, g' ≠ 0`, `v_γ = (g', g)` is a zero mode
of `neutralSectorMassSq g gp cs` iff electric charge `Q_em = T₃ + Y` annihilates every nonzero VEV. -/
theorem neutralSectorMassSq_photon_zero_iff {g gp : ℝ} (hg : g ≠ 0) (hgp : gp ≠ 0)
    (cs : List (ℝ × ℝ × ℝ)) :
    let vγ : Fin 2 → ℝ := ![gp, g]
    vγ ⬝ᵥ (neutralSectorMassSq g gp cs *ᵥ vγ) =
      (g * gp) ^ 2 * (cs.map fun c => c.2.2 ^ 2 * (c.1 + c.2.1) ^ 2).sum ∧
    (neutralSectorMassSq g gp cs *ᵥ vγ = 0 ↔ ∀ c ∈ cs, c.2.2 = 0 ∨ c.1 + c.2.1 = 0) := by
  intro vγ
  have hqf : vγ ⬝ᵥ (neutralSectorMassSq g gp cs *ᵥ vγ) =
      (g * gp) ^ 2 * (cs.map fun c => c.2.2 ^ 2 * (c.1 + c.2.1) ^ 2).sum := by
    rw [neutralSectorMassSq_quadForm]
    induction cs with
    | nil => simp
    | cons c rest ih =>
      simp only [List.map_cons, List.sum_cons, mul_add] at ih ⊢
      rw [ih]; congr 1; simp [vγ]; ring
  refine ⟨hqf, ⟨fun h0 c hc => ?_, neutralSectorMassSq_mulVec_photon_eq_zero g gp cs⟩⟩
  have hdot : vγ ⬝ᵥ (neutralSectorMassSq g gp cs *ᵥ vγ) = 0 := by rw [h0, dotProduct_zero]
  rw [hqf] at hdot
  have hsum0 : (cs.map fun c => c.2.2 ^ 2 * (c.1 + c.2.1) ^ 2).sum = 0 :=
    (mul_eq_zero.mp hdot).resolve_left (pow_ne_zero 2 (mul_ne_zero hg hgp))
  have hmem : c.2.2 ^ 2 * (c.1 + c.2.1) ^ 2 = 0 :=
    list_sum_eq_zero_of_nonneg (fun x hx => by rcases List.mem_map.mp hx with ⟨d, _, rfl⟩; positivity)
      hsum0 _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  rcases mul_eq_zero.mp hmem with hv | hq
  · exact Or.inl (sq_eq_zero_iff.mp hv)
  · exact Or.inr (sq_eq_zero_iff.mp hq)

/-- **Charge-Breaking Obstruction:**
1. Any nonzero VEV in a charged component (`Q = T₃ + Y ≠ 0`, e.g., a doubly-charged `Y = 2` scalar)
   generates a strictly positive photon mass-squared `m_γ² > 0`.
2. A doublet with both neutral VEV `v₀ ≠ 0` (`T₃ = -1/2, Y = 1/2`) and upper charged VEV `v₊ ≠ 0`
   (`T₃ = 1/2, Y = 1/2`) gives `det M²_neutral = (g g' v₀ v₊ / 2)² > 0`, breaking `U(1)_em` completely. -/
theorem charge_breaking_obstruction {g gp : ℝ} (hg : g ≠ 0) (hgp : gp ≠ 0) :
    (∀ (T3 Y v : ℝ), v ≠ 0 → T3 + Y ≠ 0 →
      0 < (![gp, g] ⬝ᵥ (neutralSectorMassSq g gp [(T3, Y, v)] *ᵥ ![gp, g])) / (g ^ 2 + gp ^ 2)) ∧
    (∀ v : ℝ, v ≠ 0 →
      (![gp, g] ⬝ᵥ (neutralSectorMassSq g gp [(0, 2, v)] *ᵥ ![gp, g])) / (g ^ 2 + gp ^ 2) =
        4 * (g * gp * v) ^ 2 / (g ^ 2 + gp ^ 2) ∧
      0 < (![gp, g] ⬝ᵥ (neutralSectorMassSq g gp [(0, 2, v)] *ᵥ ![gp, g])) / (g ^ 2 + gp ^ 2)) ∧
    (∀ v0 vp : ℝ, v0 ≠ 0 → vp ≠ 0 →
      let M := neutralSectorMassSq g gp [(-1 / 2, 1 / 2, v0), (1 / 2, 1 / 2, vp)]
      M.det = (g * gp * v0 * vp / 2) ^ 2 ∧ 0 < M.det ∧
      LinearMap.ker (Matrix.mulVecLin M) = ⊥) := by
  have hden : 0 < g ^ 2 + gp ^ 2 := by positivity
  refine ⟨fun T3 Y v hv hQ => ?_, fun v hv => ?_, fun v0 vp hv0 hvp => ?_⟩
  · rw [(neutralSectorMassSq_photon_zero_iff hg hgp [(T3, Y, v)]).1]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact div_pos (mul_pos (sq_pos_of_ne_zero (mul_ne_zero hg hgp))
      (mul_pos (sq_pos_of_ne_zero hv) (sq_pos_of_ne_zero hQ))) hden
  · rw [(neutralSectorMassSq_photon_zero_iff hg hgp [(0, 2, v)]).1]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have heq : (g * gp) ^ 2 * (v ^ 2 * (0 + 2) ^ 2) / (g ^ 2 + gp ^ 2) =
        4 * (g * gp * v) ^ 2 / (g ^ 2 + gp ^ 2) := by ring
    exact ⟨heq, by rw [heq]; exact div_pos (by nlinarith [sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hg hgp) hv)]) hden⟩
  · intro M
    have hdet : M.det = (g * gp * v0 * vp / 2) ^ 2 := by
      simp [M, neutralSectorMassSq, rankOne2, Matrix.det_fin_two]; ring
    have hne : g * gp * v0 * vp / 2 ≠ 0 := by
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hg hgp) hv0) hvp) two_ne_zero
    have hpos : 0 < M.det := by rw [hdet]; exact sq_pos_of_ne_zero hne
    refine ⟨hdet, hpos, (Submodule.eq_bot_iff _).mpr fun x hx => ?_⟩
    have hunit : IsUnit M.det := hpos.ne'.isUnit
    have hinv := congrArg (M⁻¹ *ᵥ ·) (show M *ᵥ x = 0 from hx)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact hinv

/-- Explicit traceless Hermitian `𝔰𝔲(3)` generators (`λ₃`, `√3 λ₈`, `λ₁`, `λ₄`). -/
def su3H1 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, -1, 0]
def su3H2 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, -2]
def su3E01 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
def su3E02 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]

private lemma complex_mul_zero_cancel {c z : ℂ} (hc : c ≠ 0) (h : c * z = 0) : z = 0 :=
  (mul_eq_zero.mp h).resolve_left hc

/-- **Color-Breaking Obstruction (`SU(3)_c`):** every nonzero VEV in `3`, `3̄`, `6` (symmetric
`3 × 3`), or `8` (traceless `3 × 3`) fails to be annihilated by the explicit traceless Hermitian
`𝔰𝔲(3)` generators (giving strictly massive gluons), matching the positive Casimirs
`C₂(3) = C₂(3̄) = 4/3, C₂(6) = 10/3, C₂(8) = 3`. -/
theorem su3_color_breaking_obstruction :
    (su3H1.trace = 0 ∧ su3H2.trace = 0 ∧ su3E01.trace = 0 ∧ su3E02.trace = 0) ∧
    (∀ v : Fin 3 → ℂ, v ≠ 0 → su3H1 *ᵥ v ≠ 0 ∨ su3H2 *ᵥ v ≠ 0) ∧
    (∀ v : Fin 3 → ℂ, v ≠ 0 → (-su3H1ᵀ) *ᵥ v ≠ 0 ∨ (-su3H2ᵀ) *ᵥ v ≠ 0) ∧
    (∀ S : Matrix (Fin 3) (Fin 3) ℂ, Sᵀ = S → S ≠ 0 →
      su3H1 * S + S * su3H1ᵀ ≠ 0 ∨ su3H2 * S + S * su3H2ᵀ ≠ 0) ∧
    (∀ Φ : Matrix (Fin 3) (Fin 3) ℂ, Φ.trace = 0 → Φ ≠ 0 →
      su3H1 * Φ - Φ * su3H1 ≠ 0 ∨ su3H2 * Φ - Φ * su3H2 ≠ 0 ∨
      su3E01 * Φ - Φ * su3E01 ≠ 0 ∨ su3E02 * Φ - Φ * su3E02 ≠ 0) ∧
    (8 * repDynkinIndex (.su 3) hwTrivial / repDim (.su 3) hwTrivial = 0 ∧
     8 * repDynkinIndex (.su 3) hwSUFund / repDim (.su 3) hwSUFund = 4 / 3 ∧
     8 * repDynkinIndex (.su 3) (hwSUAntifund 3) / repDim (.su 3) (hwSUAntifund 3) = 4 / 3 ∧
     8 * repDynkinIndex (.su 3) hwSUSym2 / repDim (.su 3) hwSUSym2 = 10 / 3 ∧
     8 * repDynkinIndex (.su 3) (hwSUAdjoint 3) / repDim (.su 3) (hwSUAdjoint 3) = 3) := by
  refine ⟨⟨by simp [su3H1, Matrix.trace, Fin.sum_univ_three],
           by simp [su3H2, Matrix.trace, Fin.sum_univ_three]; norm_num,
           by simp [su3E01, Matrix.trace, Fin.sum_univ_three],
           by simp [su3E02, Matrix.trace, Fin.sum_univ_three]⟩,
    ?_, ?_, ?_, ?_, by decide +kernel⟩
  · intro v hv; by_contra h; push Not at h; apply hv; ext i
    have h0 := congrFun h.1 0; have h1 := congrFun h.1 1; have h2 := congrFun h.2 2
    simp [su3H1, su3H2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
    fin_cases i <;> [exact h0; exact h1; exact h2]
  · intro v hv; by_contra h; push Not at h; apply hv; ext i
    have h0 := congrFun h.1 0; have h1 := congrFun h.1 1; have h2 := congrFun h.2 2
    simp [su3H1, su3H2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
    fin_cases i <;> [exact h0; exact h1; exact h2]
  · intro S _ hS; by_contra h; push Not at h; apply hS; ext i j
    have hij1 := congrFun (congrFun h.1 i) j; have hij2 := congrFun (congrFun h.2 i) j
    fin_cases i <;> fin_cases j <;>
      simp [su3H1, su3H2, Matrix.mul_apply, Fin.sum_univ_three] at hij1 hij2 ⊢ <;>
      first | exact hij1 | exact hij2 |
        exact complex_mul_zero_cancel (c := -4) (by norm_num) (by linear_combination hij2)
  · intro Φ htr hΦ; by_contra h; push Not at h; rcases h with ⟨h1, h2, he1, he2⟩
    have hoff : ∀ i j : Fin 3, i ≠ j → Φ i j = 0 := fun i j hij => by
      have c1 := congrFun (congrFun h1 i) j; have c2 := congrFun (congrFun h2 i) j
      fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
      all_goals
        simp [su3H1, su3H2, Matrix.mul_apply, Fin.sum_univ_three] at c1 c2 ⊢
      · exact c1
      · exact complex_mul_zero_cancel (c := 3) (by norm_num) (by linear_combination c2)
      · exact complex_mul_zero_cancel (c := -2) (by norm_num) (by linear_combination c1)
      · exact complex_mul_zero_cancel (c := 3) (by norm_num) (by linear_combination c2)
      · exact complex_mul_zero_cancel (c := -3) (by norm_num) (by linear_combination c2)
      · exact complex_mul_zero_cancel (c := -3) (by norm_num) (by linear_combination c2)
    have d01 : Φ 1 1 = Φ 0 0 := by
      have c := congrFun (congrFun he1 0) 1
      simp [su3E01, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at c
      exact sub_eq_zero.mp c
    have d02 : Φ 2 2 = Φ 0 0 := by
      have c := congrFun (congrFun he2 0) 2
      simp [su3E02, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at c
      exact sub_eq_zero.mp c
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, d01, d02] at htr
    have d0 : Φ 0 0 = 0 := complex_mul_zero_cancel (c := 3) (by norm_num) (by linear_combination htr)
    apply hΦ; ext i j; by_cases hij : i = j
    · subst hij; fin_cases i <;> simp [d01, d02, d0]
    · exact hoff i j hij

end
end ElectroweakSSBAndCCB

/-! ## 2. Tree-Level Potential Stability and `SU(5)` `24_H` Minimization (Li 1974) -/

section StabilityAndGUTMinimization
noncomputable section

/-- Tree-level SM Higgs potential `V(r) = μ² r² + λ r⁴` (`r = |H|`). -/
def smHiggsPot (μSq lam r : ℝ) : ℝ := μSq * r ^ 2 + lam * r ^ 4

/-- Exact boundedness-below criterion for `V(r) = μ² r² + λ r⁴` on all `r ∈ ℝ`. -/
theorem smHiggsPot_boundedBelow_iff (μSq lam : ℝ) :
    BddBelow (Set.range (smHiggsPot μSq lam)) ↔ 0 < lam ∨ (lam = 0 ∧ 0 ≤ μSq) := by
  constructor
  · rintro ⟨B, hB⟩
    by_cases hlam : 0 < lam
    · exact Or.inl hlam
    · push Not at hlam
      rcases lt_or_eq_of_le hlam with hneg | rfl
      · exfalso
        have hnlam : 0 < -lam := by linarith
        let R := max 1 (Real.sqrt ((|B| + |μSq| + 1) / (-lam)))
        have hR1 : 1 ≤ R := le_max_left _ _
        have hRsq : (|B| + |μSq| + 1) / (-lam) ≤ R ^ 2 := by
          have hnn : 0 ≤ (|B| + |μSq| + 1) / (-lam) := div_nonneg (by positivity) hnlam.le
          calc (|B| + |μSq| + 1) / (-lam) = Real.sqrt ((|B| + |μSq| + 1) / (-lam)) ^ 2 := (Real.sq_sqrt hnn).symm
            _ ≤ R ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg ((|B| + |μSq| + 1) / (-lam))]) (le_max_right _ _)
        have hmul : |B| + |μSq| + 1 ≤ R ^ 2 * (-lam) := (div_le_iff₀ hnlam).mp hRsq
        have hR1sq : 1 ≤ R ^ 2 := by nlinarith
        have hR4 : R ^ 2 ≤ R ^ 4 := by nlinarith
        have hbound : B ≤ smHiggsPot μSq lam R := hB ⟨R, rfl⟩
        have hle1 : μSq * R ^ 2 ≤ |μSq| * R ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self μSq) (sq_nonneg R)
        have hle2 : -|B| ≤ B := neg_abs_le B
        unfold smHiggsPot at hbound
        nlinarith [sq_nonneg R, abs_nonneg B, abs_nonneg μSq]
      · refine Or.inr ⟨rfl, ?_⟩
        by_contra hμ; push Not at hμ
        let R := Real.sqrt ((|B| + 1) / (-μSq))
        have hRsq : R ^ 2 = (|B| + 1) / (-μSq) := Real.sq_sqrt (div_nonneg (by positivity) (by linarith))
        have hbound : B ≤ smHiggsPot μSq 0 R := hB ⟨R, rfl⟩
        simp only [smHiggsPot, zero_mul, add_zero, hRsq] at hbound
        have hval : μSq * ((|B| + 1) / (-μSq)) = -(|B| + 1) := by field_simp [hμ.ne]
        rw [hval] at hbound; linarith [neg_abs_le B]
  · rintro (hpos | ⟨rfl, hμ⟩)
    · refine ⟨-(μSq ^ 2) / (4 * lam), ?_⟩
      rintro _ ⟨r, rfl⟩
      have hsq : smHiggsPot μSq lam r - (-(μSq ^ 2) / (4 * lam)) =
          lam * (r ^ 2 + μSq / (2 * lam)) ^ 2 := by unfold smHiggsPot; field_simp [hpos.ne']; ring
      linarith [mul_nonneg hpos.le (sq_nonneg (r ^ 2 + μSq / (2 * lam)))]
    · refine ⟨0, ?_⟩
      rintro _ ⟨r, rfl⟩; simp only [smHiggsPot, zero_mul, add_zero]; exact mul_nonneg hμ (sq_nonneg r)

/-- **EWSB SM Higgs Stability & Global Minimum:** in the symmetry-breaking regime `μ² < 0`,
`V(r) = μ² r² + λ r⁴` is bounded below iff `λ > 0`, with exact minimum `-μ⁴ / (4 λ)` at
`r = √(-μ² / (2 λ))`. -/
theorem smHiggsPot_ewsb_boundedBelow_iff {μSq : ℝ} (hμ : μSq < 0) (lam : ℝ) :
    (BddBelow (Set.range (smHiggsPot μSq lam)) ↔ 0 < lam) ∧
    (0 < lam → (∀ r : ℝ, -(μSq ^ 2) / (4 * lam) ≤ smHiggsPot μSq lam r) ∧
      smHiggsPot μSq lam (Real.sqrt (-μSq / (2 * lam))) = -(μSq ^ 2) / (4 * lam)) := by
  constructor
  · rw [smHiggsPot_boundedBelow_iff]
    exact ⟨fun h => h.elim id (fun ⟨_, hge⟩ => by linarith), Or.inl⟩
  · intro hpos; constructor
    · intro r
      have hsq : smHiggsPot μSq lam r - (-(μSq ^ 2) / (4 * lam)) =
          lam * (r ^ 2 + μSq / (2 * lam)) ^ 2 := by unfold smHiggsPot; field_simp [hpos.ne']; ring
      linarith [mul_nonneg hpos.le (sq_nonneg (r ^ 2 + μSq / (2 * lam)))]
    · have hnn : 0 ≤ -μSq / (2 * lam) := div_nonneg (by linarith) (by positivity)
      have hsq : Real.sqrt (-μSq / (2 * lam)) ^ 2 = -μSq / (2 * lam) := Real.sq_sqrt hnn
      unfold smHiggsPot
      rw [show Real.sqrt (-μSq / (2 * lam)) ^ 4 = (Real.sqrt (-μSq / (2 * lam)) ^ 2) ^ 2 by ring, hsq]
      field_simp [hpos.ne']; ring

/-- **Exact 2HDM Tree-Level Copositivity Criterion:** the quartic form `λ₁ x² + λ₂ y² + 2 λ₃ x y`
is strictly positive on `(ℝ≥0)² \ {(0, 0)}` iff `λ₁ > 0 ∧ λ₂ > 0 ∧ λ₃ + √(λ₁ λ₂) > 0`. -/
theorem twoHDM_copositivity_iff (lam1 lam2 lam3 : ℝ) :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x ≠ 0 ∨ y ≠ 0) →
      0 < lam1 * x ^ 2 + lam2 * y ^ 2 + 2 * lam3 * x * y) ↔
    (0 < lam1 ∧ 0 < lam2 ∧ 0 < lam3 + Real.sqrt (lam1 * lam2)) := by
  constructor
  · intro hpos
    have h1 : 0 < lam1 := by simpa using hpos 1 0 zero_le_one le_rfl (Or.inl one_ne_zero)
    have h2 : 0 < lam2 := by simpa using hpos 0 1 le_rfl zero_le_one (Or.inr one_ne_zero)
    have hs1 : 0 < Real.sqrt lam1 := Real.sqrt_pos.mpr h1
    have hs2 : 0 < Real.sqrt lam2 := Real.sqrt_pos.mpr h2
    have htest := hpos (Real.sqrt lam2) (Real.sqrt lam1) hs2.le hs1.le (Or.inl hs2.ne')
    rw [Real.sq_sqrt h2.le, Real.sq_sqrt h1.le, mul_assoc (2 * lam3),
      ← Real.sqrt_mul h2.le, mul_comm lam2 lam1] at htest
    have hfac : lam1 * lam2 + lam1 * lam2 + 2 * lam3 * Real.sqrt (lam1 * lam2) =
        2 * Real.sqrt (lam1 * lam2) * (lam3 + Real.sqrt (lam1 * lam2)) := by
      have hsq : Real.sqrt (lam1 * lam2) * Real.sqrt (lam1 * lam2) = lam1 * lam2 :=
        Real.mul_self_sqrt (mul_pos h1 h2).le
      linarith
    rw [hfac] at htest
    exact ⟨h1, h2, (mul_pos_iff_of_pos_left (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos h1 h2)))).mp htest⟩
  · rintro ⟨h1, h2, h3⟩ x y hx hy hne
    have hident : lam1 * x ^ 2 + lam2 * y ^ 2 + 2 * lam3 * x * y =
        (Real.sqrt lam1 * x - Real.sqrt lam2 * y) ^ 2 +
        2 * (lam3 + Real.sqrt (lam1 * lam2)) * x * y := by
      have hsq1 : Real.sqrt lam1 ^ 2 = lam1 := Real.sq_sqrt h1.le
      have hsq2 : Real.sqrt lam2 ^ 2 = lam2 := Real.sq_sqrt h2.le
      have hmul : Real.sqrt lam1 * Real.sqrt lam2 = Real.sqrt (lam1 * lam2) :=
        (Real.sqrt_mul h1.le lam2).symm
      linear_combination -x ^ 2 * hsq1 - y ^ 2 * hsq2 + 2 * x * y * hmul
    by_cases hx0 : x = 0
    · subst hx0; have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm (hne.resolve_left (not_not.mpr rfl)))
      nlinarith [sq_pos_of_pos hypos]
    · by_cases hy0 : y = 0
      · subst hy0; have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        nlinarith [sq_pos_of_pos hxpos]
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
        rw [hident]
        nlinarith [sq_nonneg (Real.sqrt lam1 * x - Real.sqrt lam2 * y), mul_pos hxpos hypos]

/-- `SU(5)` adjoint `24_H` scalar potential `V(S) = -(μ²/2) Tr(S²) + (a/4)(Tr S²)² + (b/2) Tr(S⁴)` (Li 1974),
with traceless breaking directions `SU(3)×SU(2)×U(1)` and `SU(4)×U(1)` and their minimum energies. -/
def su5AdjointPot (μSq a b : ℝ) (S : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  -(μSq / 2) * (S * S).trace + (a / 4) * ((S * S).trace) ^ 2 + (b / 2) * (S * S * S * S).trace
def su5Dir321 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![2, 2, 2, -3, -3]
def su5Dir41 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![1, 1, 1, 1, -4]
def su5MinEnergy321 (μSq a b : ℝ) : ℝ := -(μSq ^ 2) / (4 * (a + 7 * b / 15))
def su5MinEnergy41 (μSq a b : ℝ) : ℝ := -(μSq ^ 2) / (4 * (a + 13 * b / 10))

/-- **Li (1974) `SU(5)` Adjoint `24_H` Minimization Theorem:**
1. Both `su5Dir321` and `su5Dir41` are traceless (`Tr = 0`).
2. Along `v · diag(2, 2, 2, -3, -3)`, the exact global minimum (for `μ² > 0, 15a + 7b > 0`) is
   `V_321 = -μ⁴ / (4 (a + 7b/15))`.
3. Along `v · diag(1, 1, 1, 1, -4)`, the exact global minimum (for `μ² > 0, 10a + 13b > 0`) is
   `V_41 = -μ⁴ / (4 (a + 13b/10))`.
4. **`V_321 < V_41 ↔ b > 0`**, selecting `SU(3) × SU(2) × U(1)` over `SU(4) × U(1)` iff `b > 0`. -/
theorem su5_adjoint_minimization_li1974 {μSq a b : ℝ} (hμ : 0 < μSq)
    (hstab321 : 0 < 15 * a + 7 * b) (hstab41 : 0 < 10 * a + 13 * b) :
    su5Dir321.trace = 0 ∧ su5Dir41.trace = 0 ∧
    (∀ v : ℝ, su5MinEnergy321 μSq a b ≤ su5AdjointPot μSq a b (v • su5Dir321)) ∧
    su5AdjointPot μSq a b (Real.sqrt (μSq / (30 * a + 14 * b)) • su5Dir321) = su5MinEnergy321 μSq a b ∧
    (∀ v : ℝ, su5MinEnergy41 μSq a b ≤ su5AdjointPot μSq a b (v • su5Dir41)) ∧
    su5AdjointPot μSq a b (Real.sqrt (μSq / (20 * a + 26 * b)) • su5Dir41) = su5MinEnergy41 μSq a b ∧
    (su5MinEnergy321 μSq a b < su5MinEnergy41 μSq a b ↔ 0 < b) := by
  set c : ℝ := a + 7 * b / 15
  set d : ℝ := a + 13 * b / 10
  have hc : 0 < c := by dsimp [c]; linarith
  have hd : 0 < d := by dsimp [d]; linarith
  have hval321 : ∀ v : ℝ, su5AdjointPot μSq a b (v • su5Dir321) =
      -15 * μSq * v ^ 2 + 225 * c * v ^ 4 := fun v => by
    simp [su5AdjointPot, su5Dir321, Matrix.trace, Fin.sum_univ_five, c]; ring
  have hval41 : ∀ v : ℝ, su5AdjointPot μSq a b (v • su5Dir41) =
      -10 * μSq * v ^ 2 + 100 * d * v ^ 4 := fun v => by
    simp [su5AdjointPot, su5Dir41, Matrix.trace, Fin.sum_univ_five, d]; ring
  refine ⟨by simp [su5Dir321, Matrix.trace, Fin.sum_univ_five]; norm_num,
    by simp [su5Dir41, Matrix.trace, Fin.sum_univ_five]; norm_num,
    fun v => ?_, ?_, fun v => ?_, ?_, ?_⟩
  · rw [hval321 v]; change -(μSq ^ 2) / (4 * c) ≤ _
    have hsq : -15 * μSq * v ^ 2 + 225 * c * v ^ 4 - -(μSq ^ 2) / (4 * c) =
        c * (15 * v ^ 2 - μSq / (2 * c)) ^ 2 := by field_simp [hc.ne']; ring
    linarith [mul_nonneg hc.le (sq_nonneg (15 * v ^ 2 - μSq / (2 * c)))]
  · rw [hval321]; change _ = -(μSq ^ 2) / (4 * c)
    have h30 : 30 * a + 14 * b = 30 * c := by dsimp [c]; ring
    rw [h30]
    have hsq : Real.sqrt (μSq / (30 * c)) ^ 2 = μSq / (30 * c) :=
      Real.sq_sqrt (div_nonneg hμ.le (by positivity))
    rw [show Real.sqrt (μSq / (30 * c)) ^ 4 = (Real.sqrt (μSq / (30 * c)) ^ 2) ^ 2 by ring, hsq]
    field_simp [hc.ne']; ring
  · rw [hval41 v]; change -(μSq ^ 2) / (4 * d) ≤ _
    have hsq : -10 * μSq * v ^ 2 + 100 * d * v ^ 4 - -(μSq ^ 2) / (4 * d) =
        d * (10 * v ^ 2 - μSq / (2 * d)) ^ 2 := by field_simp [hd.ne']; ring
    linarith [mul_nonneg hd.le (sq_nonneg (10 * v ^ 2 - μSq / (2 * d)))]
  · rw [hval41]; change _ = -(μSq ^ 2) / (4 * d)
    have h20 : 20 * a + 26 * b = 20 * d := by dsimp [d]; ring
    rw [h20]
    have hsq : Real.sqrt (μSq / (20 * d)) ^ 2 = μSq / (20 * d) :=
      Real.sq_sqrt (div_nonneg hμ.le (by positivity))
    rw [show Real.sqrt (μSq / (20 * d)) ^ 4 = (Real.sqrt (μSq / (20 * d)) ^ 2) ^ 2 by ring, hsq]
    field_simp [hd.ne']; ring
  · change -(μSq ^ 2) / (4 * c) < -(μSq ^ 2) / (4 * d) ↔ 0 < b
    have hnum : 0 < μSq ^ 2 := sq_pos_of_pos hμ
    rw [neg_div, neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (by positivity) (by positivity)]
    dsimp [c, d]; constructor <;> intro h <;> nlinarith

end
end StabilityAndGUTMinimization

end EverythingIsALie.Foundations.Translators