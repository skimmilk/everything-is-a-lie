/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeUniqueVacuum

/-!
# Volume-Uniform Exponential Clustering on the 2D Periodic Lattice (`|μ| β² < m_γ²`)

Proves volume-uniform exponential decay of the two-point function on `Lat2D N = Fin N × Fin N`
for every `N ≥ 2`, `κ ≥ 0`, `m_γ > 0`, `|μ| β² < m_γ²`, and CP-symmetric angle `θ ∈ {0, π}`
(explicitly including the Schwinger bosonization point `β = 2√π`):

1. **Exact finite-volume heat-bath stationarity (`integral_latHeatBathOp`):** Fubini coordinate
   splitting on `LatField N` expresses the single-site conditional expectation at site `z` as
   `latHeatBathOp κ m_γ μ β θ z`.
2. **Weighted Lipschitz potential & variance bound (`latCosine_site_sq_le`):** single-site
   convexity and torus translation invariance yield `∫ (φ y)² ∂μ ≤ 1 / (m_γ² - |μ| β²)`.
3. **Volume-uniform exponential clustering (`latCosine_exp_clustering`):** iterating `latHeatBathOp`
   at sites `z ≠ y` maximizing the Lipschitz weight preserves the distance-weighted seminorm
   `Ψ(L) = ∑_w L w * r^{d_{T²_N}(w, y)}` while contracting `∑_{w ≠ y} L w → 0`, yielding
   `|∫ φ x * φ y ∂μ| ≤ (1 / (m_γ² - |μ| β²)) * (4 κ / (4 κ + m_γ² - |μ| β²))^{d_{T²_N}(x, y)}`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. Torus `L¹` Graph Distance and Translation Automorphism -/

/-- Cyclic 1D distance on `Fin N`. -/
def torusDist1D {N : ℕ} (a b : Fin N) : ℕ :=
  min ((a.1 + N - b.1) % N) ((b.1 + N - a.1) % N)

/-- Torus `L¹` graph distance on `Lat2D N = Fin N × Fin N`. -/
def torusDistL1 {N : ℕ} (x y : Lat2D N) : ℕ :=
  torusDist1D x.1 y.1 + torusDist1D x.2 y.2

lemma torusDist1D_self {N : ℕ} (a : Fin N) : torusDist1D a a = 0 := by
  unfold torusDist1D; simp

lemma torusDistL1_self {N : ℕ} (x : Lat2D N) : torusDistL1 x x = 0 := by
  simp [torusDistL1, torusDist1D_self]

lemma torusDist1D_succ_le {N : ℕ} (a b : Fin N) :
    torusDist1D a b ≤ torusDist1D (finSuccMod a) b + 1 := by
  have ha := a.2; have hb := b.2; have hN : 0 < N := by omega
  have hdiff_mod : ∀ u v : Fin N,
      (u.1 + N - v.1) % N = if v.1 ≤ u.1 then u.1 - v.1 else u.1 + N - v.1 := fun u v => by
    have hu := u.2; have hv := v.2; split_ifs with h
    · rw [show u.1 + N - v.1 = (u.1 - v.1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  unfold torusDist1D
  rw [hdiff_mod a b, hdiff_mod b a, hdiff_mod (finSuccMod a) b, hdiff_mod b (finSuccMod a)]
  dsimp only [finSuccMod]
  by_cases ha1 : a.1 + 1 < N
  · simp only [Nat.mod_eq_of_lt ha1]
    split_ifs <;> omega
  · have haN : a.1 + 1 = N := by omega
    simp only [haN, Nat.mod_self]
    split_ifs <;> omega

lemma torusDist1D_pred_le {N : ℕ} (a b : Fin N) :
    torusDist1D a b ≤ torusDist1D (finPredMod a) b + 1 := by
  have ha := a.2; have hb := b.2
  have hsucc : finSuccMod (finPredMod a) = a := by
    apply Fin.ext; dsimp [finSuccMod, finPredMod]
    by_cases h0 : a.1 = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (show N - 1 < N by omega), show N - 1 + 1 = N by omega, Nat.mod_self]
    · rw [show a.1 + N - 1 = (a.1 - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show a.1 - 1 < N by omega), show a.1 - 1 + 1 = a.1 by omega, Nat.mod_eq_of_lt ha]
  have hsym : ∀ u v : Fin N, torusDist1D u v = torusDist1D v u := fun u v => min_comm _ _
  have hshift : ∀ u v : Fin N, torusDist1D (finSuccMod u) (finSuccMod v) = torusDist1D u v := fun u v => by
    have hu := u.2; have hv := v.2
    unfold torusDist1D finSuccMod
    have hdiff : ∀ p q : Fin N, ((p.1 + 1) % N + N - (q.1 + 1) % N) % N = (p.1 + N - q.1) % N := fun p q => by
      have hp := p.2; have hq := q.2
      by_cases hp1 : p.1 + 1 < N <;> by_cases hq1 : q.1 + 1 < N
      · rw [Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hq1]; congr 1; omega
      · have hqN : q.1 + 1 = N := by omega
        rw [Nat.mod_eq_of_lt hp1, hqN, Nat.mod_self, Nat.sub_zero]
        have : p.1 + 1 + N = (p.1 + N - q.1) + N := by omega
        rw [this, Nat.add_mod_right]
      · have hpN : p.1 + 1 = N := by omega
        rw [hpN, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hq1]
        have : p.1 + N - q.1 = (N - (q.1 + 1)) + N := by omega
        rw [this, Nat.add_mod_right]
      · have hpN : p.1 + 1 = N := by omega
        have hqN : q.1 + 1 = N := by omega
        rw [hpN, hqN, Nat.mod_self, show p.1 = q.1 by omega]; simp
    rw [hdiff u v, hdiff v u]
  have h1 := torusDist1D_succ_le b a
  rw [hsym b a, hsym (finSuccMod b) a, ← hsucc, hshift (finPredMod a) b, hsucc] at h1
  exact h1

/-- Translation bijection on `Lat2D N` by offset `a`. -/
def latShiftEquiv {N : ℕ} (hN : 0 < N) (a : Lat2D N) : Lat2D N ≃ Lat2D N where
  toFun := latShiftSite a
  invFun := fun x =>
    (⟨(x.1.1 + N - a.1.1) % N, Nat.mod_lt _ hN⟩, ⟨(x.2.1 + N - a.2.1) % N, Nat.mod_lt _ hN⟩)
  left_inv := fun ⟨x1, x2⟩ => by
    have h1 := x1.2; have h2 := x2.2; have ha1 := a.1.2; have ha2 := a.2.2
    apply Prod.ext <;> apply Fin.ext <;> dsimp [latShiftSite]
    · have : (x1.1 + a.1.1) % N + N - a.1.1 = (x1.1 + a.1.1) % N + (N - a.1.1) := by omega
      rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show x1.1 + a.1.1 + (N - a.1.1) = x1.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
    · have : (x2.1 + a.2.1) % N + N - a.2.1 = (x2.1 + a.2.1) % N + (N - a.2.1) := by omega
      rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show x2.1 + a.2.1 + (N - a.2.1) = x2.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  right_inv := fun ⟨x1, x2⟩ => by
    have h1 := x1.2; have h2 := x2.2; have ha1 := a.1.2; have ha2 := a.2.2
    apply Prod.ext <;> apply Fin.ext <;> dsimp [latShiftSite]
    · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show x1.1 + N - a.1.1 + a.1.1 = x1.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
    · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show x2.1 + N - a.2.1 + a.2.1 = x2.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2]

lemma latCosineMeasure_shift_invariant {N : ℕ} (hN : 0 < N) (a : Lat2D N) (κ m_γ μ β θ : ℝ) :
    (latCosineMeasure N κ m_γ μ β θ).map (fun φ : LatField N => fun x => φ (latShiftEquiv hN a x)) =
      latCosineMeasure N κ m_γ μ β θ := by
  refine latCosineMeasure_map_equiv (latShiftEquiv hN a) κ m_γ μ β θ fun φ => ?_
  unfold latKinAction; congr 1
  refine Fintype.sum_equiv (latShiftEquiv hN a) _ _ fun x => ?_
  have h1 : finSuccMod (latShiftEquiv hN a x).1 = (latShiftEquiv hN a (finSuccMod x.1, x.2)).1 := by
    apply Fin.ext; dsimp [latShiftEquiv, latShiftSite, finSuccMod]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  have h2 : finSuccMod (latShiftEquiv hN a x).2 = (latShiftEquiv hN a (x.1, finSuccMod x.2)).2 := by
    apply Fin.ext; dsimp [latShiftEquiv, latShiftSite, finSuccMod]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  have hp1 : (finSuccMod (latShiftEquiv hN a x).1, (latShiftEquiv hN a x).2) =
      latShiftEquiv hN a (finSuccMod x.1, x.2) := Prod.ext h1 rfl
  have hp2 : ((latShiftEquiv hN a x).1, finSuccMod (latShiftEquiv hN a x).2) =
      latShiftEquiv hN a (x.1, finSuccMod x.2) := Prod.ext rfl h2
  rw [hp1, hp2]

lemma integral_site_sq_eq_of_shift {N : ℕ} (hN : 0 < N) (κ m_γ μ β θ : ℝ) (x y : Lat2D N) :
    ∫ φ : LatField N, (φ x) ^ 2 ∂latCosineMeasure N κ m_γ μ β θ =
      ∫ φ : LatField N, (φ y) ^ 2 ∂latCosineMeasure N κ m_γ μ β θ := by
  let a : Lat2D N := (⟨(x.1.1 + N - y.1.1) % N, Nat.mod_lt _ hN⟩, ⟨(x.2.1 + N - y.2.1) % N, Nat.mod_lt _ hN⟩)
  have hshift_y : latShiftEquiv hN a y = x := by
    have hx1 := x.1.2; have hx2 := x.2.2; have hy1 := y.1.2; have hy2 := y.2.2
    apply Prod.ext <;> apply Fin.ext <;> dsimp [latShiftEquiv, latShiftSite, a]
    · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show y.1.1 + (x.1.1 + N - y.1.1) = x.1.1 + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx1]
    · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show y.2.1 + (x.2.1 + N - y.2.1) = x.2.1 + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx2]
  let E : LatField N ≃ᵐ LatField N := (MeasurableEquiv.piCongrLeft (fun _ : Lat2D N => ℝ) (latShiftEquiv hN a)).symm
  have hmp : MeasurePreserving E (latCosineMeasure N κ m_γ μ β θ) (latCosineMeasure N κ m_γ μ β θ) :=
    ⟨E.measurable, latCosineMeasure_shift_invariant hN a κ m_γ μ β θ⟩
  have h1 := hmp.integral_comp' (f := E) (g := fun φ : LatField N => (φ y) ^ 2)
  simpa [E, MeasurableEquiv.piCongrLeft, hshift_y] using h1

/-! ### 2. Periodic Lattice Heat-Bath Operator and Exact Fubini Stationarity -/

/-- Neighbor field sum `h_z(φ) = κ (φ_E + φ_W + φ_N + φ_S)` at site `z ∈ Lat2D N`. -/
def latNbrField {N : ℕ} (κ : ℝ) (z : Lat2D N) (φ : LatField N) : ℝ :=
  κ * (φ (finSuccMod z.1, z.2) + φ (finPredMod z.1, z.2) + φ (z.1, finSuccMod z.2) + φ (z.1, finPredMod z.2))

/-- Single-site heat-bath conditional expectation operator on `LatField N`. -/
def latHeatBathOp {N : ℕ} (κ m_γ μ β θ : ℝ) (z : Lat2D N) (f : LatField N → ℝ) (φ : LatField N) : ℝ :=
  siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update φ z t)) (latNbrField κ z φ)

/-- Neighbor multiplicity `nbrMult z w ∈ {0, 1, 2}` on `Lat2D N` (handles both `N = 2` and `N ≥ 3`). -/
def latNbrMult {N : ℕ} (z w : Lat2D N) : ℕ :=
  (if w = (finSuccMod z.1, z.2) then 1 else 0) + (if w = (finPredMod z.1, z.2) then 1 else 0) +
  (if w = (z.1, finSuccMod z.2) then 1 else 0) + (if w = (z.1, finPredMod z.2) then 1 else 0)

private lemma finSuccMod_ne_self {N : ℕ} (hN : 2 ≤ N) (a : Fin N) : finSuccMod a ≠ a := fun h => by
  have ha := a.2; have hv := congrArg Fin.val h; dsimp [finSuccMod] at hv
  by_cases hlt : a.1 + 1 < N
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : a.1 + 1 = N := by omega
    rw [this, Nat.mod_self] at hv; omega

private lemma finPredMod_ne_self {N : ℕ} (hN : 2 ≤ N) (a : Fin N) : finPredMod a ≠ a := fun h => by
  have ha := a.2; have hv := congrArg Fin.val h; dsimp [finPredMod] at hv
  by_cases h0 : a.1 = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have : a.1 + N - 1 = (a.1 - 1) + N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma finSuccMod_finPredMod {N : ℕ} (a : Fin N) : finSuccMod (finPredMod a) = a := by
  have ha := a.2; apply Fin.ext; dsimp [finSuccMod, finPredMod]
  by_cases h0 : a.1 = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (show N - 1 < N by omega), show N - 1 + 1 = N by omega, Nat.mod_self]
  · rw [show a.1 + N - 1 = (a.1 - 1) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show a.1 - 1 < N by omega), show a.1 - 1 + 1 = a.1 by omega, Nat.mod_eq_of_lt ha]

lemma latNbrMult_self_zero {N : ℕ} (hN : 2 ≤ N) (z : Lat2D N) : latNbrMult z z = 0 := by
  unfold latNbrMult
  rw [if_neg fun h => finSuccMod_ne_self hN z.1 (congrArg Prod.fst h).symm,
    if_neg fun h => finPredMod_ne_self hN z.1 (congrArg Prod.fst h).symm,
    if_neg fun h => finSuccMod_ne_self hN z.2 (congrArg Prod.snd h).symm,
    if_neg fun h => finPredMod_ne_self hN z.2 (congrArg Prod.snd h).symm]

lemma sum_latNbrMult {N : ℕ} (z : Lat2D N) : ∑ w : Lat2D N, (latNbrMult z w : ℝ) = 4 := by
  unfold latNbrMult; push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  norm_num

/-- Exact single-site splitting of `latCosineAction` for `N ≥ 2`:
`S(φ[z ↦ t]) = siteQuadCosW(t) - latNbrField(φ) * t + S(φ[z ↦ 0]) - siteQuadCosW(0)`. -/
lemma latCosineAction_update_split {N : ℕ} (hN : 2 ≤ N) (κ m_γ μ β θ : ℝ) (z : Lat2D N)
    (φ : LatField N) (t : ℝ) :
    latCosineAction κ m_γ μ β θ (Function.update φ z t) =
      siteQuadCosW κ m_γ μ β θ t - latNbrField κ z φ * t +
        (latCosineAction κ m_γ μ β θ (Function.update φ z 0) - siteQuadCosW κ m_γ μ β θ 0) := by
  have hpred_ne1 := finPredMod_ne_self hN z.1
  have hpred_ne2 := finPredMod_ne_self hN z.2
  have hsucc_ne1 := finSuccMod_ne_self hN z.1
  have hsucc_ne2 := finSuccMod_ne_self hN z.2
  have hsp1 := finSuccMod_finPredMod z.1
  have hsp2 := finSuccMod_finPredMod z.2
  have hsucc_inj : ∀ {u v : Fin N}, finSuccMod u = finSuccMod v → u = v := fun {u v} h => by
    have hu := u.2; have hv := v.2
    have hval := congrArg Fin.val h; dsimp [finSuccMod] at hval
    apply Fin.ext
    by_cases h1' : u.1 + 1 < N <;> by_cases h2' : v.1 + 1 < N
    · rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at hval; omega
    · have hvN : v.1 + 1 = N := by omega
      rw [Nat.mod_eq_of_lt h1', hvN, Nat.mod_self] at hval; omega
    · have huN : u.1 + 1 = N := by omega
      rw [huN, Nat.mod_self, Nat.mod_eq_of_lt h2'] at hval; omega
    · omega
  -- Take difference `S(φ[z ↦ t]) - S(φ[z ↦ 0])`
  suffices hdiff : latCosineAction κ m_γ μ β θ (Function.update φ z t) -
      latCosineAction κ m_γ μ β θ (Function.update φ z 0) =
      (siteQuadCosW κ m_γ μ β θ t - latNbrField κ z φ * t) - siteQuadCosW κ m_γ μ β θ 0 by linarith
  unfold latCosineAction latKinAction
  have hpot_diff : (∑ x : Lat2D N, cosineSitePot m_γ μ β θ (Function.update φ z t x)) -
      (∑ x : Lat2D N, cosineSitePot m_γ μ β θ (Function.update φ z 0 x)) =
      cosineSitePot m_γ μ β θ t - cosineSitePot m_γ μ β θ 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single z]
    · simp
    · intro x _ hxz; rw [Function.update_of_ne hxz, Function.update_of_ne hxz, sub_self]
    · intro h; exact absurd (Finset.mem_univ z) h
  have hkin_x : (∑ x : Lat2D N, (Function.update φ z t (finSuccMod x.1, x.2) - Function.update φ z t x) ^ 2) -
      (∑ x : Lat2D N, (Function.update φ z 0 (finSuccMod x.1, x.2) - Function.update φ z 0 x) ^ 2) =
      2 * t ^ 2 - 2 * (φ (finSuccMod z.1, z.2) + φ (finPredMod z.1, z.2)) * t := by
    rw [← Finset.sum_sub_distrib]
    let zW : Lat2D N := (finPredMod z.1, z.2)
    have hzW_ne : zW ≠ z := fun h => hpred_ne1 (congrArg Prod.fst h)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hzW_ne, Finset.mem_univ zW⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase z).erase zW,
        ((Function.update φ z t (finSuccMod x.1, x.2) - Function.update φ z t x) ^ 2 -
         (Function.update φ z 0 (finSuccMod x.1, x.2) - Function.update φ z 0 x) ^ 2) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxW : x ≠ zW := (Finset.mem_erase.mp hx).1
        have hns : (finSuccMod x.1, x.2) ≠ z := fun heq => by
          have hfst := congrArg Prod.fst heq; have hsnd := congrArg Prod.snd heq
          exact hxW (Prod.ext (hsucc_inj (by rw [hsp1]; exact hfst)) hsnd)
        rw [Function.update_of_ne hns, Function.update_of_ne hxz,
          Function.update_of_ne hns, Function.update_of_ne hxz, sub_self]
    rw [hrest, add_zero]
    have hE_ne : (finSuccMod z.1, z.2) ≠ z := fun h => hsucc_ne1 (congrArg Prod.fst h)
    have hW_succ : (finSuccMod zW.1, zW.2) = z := Prod.ext hsp1 rfl
    rw [Function.update_of_ne hE_ne, Function.update_of_ne hE_ne, Function.update_self, Function.update_self,
      hW_succ, Function.update_self, Function.update_self, Function.update_of_ne hzW_ne, Function.update_of_ne hzW_ne]
    ring
  have hkin_y : (∑ x : Lat2D N, (Function.update φ z t (x.1, finSuccMod x.2) - Function.update φ z t x) ^ 2) -
      (∑ x : Lat2D N, (Function.update φ z 0 (x.1, finSuccMod x.2) - Function.update φ z 0 x) ^ 2) =
      2 * t ^ 2 - 2 * (φ (z.1, finSuccMod z.2) + φ (z.1, finPredMod z.2)) * t := by
    rw [← Finset.sum_sub_distrib]
    let zS : Lat2D N := (z.1, finPredMod z.2)
    have hzS_ne : zS ≠ z := fun h => hpred_ne2 (congrArg Prod.snd h)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hzS_ne, Finset.mem_univ zS⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase z).erase zS,
        ((Function.update φ z t (x.1, finSuccMod x.2) - Function.update φ z t x) ^ 2 -
         (Function.update φ z 0 (x.1, finSuccMod x.2) - Function.update φ z 0 x) ^ 2) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxS : x ≠ zS := (Finset.mem_erase.mp hx).1
        have hns : (x.1, finSuccMod x.2) ≠ z := fun heq => by
          have hfst := congrArg Prod.fst heq; have hsnd := congrArg Prod.snd heq
          exact hxS (Prod.ext hfst (hsucc_inj (by rw [hsp2]; exact hsnd)))
        rw [Function.update_of_ne hns, Function.update_of_ne hxz,
          Function.update_of_ne hns, Function.update_of_ne hxz, sub_self]
    rw [hrest, add_zero]
    have hN_ne : (z.1, finSuccMod z.2) ≠ z := fun h => hsucc_ne2 (congrArg Prod.snd h)
    have hS_succ : (zS.1, finSuccMod zS.2) = z := Prod.ext rfl hsp2
    rw [Function.update_of_ne hN_ne, Function.update_of_ne hN_ne, Function.update_self, Function.update_self,
      hS_succ, Function.update_self, Function.update_self, Function.update_of_ne hzS_ne, Function.update_of_ne hzS_ne]
    ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  unfold siteQuadCosW latNbrField
  linear_combination (κ / 2) * hkin_x + (κ / 2) * hkin_y + hpot_diff

/-- **Exact Single-Site Heat-Bath Stationarity on `Lat2D N` (`N ≥ 2`):**
for any `f ∈ L¹(latCosineMeasure)`, `∫ latHeatBathOp z f ∂μ = ∫ f ∂μ`. -/
theorem integral_latHeatBathOp {N : ℕ} (hN : 2 ≤ N) {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (μ β θ : ℝ) (z : Lat2D N) {f : LatField N → ℝ}
    (hf : Integrable f (latCosineMeasure N κ m_γ μ β θ)) :
    ∫ φ : LatField N, latHeatBathOp κ m_γ μ β θ z f φ ∂latCosineMeasure N κ m_γ μ β θ =
      ∫ φ : LatField N, f φ ∂latCosineMeasure N κ m_γ μ β θ := by
  have hZ := latCosineZ_pos N hκ hm μ β θ
  let sp : LatField N ≃ᵐ ℝ × ({w : Lat2D N // w ≠ z} → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Lat2D N => ℝ) (fun w => w = z)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique {w : Lat2D N // w = z} ℝ) (MeasurableEquiv.refl _))
  have hmp : MeasurePreserving sp (volume : Measure (LatField N)) (volume.prod volume) := by
    have h1 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Lat2D N => ℝ) (fun w => w = z))
        (volume : Measure (LatField N))
        ((volume : Measure ({w : Lat2D N // w = z} → ℝ)).prod (volume : Measure ({w : Lat2D N // w ≠ z} → ℝ))) := by
      convert MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Lat2D N => ℝ) (fun w => w = z)
      · rfl
      · convert (Measure.volume_eq_prod ({w : Lat2D N // w = z} → ℝ) ({w : Lat2D N // ¬ w = z} → ℝ)).symm
    have h2 : MeasurePreserving (MeasurableEquiv.funUnique {w : Lat2D N // w = z} ℝ)
        (volume : Measure ({w : Lat2D N // w = z} → ℝ)) (volume : Measure ℝ) :=
      MeasureTheory.volume_preserving_funUnique {w : Lat2D N // w = z} ℝ
    exact (h2.prod (MeasurePreserving.id _)).comp h1
  have hsp_upd : ∀ (t : ℝ) (ψ : {w : Lat2D N // w ≠ z} → ℝ),
      sp.symm (t, ψ) = Function.update (sp.symm (0, ψ)) z t := fun t ψ => by
    funext w; by_cases hw : w = z
    · subst hw; simp [sp, MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.funUnique, MeasurableEquiv.prodCongr]
    · simp [sp, MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.funUnique, MeasurableEquiv.prodCongr, hw]
  have hwt_split : ∀ (t : ℝ) (ψ : {w : Lat2D N // w ≠ z} → ℝ),
      latCosineWeight κ m_γ μ β θ (sp.symm (t, ψ)) =
        siteTiltWeight κ m_γ μ β θ (latNbrField κ z (sp.symm (0, ψ))) t *
          (latCosineWeight κ m_γ μ β θ (sp.symm (0, ψ)) * Real.exp (siteQuadCosW κ m_γ μ β θ 0)) := fun t ψ => by
    unfold latCosineWeight siteTiltWeight
    rw [hsp_upd t ψ, latCosineAction_update_split hN κ m_γ μ β θ z (sp.symm (0, ψ)) t]
    have h0 : Function.update (sp.symm (0, ψ)) z 0 = sp.symm (0, ψ) := (hsp_upd 0 ψ).symm
    rw [h0, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hhb_indep : ∀ (t : ℝ) (ψ : {w : Lat2D N // w ≠ z} → ℝ),
      latHeatBathOp κ m_γ μ β θ z f (sp.symm (t, ψ)) =
        latHeatBathOp κ m_γ μ β θ z f (sp.symm (0, ψ)) := fun t ψ => by
    unfold latHeatBathOp latNbrField
    have hupd_eq : ∀ s : ℝ, Function.update (sp.symm (t, ψ)) z s = Function.update (sp.symm (0, ψ)) z s := fun s => by
      rw [hsp_upd t ψ, Function.update_idem]
    have hne : ∀ w : Lat2D N, w ≠ z → sp.symm (t, ψ) w = sp.symm (0, ψ) w := fun w hw => by
      rw [hsp_upd t ψ, Function.update_of_ne hw]
    have hself0 := latNbrMult_self_zero hN z
    unfold latNbrMult at hself0
    have hE : (finSuccMod z.1, z.2) ≠ z := fun h => by simp [h] at hself0
    have hW : (finPredMod z.1, z.2) ≠ z := fun h => by simp [h] at hself0
    have hN' : (z.1, finSuccMod z.2) ≠ z := fun h => by simp [h] at hself0
    have hS : (z.1, finPredMod z.2) ≠ z := fun h => by simp [h] at hself0
    simp_rw [hupd_eq, hne _ hE, hne _ hW, hne _ hN', hne _ hS]
  -- Rewrite both integrals against Lebesgue `volume` via `integral_withDensity_eq_integral_toReal_smul`
  have hdens_meas : Measurable (fun φ : LatField N =>
      ENNReal.ofReal (latCosineWeight κ m_γ μ β θ φ / latCosineZ N κ m_γ μ β θ)) :=
    ((continuous_latCosineWeight κ m_γ μ β θ).div_const _).measurable.ennreal_ofReal
  have hdens_lt : ∀ᵐ φ ∂(volume : Measure (LatField N)),
      ENNReal.ofReal (latCosineWeight κ m_γ μ β θ φ / latCosineZ N κ m_γ μ β θ) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have htoReal : ∀ φ : LatField N,
      (ENNReal.ofReal (latCosineWeight κ m_γ μ β θ φ / latCosineZ N κ m_γ μ β θ)).toReal =
        latCosineWeight κ m_γ μ β θ φ / latCosineZ N κ m_γ μ β θ := fun φ =>
    ENNReal.toReal_ofReal (div_nonneg (latCosineWeight_pos _ _ _ _ _ _).le hZ.le)
  unfold latCosineMeasure at hf ⊢
  rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt,
    integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt]
  simp_rw [htoReal, smul_eq_mul]
  -- Transport both volume integrals to `ℝ × ({w // w ≠ z} → ℝ)` via `hmp.symm`
  have hf_vol : Integrable (fun p : ℝ × ({w : Lat2D N // w ≠ z} → ℝ) =>
      latCosineWeight κ m_γ μ β θ (sp.symm p) / latCosineZ N κ m_γ μ β θ * f (sp.symm p)) (volume.prod volume) := by
    have hf_w : Integrable (fun φ : LatField N =>
        latCosineWeight κ m_γ μ β θ φ / latCosineZ N κ m_γ μ β θ * f φ) volume := by
      have := (integrable_withDensity_iff_integrable_smul₀
        ((continuous_latCosineWeight κ m_γ μ β θ).div_const _).measurable.real_toNNReal.aemeasurable).mp hf
      refine this.congr (Eventually.of_forall fun φ => ?_)
      simp [NNReal.smul_def, Real.coe_toNNReal _ (div_nonneg (latCosineWeight_pos _ _ _ _ _ _).le hZ.le)]
    exact (hmp.symm.integrable_comp_emb sp.symm.measurableEmbedding).mpr hf_w
  rw [← hmp.symm.integral_comp' (f := sp.symm), ← hmp.symm.integral_comp' (f := sp.symm)]
  rw [integral_prod_symm _ hf_vol]
  -- For a.e. `ψ`, `t ↦ (weight/Z)(t, ψ) * f(t, ψ)` integrates to `C(ψ) * Z(h(ψ)) * latHeatBathOp(0, ψ)`
  have hhb_prod : Integrable (fun p : ℝ × ({w : Lat2D N // w ≠ z} → ℝ) =>
      latCosineWeight κ m_γ μ β θ (sp.symm p) / latCosineZ N κ m_γ μ β θ *
        latHeatBathOp κ m_γ μ β θ z f (sp.symm p)) (volume.prod volume) := by
    have hnorm_le : ∀ ψ : {w : Lat2D N // w ≠ z} → ℝ,
        ∫ t : ℝ, ‖latCosineWeight κ m_γ μ β θ (sp.symm (t, ψ)) / latCosineZ N κ m_γ μ β θ *
          latHeatBathOp κ m_γ μ β θ z f (sp.symm (t, ψ))‖ ≤
        ∫ t : ℝ, ‖latCosineWeight κ m_γ μ β θ (sp.symm (t, ψ)) / latCosineZ N κ m_γ μ β θ *
          f (sp.symm (t, ψ))‖ := fun ψ => by
      let h := latNbrField κ z (sp.symm (0, ψ))
      let C := latCosineWeight κ m_γ μ β θ (sp.symm (0, ψ)) * Real.exp (siteQuadCosW κ m_γ μ β θ 0) / latCosineZ N κ m_γ μ β θ
      have hC_nn : 0 ≤ C := div_nonneg (mul_nonneg (latCosineWeight_pos _ _ _ _ _ _).le (Real.exp_pos _).le) hZ.le
      have hZh := siteTiltZ_pos hκ hm μ β θ h
      have hlhs : ∫ t : ℝ, ‖latCosineWeight κ m_γ μ β θ (sp.symm (t, ψ)) / latCosineZ N κ m_γ μ β θ *
            latHeatBathOp κ m_γ μ β θ z f (sp.symm (t, ψ))‖ =
          C * siteTiltZ κ m_γ μ β θ h * |latHeatBathOp κ m_γ μ β θ z f (sp.symm (0, ψ))| := by
        have heq : (fun t : ℝ => ‖latCosineWeight κ m_γ μ β θ (sp.symm (t, ψ)) / latCosineZ N κ m_γ μ β θ *
              latHeatBathOp κ m_γ μ β θ z f (sp.symm (t, ψ))‖) =
            fun t => (C * |latHeatBathOp κ m_γ μ β θ z f (sp.symm (0, ψ))|) * siteTiltWeight κ m_γ μ β θ h t :=
          funext fun t => by
            rw [hhb_indep t ψ, hwt_split t ψ, Real.norm_eq_abs, abs_mul]
            have hw_nn : 0 ≤ siteTiltWeight κ m_γ μ β θ (latNbrField κ z (sp.symm (0, ψ))) t := (Real.exp_pos _).le
            rw [abs_of_nonneg (div_nonneg (mul_nonneg hw_nn (mul_nonneg (latCosineWeight_pos _ _ _ _ _ _).le (Real.exp_pos _).le)) hZ.le)]
            dsimp [C, h]; ring
        rw [heq, integral_const_mul]; unfold siteTiltZ; ring
      have hrhs : ∫ t : ℝ, ‖latCosineWeight κ m_γ μ β θ (sp.symm (t, ψ)) / latCosineZ N κ m_γ μ β θ *
            f (sp.symm (t, ψ))‖ =
          C * siteTiltZ κ m_γ μ β θ h * ∫ t : ℝ, |f (sp.symm (t, ψ))| * siteTiltDensity κ m_γ μ β θ h t := by
        have heq : (fun t : ℝ => ‖latCosineWeight κ m_γ μ β θ (sp.symm (t, ψ)) / latCosineZ N κ m_γ μ β θ *
              f (sp.symm (t, ψ))‖) =
            fun t => (C * siteTiltZ κ m_γ μ β θ h) * (|f (sp.symm (t, ψ))| * siteTiltDensity κ m_γ μ β θ h t) :=
          funext fun t => by
            rw [hwt_split t ψ, Real.norm_eq_abs, abs_mul]
            have hw_nn : 0 ≤ siteTiltWeight κ m_γ μ β θ (latNbrField κ z (sp.symm (0, ψ))) t := (Real.exp_pos _).le
            rw [abs_of_nonneg (div_nonneg (mul_nonneg hw_nn (mul_nonneg (latCosineWeight_pos _ _ _ _ _ _).le (Real.exp_pos _).le)) hZ.le)]
            unfold siteTiltDensity; dsimp only [C, h]
            have h1 := hZh.ne'; have h2 := hZ.ne'
            dsimp only [h] at h1; field_simp [h1, h2]
        rw [heq, integral_const_mul]
      rw [hlhs, hrhs]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC_nn hZh.le)
      unfold latHeatBathOp siteTiltExpect
      have heq_f : (fun t : ℝ => f (Function.update (sp.symm (0, ψ)) z t) * siteTiltDensity κ m_γ μ β θ h t) =
          fun t => f (sp.symm (t, ψ)) * siteTiltDensity κ m_γ μ β θ h t :=
        funext fun t => by rw [← hsp_upd t ψ]
      rw [heq_f]
      calc |∫ t : ℝ, f (sp.symm (t, ψ)) * siteTiltDensity κ m_γ μ β θ h t|
          ≤ ∫ t : ℝ, |f (sp.symm (t, ψ)) * siteTiltDensity κ m_γ μ β θ h t| :=
            norm_integral_le_integral_norm (fun t => f (sp.symm (t, ψ)) * siteTiltDensity κ m_γ μ β θ h t)
        _ = ∫ t : ℝ, |f (sp.symm (t, ψ))| * siteTiltDensity κ m_γ μ β θ h t := by
            refine integral_congr_ae (Eventually.of_forall fun t => ?_)
            have hd_nn : 0 ≤ siteTiltDensity κ m_γ μ β θ h t := div_nonneg (Real.exp_pos _).le hZh.le
            dsimp only; rw [abs_mul, abs_of_nonneg hd_nn]
    have hmeas_hb : AEStronglyMeasurable (fun p : ℝ × ({w : Lat2D N // w ≠ z} → ℝ) =>
        latCosineWeight κ m_γ μ β θ (sp.symm p) / latCosineZ N κ m_γ μ β θ *
          latHeatBathOp κ m_γ μ β θ z f (sp.symm p)) (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ({w : Lat2D N // w ≠ z} → ℝ) =>
          latCosineWeight κ m_γ μ β θ (sp.symm p) / latCosineZ N κ m_γ μ β θ) (volume.prod volume) :=
        (((continuous_latCosineWeight κ m_γ μ β θ).div_const _).measurable.comp sp.symm.measurable).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p : ℝ × ({w : Lat2D N // w ≠ z} → ℝ) =>
          latHeatBathOp κ m_γ μ β θ z f (sp.symm (0, p.2))) (volume.prod volume) := by
        have hker : AEStronglyMeasurable (fun q : ℝ × ({w : Lat2D N // w ≠ z} → ℝ) =>
            f (sp.symm q) * siteTiltDensity κ m_γ μ β θ (latNbrField κ z (sp.symm (0, q.2))) q.1) (volume.prod volume) := by
          have hf_m : AEStronglyMeasurable (fun q => f (sp.symm q)) (volume.prod volume) := by
            have := hf_vol.aestronglyMeasurable
            have hinv : AEStronglyMeasurable (fun q => (latCosineWeight κ m_γ μ β θ (sp.symm q) / latCosineZ N κ m_γ μ β θ)⁻¹)
                (volume.prod volume) :=
              (((continuous_latCosineWeight κ m_γ μ β θ).div_const _).measurable.comp sp.symm.measurable).inv.aestronglyMeasurable
            refine (hinv.mul this).congr (Eventually.of_forall fun q => ?_)
            dsimp only [Pi.mul_apply]; rw [← mul_assoc, inv_mul_cancel₀ (div_pos (latCosineWeight_pos _ _ _ _ _ _ ) hZ).ne', one_mul]
          have hd_m : AEStronglyMeasurable (fun q : ℝ × ({w : Lat2D N // w ≠ z} → ℝ) =>
              siteTiltDensity κ m_γ μ β θ (latNbrField κ z (sp.symm (0, q.2))) q.1) (volume.prod volume) := by
            have hh_m : Measurable (fun ψ : {w : Lat2D N // w ≠ z} → ℝ => latNbrField κ z (sp.symm (0, ψ))) := by
              unfold latNbrField
              have hsp0 : Measurable (fun ψ : {w : Lat2D N // w ≠ z} → ℝ => sp.symm (0, ψ)) :=
                sp.symm.measurable.comp (measurable_const.prodMk measurable_id)
              exact measurable_const.mul (((((measurable_pi_apply _).comp hsp0).add
                ((measurable_pi_apply _).comp hsp0)).add ((measurable_pi_apply _).comp hsp0)).add
                ((measurable_pi_apply _).comp hsp0))
            have hw_m : Measurable (fun q : ℝ × ({w : Lat2D N // w ≠ z} → ℝ) =>
                siteTiltWeight κ m_γ μ β θ (latNbrField κ z (sp.symm (0, q.2))) q.1) := by
              unfold siteTiltWeight siteQuadCosW cosineSitePot
              exact Real.continuous_exp.measurable.comp (((measurable_const.mul (measurable_fst.pow_const 2)).add
                ((measurable_const.mul (measurable_fst.pow_const 2)).sub
                  (measurable_const.mul (Real.continuous_cos.measurable.comp ((measurable_const.mul measurable_fst).sub measurable_const))))).neg.add
                ((hh_m.comp measurable_snd).mul measurable_fst))
            have hZ_m : StronglyMeasurable (fun ψ : {w : Lat2D N // w ≠ z} → ℝ =>
                siteTiltZ κ m_γ μ β θ (latNbrField κ z (sp.symm (0, ψ)))) :=
              StronglyMeasurable.integral_prod_left hw_m.stronglyMeasurable
            exact (hw_m.div (hZ_m.measurable.comp measurable_snd)).aestronglyMeasurable
          exact hf_m.mul hd_m
        have hint_m : AEStronglyMeasurable (fun ψ : {w : Lat2D N // w ≠ z} → ℝ =>
            ∫ t : ℝ, f (sp.symm (t, ψ)) * siteTiltDensity κ m_γ μ β θ (latNbrField κ z (sp.symm (0, ψ))) t) volume := by
          have hae_swap : ∀ᵐ ψ : {w : Lat2D N // w ≠ z} → ℝ ∂volume, ∀ᵐ t : ℝ ∂volume,
              hker.mk _ (t, ψ) = f (sp.symm (t, ψ)) * siteTiltDensity κ m_γ μ β θ (latNbrField κ z (sp.symm (0, ψ))) t :=
            Measure.ae_ae_of_ae_prod (μ := (volume : Measure ({w : Lat2D N // w ≠ z} → ℝ))) (ν := (volume : Measure ℝ))
              ((Measure.measurePreserving_swap (μ := (volume : Measure ({w : Lat2D N // w ≠ z} → ℝ)))
                (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hker.ae_eq_mk.symm)
          refine (StronglyMeasurable.integral_prod_left (μ := (volume : Measure ℝ)) (f := fun t ψ => hker.mk _ (t, ψ))
            hker.stronglyMeasurable_mk).aestronglyMeasurable.congr ?_
          filter_upwards [hae_swap] with ψ hψ
          exact integral_congr_ae hψ
        have hcomp : AEStronglyMeasurable (fun p : ℝ × ({w : Lat2D N // w ≠ z} → ℝ) =>
            ∫ t : ℝ, f (sp.symm (t, p.2)) * siteTiltDensity κ m_γ μ β θ (latNbrField κ z (sp.symm (0, p.2))) t)
            (volume.prod volume) := hint_m.comp_snd
        refine hcomp.congr (Eventually.of_forall fun p => ?_)
        unfold latHeatBathOp siteTiltExpect
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only; rw [hsp_upd t p.2]
      exact h1.mul (h2.congr (Eventually.of_forall fun p => (hhb_indep p.1 p.2).symm))
    rw [integrable_prod_iff' hmeas_hb]
    have hfv := (integrable_prod_iff' hf_vol.aestronglyMeasurable).mp hf_vol
    refine ⟨Eventually.of_forall fun ψ => ?_, ?_⟩
    · have heq : (fun t : ℝ => latCosineWeight κ m_γ μ β θ (sp.symm (t, ψ)) / latCosineZ N κ m_γ μ β θ *
            latHeatBathOp κ m_γ μ β θ z f (sp.symm (t, ψ))) =
          fun t => (latCosineWeight κ m_γ μ β θ (sp.symm (0, ψ)) * Real.exp (siteQuadCosW κ m_γ μ β θ 0) /
              latCosineZ N κ m_γ μ β θ * latHeatBathOp κ m_γ μ β θ z f (sp.symm (0, ψ))) *
            siteTiltWeight κ m_γ μ β θ (latNbrField κ z (sp.symm (0, ψ))) t :=
        funext fun t => by rw [hhb_indep t ψ, hwt_split t ψ]; ring
      rw [heq]; exact (integrable_siteTiltWeight hκ hm μ β θ _).const_mul _
    · have hnorm_meas : AEStronglyMeasurable (fun ψ : {w : Lat2D N // w ≠ z} → ℝ =>
          ∫ t : ℝ, ‖latCosineWeight κ m_γ μ β θ (sp.symm (t, ψ)) / latCosineZ N κ m_γ μ β θ *
            latHeatBathOp κ m_γ μ β θ z f (sp.symm (t, ψ))‖) volume := by
        have hae_swap : ∀ᵐ ψ : {w : Lat2D N // w ≠ z} → ℝ ∂volume, ∀ᵐ t : ℝ ∂volume,
            hmeas_hb.norm.mk _ (t, ψ) = ‖latCosineWeight κ m_γ μ β θ (sp.symm (t, ψ)) / latCosineZ N κ m_γ μ β θ *
              latHeatBathOp κ m_γ μ β θ z f (sp.symm (t, ψ))‖ :=
          Measure.ae_ae_of_ae_prod (μ := (volume : Measure ({w : Lat2D N // w ≠ z} → ℝ))) (ν := (volume : Measure ℝ))
            ((Measure.measurePreserving_swap (μ := (volume : Measure ({w : Lat2D N // w ≠ z} → ℝ)))
              (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hmeas_hb.norm.ae_eq_mk.symm)
        refine (StronglyMeasurable.integral_prod_left (μ := (volume : Measure ℝ)) (f := fun t ψ => hmeas_hb.norm.mk _ (t, ψ))
          hmeas_hb.norm.stronglyMeasurable_mk).aestronglyMeasurable.congr ?_
        filter_upwards [hae_swap] with ψ hψ
        exact integral_congr_ae hψ
      exact hfv.2.mono' hnorm_meas (Eventually.of_forall fun ψ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hnorm_le ψ)
  rw [integral_prod_symm _ hhb_prod]
  refine integral_congr_ae (Eventually.of_forall fun ψ => ?_)
  let h := latNbrField κ z (sp.symm (0, ψ))
  let C := latCosineWeight κ m_γ μ β θ (sp.symm (0, ψ)) * Real.exp (siteQuadCosW κ m_γ μ β θ 0) / latCosineZ N κ m_γ μ β θ
  have hZh := siteTiltZ_pos hκ hm μ β θ h
  have hlhs : ∫ t : ℝ, latCosineWeight κ m_γ μ β θ (sp.symm (t, ψ)) / latCosineZ N κ m_γ μ β θ *
        latHeatBathOp κ m_γ μ β θ z f (sp.symm (t, ψ)) =
      C * siteTiltZ κ m_γ μ β θ h * latHeatBathOp κ m_γ μ β θ z f (sp.symm (0, ψ)) := by
    have heq : (fun t : ℝ => latCosineWeight κ m_γ μ β θ (sp.symm (t, ψ)) / latCosineZ N κ m_γ μ β θ *
          latHeatBathOp κ m_γ μ β θ z f (sp.symm (t, ψ))) =
        fun t => (C * latHeatBathOp κ m_γ μ β θ z f (sp.symm (0, ψ))) * siteTiltWeight κ m_γ μ β θ h t :=
      funext fun t => by rw [hhb_indep t ψ, hwt_split t ψ]; dsimp [C, h]; ring
    rw [heq, integral_const_mul]; unfold siteTiltZ; ring
  have hrhs : ∫ t : ℝ, latCosineWeight κ m_γ μ β θ (sp.symm (t, ψ)) / latCosineZ N κ m_γ μ β θ *
        f (sp.symm (t, ψ)) =
      C * siteTiltZ κ m_γ μ β θ h * latHeatBathOp κ m_γ μ β θ z f (sp.symm (0, ψ)) := by
    unfold latHeatBathOp siteTiltExpect
    have heq : (fun t : ℝ => latCosineWeight κ m_γ μ β θ (sp.symm (t, ψ)) / latCosineZ N κ m_γ μ β θ *
          f (sp.symm (t, ψ))) =
        fun t => (C * siteTiltZ κ m_γ μ β θ h) *
          (f (Function.update (sp.symm (0, ψ)) z t) * siteTiltDensity κ m_γ μ β θ h t) :=
      funext fun t => by
        rw [hwt_split t ψ, ← hsp_upd t ψ]; unfold siteTiltDensity; dsimp only [C, h]
        have h1 := hZh.ne'; have h2 := hZ.ne'
        dsimp only [h] at h1; field_simp [h1, h2]
    rw [heq, integral_const_mul]
  dsimp only; rw [hlhs, hrhs]


end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
