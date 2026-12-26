/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.LocalEuclideanHomotopy

/-!
# Open Hemisphere Cover of Spheres, Stereographic Projection, and Equator Retraction

For every `n : ℕ`, this module decomposes the `(n + 1)`-sphere `S^{n+1} ⊆ ℝ^{n+2}` into the
two open hemispheres `U_+ = S^{n+1} \ {S}` and `U_- = S^{n+1} \ {N}` and proves:

1. **Stereographic projection:** `U_+ ≃ₜ ℝ^{n+1}` explicitly, and antipodal negation gives
   `U_- ≃ₜ U_+`, hence both `U_+` and `U_-` are contractible.
2. **Equator deformation retraction:** `U_+ ∩ U_-` admits a deformation retraction onto the equator
   `S^n`, inducing a mod-2 singular homology isomorphism
   `H_k(U_+ ∩ U_-; 𝔽₂) ≅ H_k(S^n; 𝔽₂)` for all `k`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology Set Metric Topology

namespace SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology

/-- Tail projection `ℝ^{n+2} → ℝ^{n+1}` dropping coordinate `0`. -/
def euclidTail {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 2))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (fun i => x i.succ)

/-- Prepend a scalar coordinate `a` to `y ∈ ℝ^{n+1}` to form a vector in `ℝ^{n+2}`. -/
def euclidCons {n : ℕ} (a : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm (Fin.cons a (fun i => y i))

@[simp] lemma euclidTail_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 2))) (i : Fin (n + 1)) :
    euclidTail x i = x i.succ := rfl

@[simp] lemma euclidCons_zero {n : ℕ} (a : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    euclidCons a y 0 = a := rfl

@[simp] lemma euclidCons_succ {n : ℕ} (a : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) : euclidCons a y i.succ = y i := rfl

@[simp] lemma euclidCons_eta {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 2))) :
    euclidCons (x 0) (euclidTail x) = x := by
  ext i; refine Fin.cases rfl (fun _ => rfl) i

lemma continuous_euclidTail {n : ℕ} :
    Continuous (euclidTail (n := n)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp
    (continuous_pi fun i => (EuclideanSpace.proj i.succ).continuous)

lemma continuous_euclidCons {n : ℕ} :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => euclidCons p.1 p.2) :=
  (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm.continuous.comp
    (continuous_pi fun i => Fin.cases continuous_fst
      (fun j => (EuclideanSpace.proj j).continuous.comp continuous_snd) i)

lemma norm_sq_euclidCons {n : ℕ} (a : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖euclidCons a y‖ ^ 2 = a ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp

lemma norm_sq_split {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + ‖euclidTail x‖ ^ 2 := by
  simpa using norm_sq_euclidCons (x 0) (euclidTail x)

/-- North pole `(1, 0, …, 0) ∈ S^{n+1}`. -/
def northPole (n : ℕ) : Sphere (n + 1) :=
  ⟨EuclideanSpace.single 0 1, by simp [unitSphere]⟩

/-- South pole `(-1, 0, …, 0) ∈ S^{n+1}`. -/
def southPole (n : ℕ) : Sphere (n + 1) :=
  ⟨EuclideanSpace.single 0 (-1), by simp [unitSphere]⟩

/-- Upper open hemisphere `U_+ = S^{n+1} \ {S}`. -/
def upperHemi (n : ℕ) : Set (Sphere (n + 1)) := {x | x ≠ southPole n}

/-- Lower open hemisphere `U_- = S^{n+1} \ {N}`. -/
def lowerHemi (n : ℕ) : Set (Sphere (n + 1)) := {x | x ≠ northPole n}

lemma isOpen_upperHemi (n : ℕ) : IsOpen (upperHemi n) := isOpen_ne
lemma isOpen_lowerHemi (n : ℕ) : IsOpen (lowerHemi n) := isOpen_ne

lemma upperHemi_union_lowerHemi (n : ℕ) : upperHemi n ∪ lowerHemi n = Set.univ := by
  ext x; simp only [mem_union, mem_univ, iff_true, upperHemi, lowerHemi, mem_ofPred_eq]
  by_contra h
  push Not at h
  have h1 : southPole n = northPole n := h.1.symm.trans h.2
  have h0 := congrArg (fun v : Sphere (n + 1) => v.1 0) h1
  simp [southPole, northPole] at h0
  norm_num at h0

private lemma one_add_coord_pos_of_mem_upperHemi {n : ℕ} {x : Sphere (n + 1)}
    (hx : x ∈ upperHemi n) : 0 < 1 + x.1 0 := by
  have hnorm : ‖x.1‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using x.2
  have hsq : (x.1 0) ^ 2 + ‖euclidTail x.1‖ ^ 2 = 1 := by
    rw [← norm_sq_split, hnorm]; norm_num
  have hle : (x.1 0) ^ 2 ≤ 1 := by linarith [sq_nonneg ‖euclidTail x.1‖]
  have hge : -1 ≤ x.1 0 := by nlinarith
  rcases eq_or_lt_of_le hge with h | h
  · exfalso; apply hx; apply Subtype.ext; ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [southPole, ← h]
    · have htail0 : ‖euclidTail x.1‖ ^ 2 = 0 := by rw [← h] at hsq; linarith
      have htail : euclidTail x.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp htail0)
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v j) htail
      simpa [southPole] using hj
  · linarith

/-- Stereographic projection from the south pole gives a homeomorphism `U_+ ≃ₜ ℝ^{n+1}`. -/
def upperHemiHomeomorphEuclid (n : ℕ) :
    ↥(upperHemi n) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) where
  toFun x := (1 + x.1.1 0)⁻¹ • euclidTail x.1.1
  invFun y :=
    ⟨⟨euclidCons ((1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2)) ((2 / (1 + ‖y‖ ^ 2)) • y), by
      have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
      have hne : (1 + ‖y‖ ^ 2) ≠ 0 := ne_of_gt hpos
      rw [unitSphere, Metric.mem_sphere, dist_zero_right]
      have hsq : ‖euclidCons ((1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2)) ((2 / (1 + ‖y‖ ^ 2)) • y)‖ ^ 2 = 1 := by
        rw [norm_sq_euclidCons, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos two_pos hpos)]
        field_simp
        ring
      nlinarith [norm_nonneg (euclidCons ((1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2)) ((2 / (1 + ‖y‖ ^ 2)) • y))]⟩,
    by
      intro h
      have h0 := congrArg (fun v : Sphere (n + 1) => v.1 0) h
      simp [southPole] at h0
      have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
      have hne : (1 + ‖y‖ ^ 2) ≠ 0 := ne_of_gt hpos
      rw [div_eq_iff hne] at h0
      linarith⟩
  left_inv x := by
    have hpos : 0 < 1 + x.1.1 0 := one_add_coord_pos_of_mem_upperHemi x.2
    have hne : 1 + x.1.1 0 ≠ 0 := ne_of_gt hpos
    have hnorm : ‖x.1.1‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using x.1.2
    have hsq : (x.1.1 0) ^ 2 + ‖euclidTail x.1.1‖ ^ 2 = 1 := by
      rw [← norm_sq_split, hnorm]; norm_num
    have hy : ‖(1 + x.1.1 0)⁻¹ • euclidTail x.1.1‖ ^ 2 = (1 - x.1.1 0) / (1 + x.1.1 0) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), mul_pow, inv_pow]
      have htail : ‖euclidTail x.1.1‖ ^ 2 = (1 - x.1.1 0) * (1 + x.1.1 0) := by linarith
      rw [htail]; field_simp
    apply Subtype.ext; apply Subtype.ext; ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [euclidCons_zero, hy]
      field_simp; ring
    · simp only [euclidCons_succ, hy, PiLp.smul_apply, smul_eq_mul, euclidTail_apply]
      field_simp; ring
  right_inv y := by
    have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have hne : 1 + ‖y‖ ^ 2 ≠ 0 := ne_of_gt hpos
    ext j
    simp only [euclidCons_zero, PiLp.smul_apply, smul_eq_mul, euclidTail_apply, euclidCons_succ]
    field_simp; ring
  continuous_toFun :=
    ((continuous_const.add
      ((EuclideanSpace.proj (0 : Fin (n + 2))).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val))).inv₀
      (fun x => ne_of_gt (one_add_coord_pos_of_mem_upperHemi x.2))).smul
      (continuous_euclidTail.comp (continuous_subtype_val.comp continuous_subtype_val))
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hden : Continuous (fun y : EuclideanSpace ℝ (Fin (n + 1)) => 1 + ‖y‖ ^ 2) :=
      continuous_const.add (continuous_norm.pow 2)
    have hne : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), 1 + ‖y‖ ^ 2 ≠ 0 := fun y => by positivity
    exact continuous_euclidCons.comp
      (((continuous_const.sub (continuous_norm.pow 2)).div hden hne).prodMk
        ((continuous_const.div hden hne).smul continuous_id))

/-- Negation maps the lower hemisphere homeomorphically onto the upper hemisphere. -/
def lowerHemiHomeomorphUpperHemi (n : ℕ) : ↥(lowerHemi n) ≃ₜ ↥(upperHemi n) where
  toFun x := ⟨⟨-x.1.1, by simpa [unitSphere, Metric.mem_sphere] using x.1.2⟩, fun h => by
    apply x.2; apply Subtype.ext
    have h' : -x.1.1 = (southPole n).1 := congrArg Subtype.val h
    have h'' : x.1.1 = -(southPole n).1 := by rw [← neg_neg x.1.1, h']
    rw [h'']; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [southPole, northPole]⟩
  invFun x := ⟨⟨-x.1.1, by simpa [unitSphere, Metric.mem_sphere] using x.1.2⟩, fun h => by
    apply x.2; apply Subtype.ext
    have h' : -x.1.1 = (northPole n).1 := congrArg Subtype.val h
    have h'' : x.1.1 = -(northPole n).1 := by rw [← neg_neg x.1.1, h']
    rw [h'']; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [southPole, northPole]⟩
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).neg.subtype_mk _ |>.subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_subtype_val).neg.subtype_mk _ |>.subtype_mk _

/-- `U_+` is contractible. -/
lemma upperHemi_isContractible (n : ℕ) : IsContractible ↥(upperHemi n) :=
  IsContractible.of_homeomorph (upperHemiHomeomorphEuclid n) (euclidean_isContractible (n + 1))

/-- `U_-` is contractible. -/
lemma lowerHemi_isContractible (n : ℕ) : IsContractible ↥(lowerHemi n) :=
  IsContractible.of_homeomorph (lowerHemiHomeomorphUpperHemi n) (upperHemi_isContractible n)

private lemma euclidTail_ne_zero_of_mem_inter {n : ℕ} {x : Sphere (n + 1)}
    (hx : x ∈ upperHemi n ∩ lowerHemi n) : euclidTail x.1 ≠ 0 := by
  intro htail
  have hnorm : ‖x.1‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using x.2
  have hsq : (x.1 0) ^ 2 = 1 := by
    have h1 : (x.1 0) ^ 2 + ‖euclidTail x.1‖ ^ 2 = 1 := by
      rw [← norm_sq_split, hnorm]; norm_num
    rw [htail, norm_zero] at h1; linarith
  rcases sq_eq_one_iff.mp hsq with hpos | hneg
  · apply hx.2; apply Subtype.ext; ext i
    refine Fin.cases (by simp [northPole, hpos]) (fun j => ?_) i
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v j) htail
    simpa [northPole] using hj
  · apply hx.1; apply Subtype.ext; ext i
    refine Fin.cases (by simp [southPole, hneg]) (fun j => ?_) i
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v j) htail
    simpa [southPole] using hj

/-- The intersection `U_+ ∩ U_-` of the open hemispheres of `S^{n+1}` admits a deformation
retraction onto the equator `S^n`, inducing an isomorphism on `HMod2 k`. -/
def HMod2HemiInterIsoSphere (n k : ℕ) :
    (HMod2 k).obj (TopCat.of ↥(upperHemi n ∩ lowerHemi n)) ≅
      (HMod2 k).obj (TopCat.of (Sphere n)) := by
  let eqIncl : TopCat.of (Sphere n) ⟶ TopCat.of ↥(upperHemi n ∩ lowerHemi n) :=
    TopCat.ofHom
      { toFun := fun y =>
          ⟨⟨euclidCons 0 y.1, by
            have hy : ‖y.1‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using y.2
            rw [unitSphere, Metric.mem_sphere, dist_zero_right]
            have hsq : ‖euclidCons 0 y.1‖ ^ 2 = 1 := by rw [norm_sq_euclidCons, hy]; norm_num
            nlinarith [norm_nonneg (euclidCons 0 y.1)]⟩,
          ⟨fun h => by
            have h0 := congrArg (fun v : Sphere (n + 1) => v.1 0) h
            simp [southPole] at h0,
           fun h => by
            have h0 := congrArg (fun v : Sphere (n + 1) => v.1 0) h
            simp [northPole] at h0⟩⟩
        continuous_toFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr
          (continuous_euclidCons.comp (continuous_const.prodMk continuous_subtype_val))) }
  let eqRetr : TopCat.of ↥(upperHemi n ∩ lowerHemi n) ⟶ TopCat.of (Sphere n) :=
    TopCat.ofHom
      { toFun := fun x =>
          ⟨(‖euclidTail x.1.1‖⁻¹) • euclidTail x.1.1, by
            have hne : ‖euclidTail x.1.1‖ ≠ 0 :=
              norm_ne_zero_iff.mpr (euclidTail_ne_zero_of_mem_inter x.2)
            simp [unitSphere, norm_smul, inv_mul_cancel₀ hne]⟩
        continuous_toFun := continuous_induced_rng.mpr
          (((continuous_norm.comp
              (continuous_euclidTail.comp (continuous_subtype_val.comp continuous_subtype_val))).inv₀
              (fun x => norm_ne_zero_iff.mpr (euclidTail_ne_zero_of_mem_inter x.2))).smul
            (continuous_euclidTail.comp (continuous_subtype_val.comp continuous_subtype_val))) }
  have hv_ne : ∀ p : unitInterval × ↥(upperHemi n ∩ lowerHemi n),
      euclidCons ((1 - (p.1 : ℝ)) * p.2.1.1 0) (euclidTail p.2.1.1) ≠ 0 := fun p h => by
    apply euclidTail_ne_zero_of_mem_inter p.2.2
    ext j
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 2)) => v j.succ) h
    simpa using hj
  have h1 : TopCat.Homotopy (eqRetr ≫ eqIncl)
      (𝟙 (TopCat.of ↥(upperHemi n ∩ lowerHemi n))) := by
    refine TopCat.Homotopy.symm
      { toFun := fun p =>
          let v := euclidCons ((1 - (p.1 : ℝ)) * p.2.1.1 0) (euclidTail p.2.1.1)
          have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (hv_ne p)
          ⟨⟨(‖v‖⁻¹) • v, by
            simp [unitSphere, norm_smul, inv_mul_cancel₀ hvn]⟩,
          ⟨fun h => by
            apply euclidTail_ne_zero_of_mem_inter p.2.2; ext j
            have hj := congrArg (fun w : Sphere (n + 1) => w.1 j.succ) h
            simp only [southPole, PiLp.smul_apply, smul_eq_mul, euclidCons_succ, v] at hj
            simp only [PiLp.single_apply, Fin.succ_ne_zero, ↓reduceIte] at hj
            exact (mul_eq_zero.mp hj).resolve_left (inv_ne_zero hvn),
           fun h => by
            apply euclidTail_ne_zero_of_mem_inter p.2.2; ext j
            have hj := congrArg (fun w : Sphere (n + 1) => w.1 j.succ) h
            simp only [northPole, PiLp.smul_apply, smul_eq_mul, euclidCons_succ, v] at hj
            simp only [PiLp.single_apply, Fin.succ_ne_zero, ↓reduceIte] at hj
            exact (mul_eq_zero.mp hj).resolve_left (inv_ne_zero hvn)⟩⟩
        continuous_toFun := by
          let vFun : unitInterval × ↥(upperHemi n ∩ lowerHemi n) →
              EuclideanSpace ℝ (Fin (n + 2)) :=
            fun p => euclidCons ((1 - (p.1 : ℝ)) * p.2.1.1 0) (euclidTail p.2.1.1)
          have hvCont : Continuous vFun :=
            continuous_euclidCons.comp
              (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                ((EuclideanSpace.proj (0 : Fin (n + 2))).continuous.comp
                  (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
                (continuous_euclidTail.comp
                  (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
          exact continuous_induced_rng.mpr (continuous_induced_rng.mpr
            (((continuous_norm.comp hvCont).inv₀
              (fun p => norm_ne_zero_iff.mpr (hv_ne p))).smul hvCont))
        map_zero_left := fun x => by
          have hnorm : ‖x.1.1‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using x.1.2
          apply Subtype.ext; apply Subtype.ext
          simp [hnorm]
        map_one_left := fun x => by
          apply Subtype.ext; apply Subtype.ext; ext i
          have hnorm0 : ‖euclidCons 0 (euclidTail x.1.1)‖ = ‖euclidTail x.1.1‖ := by
            have hsq : ‖euclidCons 0 (euclidTail x.1.1)‖ ^ 2 = ‖euclidTail x.1.1‖ ^ 2 := by
              rw [norm_sq_euclidCons]; ring
            nlinarith [norm_nonneg (euclidCons 0 (euclidTail x.1.1)), norm_nonneg (euclidTail x.1.1)]
          refine Fin.cases ?_ (fun j => ?_) i
          · dsimp [eqIncl, eqRetr]; simp
          · dsimp [eqIncl, eqRetr]; simp [hnorm0] }
  have h2 : TopCat.Homotopy (eqIncl ≫ eqRetr) (𝟙 (TopCat.of (Sphere n))) := by
    have heq : eqIncl ≫ eqRetr = 𝟙 (TopCat.of (Sphere n)) := by
      ext y j
      have hy : ‖y.1‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using y.2
      have htail : euclidTail (euclidCons 0 y.1) = y.1 := by ext i; rfl
      dsimp [eqIncl, eqRetr]; simp [htail, hy]
    rw [heq]; exact TopCat.Homotopy.refl _
  exact HMod2IsoOfHomotopyEquiv eqRetr eqIncl h1 h2 k

/-- Basepoint `(0, 1, 0, …, 0)` in `U_+ ∩ U_-`. -/
def hemiInterBasepoint (n : ℕ) : ↥(upperHemi n ∩ lowerHemi n) :=
  ⟨⟨EuclideanSpace.single (1 : Fin (n + 2)) 1, by simp [unitSphere]⟩,
    ⟨fun h => by
      have h0 := congrArg (fun v : Sphere (n + 1) => v.1 0) h
      simp [southPole] at h0,
     fun h => by
      have h0 := congrArg (fun v : Sphere (n + 1) => v.1 0) h
      simp [northPole] at h0⟩⟩

end SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
