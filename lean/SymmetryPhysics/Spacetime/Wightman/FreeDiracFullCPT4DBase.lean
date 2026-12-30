/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.FreeDiracWightmanInstance4D
import SymmetryPhysics.Spacetime.Wightman.DynamicalCPT4D

/-!
# Full Fermionic Fock Antiunitary CPT Operator `Θ` & Poincaré Covariance (Base)

Constructs the unit-modulus family `freeDiracCPTFamily hm u hu` and canonical spin-1/2
antiunitary CPT operator `freeDiracCPT hm : FermionicFockHilbert m ≃ₗᵢ⋆[ℂ] FermionicFockHilbert m`
on the complete infinite-dimensional fermionic CAR Fock space `FermionicFockHilbert m` (`m > 0`):

1. **Second-Quantized Antiunitary CPT & `Θ² = (-1)^F`:**
   Particle–antiparticle flip `diracModeFlip` with phase `diracModeCPTPhase u` lifts sectorwise to
   `SectorLp (diracModeMeasure m) false n` and to `FermionicFockHilbert m`. The canonical `u = I`
   operator `freeDiracCPT hm` satisfies `Θ² = fermionParityOp m` (`(-1)^F`), `Θ⁴ = 1`, `Θ Ω = Ω`,
   and preserves `fermionicFockDomain m`.
2. **Exact Poincaré CPT Covariance (`freeDiracCPT_poincare_covariant`):**
   `Θ (U ⟨A, a⟩ ψ) = U ⟨A, -a⟩ (Θ ψ)` for all `a : Momentum`, `A : SL2C`, and `ψ`.
3. **Dirac CPT Matrix `i γ₅`, Spinor Intertwining, & CAR Creation/Annihilation Intertwining:**
   Establishes `diracCPTMat = I • gamma5`, `gamma5 * diracUMat = -diracVMat`, and intertwining of
   `fermiCreate` and `fermiAnnihil` with `diracOneParticleCPTFamily`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology
open _root_.Complex hiding eta
open scoped Classical Matrix InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Particle–Antiparticle Flip, Antiunitary CPT Family, and `(-1)^F` -/

/-- Particle–antiparticle mode-index involution `(b, s, q) ↦ (!b, s, q)`. -/
def diracModeFlip (x : DiracModeIdx) : DiracModeIdx := (!x.1, x.2.1, x.2.2)

@[simp] lemma diracModeFlip_involutive (x : DiracModeIdx) : diracModeFlip (diracModeFlip x) = x := by
  rcases x with ⟨b, s, q⟩; simp [diracModeFlip]

/-- Multi-particle particle–antiparticle flip on `Fin n → DiracModeIdx`. -/
def diracModeFlipPi {n : ℕ} (x : Fin n → DiracModeIdx) : Fin n → DiracModeIdx :=
  fun k => diracModeFlip (x k)

@[simp] lemma diracModeFlipPi_involutive {n : ℕ} (x : Fin n → DiracModeIdx) :
    diracModeFlipPi (diracModeFlipPi x) = x := funext fun k => diracModeFlip_involutive (x k)

private lemma measurePreserving_bool_not :
    MeasurePreserving Bool.not (Measure.count : Measure Bool) Measure.count := by
  refine ⟨measurable_of_countable _, Measure.ext fun s _ => ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    Measure.count_apply_finite _ (Set.toFinite _), Measure.count_apply_finite _ (Set.toFinite _)]
  congr 1
  exact Finset.card_bij (fun b _ => !b)
    (fun b hb => by simpa [Set.mem_toFinset] using hb)
    (fun a _ b _ h => by simpa using congr_arg Bool.not h)
    (fun b hb => ⟨!b, by simpa [Set.mem_toFinset] using hb, Bool.not_not b⟩)

lemma measurePreserving_diracModeFlip (m : ℝ) :
    MeasurePreserving diracModeFlip (diracModeMeasure m) (diracModeMeasure m) :=
  measurePreserving_bool_not.prod ((MeasurePreserving.id _).prod (MeasurePreserving.id _))

lemma measurePreserving_diracModeFlipPi (m : ℝ) (n : ℕ) :
    MeasurePreserving (diracModeFlipPi (n := n))
      (prodMeasure (diracModeMeasure m) n) (prodMeasure (diracModeMeasure m) n) :=
  MeasureTheory.measurePreserving_pi _ _ fun _ => measurePreserving_diracModeFlip m

/-- Mode-dependent CPT phase: `-u` on particles (`false`), `-star u` on antiparticles (`true`). -/
def diracModeCPTPhase (u : ℂ) (b : Bool) : ℂ := if b then -star u else -u

lemma norm_diracModeCPTPhase {u : ℂ} (hu : ‖u‖ = 1) (b : Bool) : ‖diracModeCPTPhase u b‖ = 1 := by
  cases b <;> simp [diracModeCPTPhase, hu]

lemma diracModeCPTPhase_inv_mul {u : ℂ} (hu : ‖u‖ = 1) (b : Bool) :
    diracModeCPTPhase (star u) b * star (diracModeCPTPhase u (!b)) = 1 := by
  have hmul : star u * u = 1 := by rw [Complex.star_def, Complex.conj_mul', hu]; simp
  cases b
  · simp only [diracModeCPTPhase, Bool.false_eq_true, ↓reduceIte, Bool.not_false, star_neg, star_star, neg_mul_neg]
    exact hmul
  · simp only [diracModeCPTPhase, ↓reduceIte, Bool.not_true, Bool.false_eq_true, star_star, star_neg, neg_mul_neg]
    rw [mul_comm]; exact hmul

lemma diracModeCPTPhase_I_sq (b : Bool) :
    diracModeCPTPhase I b * star (diracModeCPTPhase I (!b)) = -1 := by
  cases b <;> simp [diracModeCPTPhase]

/-- Raw antiunitary CPT action on `n`-particle `L²` wavefunctions. -/
def diracLpCPTRaw {m : ℝ} {n : ℕ} (u : ℂ) (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n))
    (x : Fin n → DiracModeIdx) : ℂ :=
  (∏ k : Fin n, diracModeCPTPhase u (x k).1) * star (f (diracModeFlipPi x))

private lemma diracLpCPTRaw_memLp {m : ℝ} {n : ℕ} {u : ℂ} (hu : ‖u‖ = 1)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) :
    MemLp (diracLpCPTRaw u f) 2 (prodMeasure (diracModeMeasure m) n) := by
  have hph_cont : Continuous fun x : Fin n → DiracModeIdx => ∏ k : Fin n, diracModeCPTPhase u (x k).1 :=
    continuous_finsetProd _ fun k _ =>
      ((continuous_of_discreteTopology (f := diracModeCPTPhase u)).comp continuous_fst).comp (continuous_apply k)
  have hf_flip : MemLp (fun x => star (f (diracModeFlipPi x))) 2 (prodMeasure (diracModeMeasure m) n) :=
    ((Lp.memLp f).comp_measurePreserving (measurePreserving_diracModeFlipPi m n)).star
  refine MemLp.mono' hf_flip.norm (hph_cont.aestronglyMeasurable.mul hf_flip.1) (ae_of_all _ fun x => ?_)
  change ‖(∏ k : Fin n, diracModeCPTPhase u (x k).1) * star (f (diracModeFlipPi x))‖ ≤ _
  rw [norm_mul, norm_prod, Finset.prod_eq_one (fun k _ => norm_diracModeCPTPhase hu (x k).1), one_mul]

private lemma diracLpCPTRaw_comp_inv {m : ℝ} {n : ℕ} {u : ℂ} (hu : ‖u‖ = 1)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) :
    (diracLpCPTRaw_memLp (u := star u) (by simpa using hu) ((diracLpCPTRaw_memLp hu f).toLp _)).toLp _ = f :=
  Lp.ext (by
    let g := (diracLpCPTRaw_memLp hu f).toLp _
    filter_upwards [(diracLpCPTRaw_memLp (u := star u) (by simpa using hu) g).coeFn_toLp,
      (measurePreserving_diracModeFlipPi m n).quasiMeasurePreserving.ae (diracLpCPTRaw_memLp hu f).coeFn_toLp] with x h1 h2
    have h2' : g (diracModeFlipPi x) = diracLpCPTRaw u f (diracModeFlipPi x) := h2
    change ((diracLpCPTRaw_memLp (u := star u) (by simpa using hu) g).toLp _) x = f x
    rw [h1]; change (∏ k : Fin n, diracModeCPTPhase (star u) (x k).1) * star (g (diracModeFlipPi x)) = f x
    rw [h2']; unfold diracLpCPTRaw
    rw [diracModeFlipPi_involutive, star_mul', star_star, star_prod, ← mul_assoc, ← Finset.prod_mul_distrib]
    have hprod : (∏ k : Fin n, diracModeCPTPhase (star u) (x k).1 * star (diracModeCPTPhase u (diracModeFlipPi x k).1)) = 1 :=
      Finset.prod_eq_one fun k _ => diracModeCPTPhase_inv_mul hu (x k).1
    rw [hprod, one_mul])

/-- Antiunitary CPT isometric equivalence on `Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)`. -/
def diracLpCPTFamily (m : ℝ) (n : ℕ) (u : ℂ) (hu : ‖u‖ = 1) :
    Lp ℂ 2 (prodMeasure (diracModeMeasure m) n) ≃ₗᵢ⋆[ℂ] Lp ℂ 2 (prodMeasure (diracModeMeasure m) n) where
  toFun f := (diracLpCPTRaw_memLp hu f).toLp _
  invFun f := (diracLpCPTRaw_memLp (u := star u) (by simpa using hu) f).toLp _
  map_add' f g := Lp.ext (by
    filter_upwards [(diracLpCPTRaw_memLp hu (f + g)).coeFn_toLp,
      Lp.coeFn_add ((diracLpCPTRaw_memLp hu f).toLp _) ((diracLpCPTRaw_memLp hu g).toLp _),
      (diracLpCPTRaw_memLp hu f).coeFn_toLp, (diracLpCPTRaw_memLp hu g).coeFn_toLp,
      (measurePreserving_diracModeFlipPi m n).quasiMeasurePreserving.ae (Lp.coeFn_add f g)] with x h12 ha h1 h2 hfg
    change ((diracLpCPTRaw_memLp hu (f + g)).toLp _) x = _
    rw [h12, ha, Pi.add_apply, h1, h2]; unfold diracLpCPTRaw; rw [hfg, Pi.add_apply, star_add, mul_add])
  map_smul' c f := Lp.ext (by
    filter_upwards [(diracLpCPTRaw_memLp hu (c • f)).coeFn_toLp,
      Lp.coeFn_smul ((starRingEnd ℂ) c) ((diracLpCPTRaw_memLp hu f).toLp _),
      (diracLpCPTRaw_memLp hu f).coeFn_toLp,
      (measurePreserving_diracModeFlipPi m n).quasiMeasurePreserving.ae (Lp.coeFn_smul c f)] with x h1 hs h2 hcf
    change ((diracLpCPTRaw_memLp hu (c • f)).toLp _) x = _
    rw [h1, hs, Pi.smul_apply, h2]; unfold diracLpCPTRaw
    rw [hcf, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Complex.star_def, map_mul]; ring)
  left_inv f := diracLpCPTRaw_comp_inv hu f
  right_inv f := by simpa only [star_star] using diracLpCPTRaw_comp_inv (u := star u) (by simpa using hu) f
  norm_map' f := by
    change ‖(diracLpCPTRaw_memLp hu f).toLp _‖ = ‖f‖; rw [Lp.norm_toLp, Lp.norm_def]
    refine congr_arg ENNReal.toReal ?_
    calc eLpNorm (diracLpCPTRaw u f) 2 (prodMeasure (diracModeMeasure m) n)
        = eLpNorm (fun x => f (diracModeFlipPi x)) 2 (prodMeasure (diracModeMeasure m) n) :=
          eLpNorm_congr_norm_ae (ae_of_all _ fun x => by
            unfold diracLpCPTRaw
            rw [norm_mul, norm_prod, Finset.prod_eq_one (fun k _ => norm_diracModeCPTPhase hu (x k).1), one_mul, norm_star])
      _ = eLpNorm f 2 (prodMeasure (diracModeMeasure m) n) :=
          eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) (measurePreserving_diracModeFlipPi m n)

lemma diracLpCPTFamily_coeFn (m : ℝ) (n : ℕ) (u : ℂ) (hu : ‖u‖ = 1)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) :
    (diracLpCPTFamily m n u hu f : (Fin n → DiracModeIdx) → ℂ) =ᵐ[prodMeasure (diracModeMeasure m) n]
      diracLpCPTRaw u f := (diracLpCPTRaw_memLp hu f).coeFn_toLp

private lemma star_permSign_false {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    star (permSign false σ) = permSign false σ := by
  simp only [permSign, Bool.false_eq_true, ↓reduceIte, Complex.star_def]
  exact_mod_cast (Complex.conj_ofReal ((Equiv.Perm.sign σ : ℤ) : ℝ))

private lemma diracLpCPTFamily_preserves_sector (m : ℝ) {n : ℕ} (u : ℂ) (hu : ‖u‖ = 1)
    (f : SectorLp (diracModeMeasure m) false n) :
    diracLpCPTFamily m n u hu f.1 ∈ SectorLp (diracModeMeasure m) false n := fun σ => Lp.ext (by
  have hflip : ∀ᵐ x ∂(prodMeasure (diracModeMeasure m) n),
      f.1 (diracModeFlipPi x ∘ σ) = permSign false σ * f.1 (diracModeFlipPi x) := by
    filter_upwards [(measurePreserving_diracModeFlipPi m n).quasiMeasurePreserving.ae (Lp.ext_iff.mp (f.2 σ)),
      (measurePreserving_diracModeFlipPi m n).quasiMeasurePreserving.ae (permComp_coeFn (diracModeMeasure m) σ f.1),
      (measurePreserving_diracModeFlipPi m n).quasiMeasurePreserving.ae (Lp.coeFn_smul (permSign false σ) f.1)]
      with x h1 h2 h3
    rw [← h2, h1, h3]; rfl
  filter_upwards [permComp_coeFn (diracModeMeasure m) σ (diracLpCPTFamily m n u hu f.1),
    (measurePreserving_perm (diracModeMeasure m) σ).quasiMeasurePreserving.ae (diracLpCPTFamily_coeFn m n u hu f.1),
    Lp.coeFn_smul (permSign false σ) (diracLpCPTFamily m n u hu f.1),
    diracLpCPTFamily_coeFn m n u hu f.1, hflip] with x h1 h2 h3 h4 h5
  simp only [permEquiv_apply] at h2
  rw [h1, h2, h3, Pi.smul_apply, h4, smul_eq_mul]; unfold diracLpCPTRaw
  have hprod : (∏ k : Fin n, diracModeCPTPhase u ((x ∘ σ) k).1) = ∏ k : Fin n, diracModeCPTPhase u (x k).1 :=
    Equiv.prod_comp σ fun k => diracModeCPTPhase u (x k).1
  rw [hprod, show diracModeFlipPi (x ∘ σ) = diracModeFlipPi x ∘ σ from rfl, h5, star_mul', star_permSign_false]; ring)

/-- Sectorwise antiunitary CPT equivalence on antisymmetric `n`-particle fermionic states. -/
def diracSectorCPTFamily (m : ℝ) (n : ℕ) (u : ℂ) (hu : ‖u‖ = 1) :
    SectorLp (diracModeMeasure m) false n ≃ₗᵢ⋆[ℂ] SectorLp (diracModeMeasure m) false n where
  toFun f := ⟨diracLpCPTFamily m n u hu f.1, diracLpCPTFamily_preserves_sector m u hu f⟩
  invFun f := ⟨diracLpCPTFamily m n (star u) (by simpa using hu) f.1,
    diracLpCPTFamily_preserves_sector m (star u) (by simpa using hu) f⟩
  map_add' f g := Subtype.ext (map_add (diracLpCPTFamily m n u hu) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smulₛₗ (diracLpCPTFamily m n u hu) c f.1)
  left_inv f := Subtype.ext ((diracLpCPTFamily m n u hu).left_inv f.1)
  right_inv f := Subtype.ext ((diracLpCPTFamily m n u hu).right_inv f.1)
  norm_map' f := (diracLpCPTFamily m n u hu).norm_map f.1

@[simp] lemma diracSectorCPTFamily_val (m : ℝ) (n : ℕ) (u : ℂ) (hu : ‖u‖ = 1)
    (f : SectorLp (diracModeMeasure m) false n) :
    (diracSectorCPTFamily m n u hu f).1 = diracLpCPTFamily m n u hu f.1 := rfl

lemma diracSectorCPTFamily_vac (m : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    diracSectorCPTFamily m 0 u hu (vacSector (diracModeMeasure m) false) = vacSector (diracModeMeasure m) false := by
  apply Subtype.ext; apply Lp.ext
  have hmem : MemLp (fun _ : Fin 0 → DiracModeIdx => (1 : ℂ)) 2 (prodMeasure (diracModeMeasure m) 0) :=
    memLp_const (1 : ℂ)
  filter_upwards [diracLpCPTFamily_coeFn m 0 u hu (vacSector (diracModeMeasure m) false).1,
    (measurePreserving_diracModeFlipPi m 0).quasiMeasurePreserving.ae hmem.coeFn_toLp,
    hmem.coeFn_toLp] with x h1 h2 h3
  change diracLpCPTFamily m 0 u hu (vacSector (diracModeMeasure m) false).1 x = (vacSector (diracModeMeasure m) false).1 x
  rw [h1]; unfold diracLpCPTRaw
  have h2' : (vacSector (diracModeMeasure m) false).1 (diracModeFlipPi x) = 1 := h2
  have h3' : (vacSector (diracModeMeasure m) false).1 x = 1 := h3
  rw [h2', h3']; simp

lemma diracSectorCPTFamily_I_sq (m : ℝ) (n : ℕ) (f : SectorLp (diracModeMeasure m) false n) :
    diracSectorCPTFamily m n I Complex.norm_I (diracSectorCPTFamily m n I Complex.norm_I f) =
      ((-1 : ℂ) ^ n) • f := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [diracLpCPTFamily_coeFn m n I Complex.norm_I (diracLpCPTFamily m n I Complex.norm_I f.1),
    (measurePreserving_diracModeFlipPi m n).quasiMeasurePreserving.ae (diracLpCPTFamily_coeFn m n I Complex.norm_I f.1),
    Lp.coeFn_smul ((-1 : ℂ) ^ n) f.1] with x h1 h2 h3
  change (diracLpCPTFamily m n I Complex.norm_I (diracLpCPTFamily m n I Complex.norm_I f.1)) x = (((-1 : ℂ) ^ n) • f.1) x
  rw [h1, h3, Pi.smul_apply, smul_eq_mul]; unfold diracLpCPTRaw; rw [h2]; unfold diracLpCPTRaw
  rw [diracModeFlipPi_involutive, star_mul', star_star, star_prod, ← mul_assoc, ← Finset.prod_mul_distrib]
  have hprod : (∏ k : Fin n, diracModeCPTPhase I (x k).1 * star (diracModeCPTPhase I (diracModeFlipPi x k).1)) =
      (-1 : ℂ) ^ n := by
    simp_rw [show ∀ k : Fin n, (diracModeFlipPi x k).1 = !(x k).1 from fun _ => rfl, diracModeCPTPhase_I_sq]; simp
  rw [hprod]

/-- Algebraic finite-particle domain CPT map on `FermionicFockDom m`. -/
def diracDomCPTFamily (m : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    FermionicFockDom m →ₛₗ[starRingEnd ℂ] FermionicFockDom m where
  toFun Φ := DFinsupp.mapRange (fun n => diracSectorCPTFamily m n u hu) (fun _ => map_zero _) Φ
  map_add' _ _ := DFinsupp.ext fun n => by simp only [DFinsupp.mapRange_apply, DFinsupp.add_apply, map_add]
  map_smul' _ _ := DFinsupp.ext fun n => by simp only [DFinsupp.mapRange_apply, DFinsupp.smul_apply, map_smulₛₗ]

@[simp] lemma diracDomCPTFamily_apply (m : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (Φ : FermionicFockDom m) (n : ℕ) :
    diracDomCPTFamily m u hu Φ n = diracSectorCPTFamily m n u hu (Φ n) :=
  DFinsupp.mapRange_apply (fun n => diracSectorCPTFamily m n u hu) (fun _ => map_zero _) Φ n

lemma diracDomCPTFamily_single (m : ℝ) (u : ℂ) (hu : ‖u‖ = 1) {n : ℕ}
    (f : SectorLp (diracModeMeasure m) false n) :
    diracDomCPTFamily m u hu (DFinsupp.single n f) = DFinsupp.single n (diracSectorCPTFamily m n u hu f) := by
  refine DFinsupp.ext fun k => ?_; rw [diracDomCPTFamily_apply]
  by_cases hk : k = n; · subst hk; simp
  · rw [DFinsupp.single_eq_of_ne hk, DFinsupp.single_eq_of_ne hk, map_zero]

lemma diracDomCPTFamily_vac (m : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    diracDomCPTFamily m u hu (diracVac m) = diracVac m := by
  unfold diracVac fockVac; rw [diracDomCPTFamily_single, diracSectorCPTFamily_vac]

private def freeDiracCPTFamily_fun (m : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (Ψ : FermionicFockHilbert m) :
    FermionicFockHilbert m :=
  ⟨fun n => diracSectorCPTFamily m n u hu (Ψ n), memℓp_gen (by
    simpa only [(diracSectorCPTFamily m _ u hu).norm_map] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp Ψ.2)⟩

/-- Unit-modulus family of antiunitary CPT isometric equivalences on `FermionicFockHilbert m`. -/
def freeDiracCPTFamily {m : ℝ} (_hm : 0 < m) (u : ℂ) (hu : ‖u‖ = 1) :
    FermionicFockHilbert m ≃ₗᵢ⋆[ℂ] FermionicFockHilbert m where
  toFun := freeDiracCPTFamily_fun m u hu
  invFun := freeDiracCPTFamily_fun m (star u) (by simpa using hu)
  map_add' Ψ Φ := lp.ext (funext fun n => map_add (diracSectorCPTFamily m n u hu) (Ψ n) (Φ n))
  map_smul' c Ψ := lp.ext (funext fun n => map_smulₛₗ (diracSectorCPTFamily m n u hu) c (Ψ n))
  left_inv Ψ := lp.ext (funext fun n => (diracSectorCPTFamily m n u hu).left_inv (Ψ n))
  right_inv Ψ := lp.ext (funext fun n => (diracSectorCPTFamily m n u hu).right_inv (Ψ n))
  norm_map' Ψ := by
    change ‖freeDiracCPTFamily_fun m u hu Ψ‖ = ‖Ψ‖
    have hsq : ‖freeDiracCPTFamily_fun m u hu Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      rw [fermionicFockHilbert_norm_sq_eq_tsum, fermionicFockHilbert_norm_sq_eq_tsum]
      exact tsum_congr fun n => by
        change ‖diracSectorCPTFamily m n u hu (Ψ n)‖ ^ 2 = ‖Ψ n‖ ^ 2; rw [(diracSectorCPTFamily m n u hu).norm_map]
    nlinarith [norm_nonneg (freeDiracCPTFamily_fun m u hu Ψ), norm_nonneg Ψ]

@[simp] lemma freeDiracCPTFamily_apply {m : ℝ} (hm : 0 < m) (u : ℂ) (hu : ‖u‖ = 1)
    (Ψ : FermionicFockHilbert m) (n : ℕ) :
    freeDiracCPTFamily hm u hu Ψ n = diracSectorCPTFamily m n u hu (Ψ n) := rfl
lemma freeDiracCPTFamily_embed {m : ℝ} (hm : 0 < m) (u : ℂ) (hu : ‖u‖ = 1) (Φ : FermionicFockDom m) :
    freeDiracCPTFamily hm u hu (fermionicDomEmbed m Φ) = fermionicDomEmbed m (diracDomCPTFamily m u hu Φ) :=
  lp.ext (funext fun _ => rfl)
theorem freeDiracCPTFamily_vac {m : ℝ} (hm : 0 < m) (u : ℂ) (hu : ‖u‖ = 1) :
    freeDiracCPTFamily hm u hu (fermionicFockVac m) = fermionicFockVac m := by
  change freeDiracCPTFamily hm u hu (fermionicDomEmbed m (diracVac m)) = fermionicDomEmbed m (diracVac m)
  rw [freeDiracCPTFamily_embed, diracDomCPTFamily_vac]
theorem freeDiracCPTFamily_mem_domain {m : ℝ} (hm : 0 < m) (u : ℂ) (hu : ‖u‖ = 1)
    {ψ : FermionicFockHilbert m} (hψ : ψ ∈ fermionicFockDomain m) :
    freeDiracCPTFamily hm u hu ψ ∈ fermionicFockDomain m := by
  rcases hψ with ⟨Φ, rfl⟩; exact ⟨diracDomCPTFamily m u hu Φ, (freeDiracCPTFamily_embed hm u hu Φ).symm⟩

private def fermionParityFun (m : ℝ) (Ψ : FermionicFockHilbert m) : FermionicFockHilbert m :=
  ⟨fun n => ((-1 : ℂ) ^ n) • Ψ n, memℓp_gen (by
    have hnorm (n : ℕ) : ‖((-1 : ℂ) ^ n) • Ψ n‖ = ‖Ψ n‖ := by rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    simpa only [hnorm] using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp Ψ.2)⟩

/-- Unitary fermion-number parity operator `(-1)^F` on `FermionicFockHilbert m`. -/
def fermionParityOp (m : ℝ) : FermionicFockHilbert m →ₗᵢ[ℂ] FermionicFockHilbert m where
  toLinearMap :=
    { toFun := fermionParityFun m
      map_add' := fun Ψ Φ => lp.ext (funext fun n => smul_add ((-1 : ℂ) ^ n) (Ψ n) (Φ n))
      map_smul' := fun c Ψ => lp.ext (funext fun n => by
        change ((-1 : ℂ) ^ n) • (c • Ψ n) = c • (((-1 : ℂ) ^ n) • Ψ n); exact smul_comm _ _ _) }
  norm_map' Ψ := by
    change ‖fermionParityFun m Ψ‖ = ‖Ψ‖
    have hsq : ‖fermionParityFun m Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      rw [fermionicFockHilbert_norm_sq_eq_tsum, fermionicFockHilbert_norm_sq_eq_tsum]
      exact tsum_congr fun n => by
        change ‖((-1 : ℂ) ^ n) • Ψ n‖ ^ 2 = ‖Ψ n‖ ^ 2; rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    nlinarith [norm_nonneg (fermionParityFun m Ψ), norm_nonneg Ψ]

@[simp] lemma fermionParityOp_apply (m : ℝ) (Ψ : FermionicFockHilbert m) (n : ℕ) :
    fermionParityOp m Ψ n = ((-1 : ℂ) ^ n) • Ψ n := rfl
lemma fermionParityOp_involutive (m : ℝ) (Ψ : FermionicFockHilbert m) :
    fermionParityOp m (fermionParityOp m Ψ) = Ψ :=
  lp.ext (funext fun n => by
    change ((-1 : ℂ) ^ n) • (((-1 : ℂ) ^ n) • Ψ n) = Ψ n; rw [smul_smul, ← mul_pow]; simp)

/-- **Genuine Antiunitary CPT Operator `Θ` on the Full Fermionic Fock Space `FermionicFockHilbert m`.**
Canonical spin-1/2 realization (`u = I`) satisfying `Θ² = (-1)^F` and `S_CPT = i γ₅`. -/
def freeDiracCPT {m : ℝ} (hm : 0 < m) : FermionicFockHilbert m ≃ₗᵢ⋆[ℂ] FermionicFockHilbert m :=
  freeDiracCPTFamily hm I Complex.norm_I

theorem freeDiracCPT_smul {m : ℝ} (hm : 0 < m) (c : ℂ) (ψ : FermionicFockHilbert m) :
    freeDiracCPT hm (c • ψ) = star c • freeDiracCPT hm ψ := map_smulₛₗ (freeDiracCPT hm) c ψ
theorem freeDiracCPT_add {m : ℝ} (hm : 0 < m) (ψ χ : FermionicFockHilbert m) :
    freeDiracCPT hm (ψ + χ) = freeDiracCPT hm ψ + freeDiracCPT hm χ := map_add (freeDiracCPT hm) ψ χ
theorem freeDiracCPT_inner {m : ℝ} (hm : 0 < m) (ψ χ : FermionicFockHilbert m) :
    ⟪freeDiracCPT hm ψ, freeDiracCPT hm χ⟫_ℂ = ⟪χ, ψ⟫_ℂ := antiunitary_inner (freeDiracCPT hm) ψ χ
theorem freeDiracCPT_norm {m : ℝ} (hm : 0 < m) (ψ : FermionicFockHilbert m) :
    ‖freeDiracCPT hm ψ‖ = ‖ψ‖ := (freeDiracCPT hm).norm_map ψ
theorem freeDiracCPT_vac {m : ℝ} (hm : 0 < m) :
    freeDiracCPT hm (fermionicFockVac m) = fermionicFockVac m := freeDiracCPTFamily_vac hm I Complex.norm_I
theorem freeDiracCPT_mem_domain {m : ℝ} (hm : 0 < m) {ψ : FermionicFockHilbert m}
    (hψ : ψ ∈ fermionicFockDomain m) : freeDiracCPT hm ψ ∈ fermionicFockDomain m :=
  freeDiracCPTFamily_mem_domain hm I Complex.norm_I hψ

/-- **Exact Spin-1/2 CPT Squaring Law `Θ² = (-1)^F`:**
`freeDiracCPT hm (freeDiracCPT hm ψ) = fermionParityOp m ψ` on the entire fermionic Fock space. -/
theorem freeDiracCPT_sq_eq_fermionParity {m : ℝ} (hm : 0 < m) (ψ : FermionicFockHilbert m) :
    freeDiracCPT hm (freeDiracCPT hm ψ) = fermionParityOp m ψ :=
  lp.ext (funext fun n => diracSectorCPTFamily_I_sq m n (ψ n))

theorem freeDiracCPT_pow_four {m : ℝ} (hm : 0 < m) (ψ : FermionicFockHilbert m) :
    freeDiracCPT hm (freeDiracCPT hm (freeDiracCPT hm (freeDiracCPT hm ψ))) = ψ := by
  rw [freeDiracCPT_sq_eq_fermionParity, freeDiracCPT_sq_eq_fermionParity, fermionParityOp_involutive]

/-! ### Section 2: Exact Poincaré CPT Covariance on `FermionicFockHilbert m` -/

private lemma star_diracFockPhase_flip {m : ℝ} (hm : 0 < m) {n : ℕ} (a : Momentum)
    (x : Fin n → DiracModeIdx) :
    star (diracFockPhase hm a (diracModeFlipPi x)) = diracFockPhase hm (-a) x := by
  unfold diracFockPhase; rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have htot : totalDiracFourMom hm (diracModeFlipPi x) = totalDiracFourMom hm x := rfl
  have hneg : minkDot (-a) (totalDiracFourMom hm x) = -minkDot a (totalDiracFourMom hm x) := by simp [minkDot]; ring
  rw [htot, hneg]; push_cast; ring

private lemma star_wignerSpinHalfMat_not (b : Bool) (W : SU2) (s s' : Fin 2) :
    star (wignerSpinHalfMat (!b) W s s') = wignerSpinHalfMat b W s s' := by
  cases b <;> simp [wignerSpinHalfMat]

private lemma diracLpCPTFamily_diracLpUnitary {m : ℝ} (hm : 0 < m) (n : ℕ) (u : ℂ) (hu : ‖u‖ = 1)
    (a : Momentum) (A : SL2C) (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) :
    diracLpCPTFamily m n u hu (diracLpUnitary hm n ⟨A, a⟩ f) =
      diracLpUnitary hm n ⟨A, -a⟩ (diracLpCPTFamily m n u hu f) := by
  apply Lp.ext
  have hshift (τ : Fin n → Fin 2) : ∀ᵐ x ∂(prodMeasure (diracModeMeasure m) n),
      diracLpCPTFamily m n u hu f (diracModeShiftPi hm A⁻¹ τ x) =
        diracLpCPTRaw u f (diracModeShiftPi hm A⁻¹ τ x) :=
    (measurePreserving_diracModeShiftPi hm n A⁻¹ τ).quasiMeasurePreserving.ae (diracLpCPTFamily_coeFn m n u hu f)
  filter_upwards [diracLpCPTFamily_coeFn m n u hu (diracLpUnitary hm n ⟨A, a⟩ f),
    (measurePreserving_diracModeFlipPi m n).quasiMeasurePreserving.ae (diracLpUnitary_coeFn hm n ⟨A, a⟩ f),
    diracLpUnitary_coeFn hm n ⟨A, -a⟩ (diracLpCPTFamily m n u hu f), ae_all_iff.mpr hshift] with x h1 h2 h3 h4
  rw [h1, h3]; unfold diracLpCPTRaw; rw [h2]; unfold diracLpUnitaryRaw
  have h4' (s' : Fin n → Fin 2) :
      diracLpCPTFamily m n u hu f (fun k => ((x k).1, s' k, boostSpatial hm A⁻¹ (x k).2.2)) =
        (∏ k : Fin n, diracModeCPTPhase u (x k).1) *
          star (f (fun k => (!(x k).1, s' k, boostSpatial hm A⁻¹ (x k).2.2))) := by
    have hxeq : diracModeShiftPi hm A⁻¹ (fun k => s' k - (x k).2.1) x =
        fun k => ((x k).1, s' k, boostSpatial hm A⁻¹ (x k).2.2) :=
      funext fun k => by simp [diracModeShiftPi, diracModeShift]
    have h := h4 (fun k => s' k - (x k).2.1); rw [hxeq] at h; exact h
  simp_rw [h4']
  change (∏ k : Fin n, diracModeCPTPhase u (x k).1) *
      star (diracFockPhase hm a (diracModeFlipPi x) *
        ∑ s' : Fin n → Fin 2, (∏ k : Fin n, wignerSpinHalfMat (!(x k).1) (diracWignerRot hm A (x k).2.2) (x k).2.1 (s' k)) *
          f (fun k => (!(x k).1, s' k, boostSpatial hm A⁻¹ (x k).2.2))) = _
  rw [star_mul', star_diracFockPhase_flip hm a x, star_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [star_mul', star_prod]
  have hw : (∏ k : Fin n, star (wignerSpinHalfMat (!(x k).1) (diracWignerRot hm A (x k).2.2) (x k).2.1 (s' k))) =
      ∏ k : Fin n, wignerSpinHalfMat (x k).1 (diracWignerRot hm A (x k).2.2) (x k).2.1 (s' k) :=
    Finset.prod_congr rfl fun k _ => star_wignerSpinHalfMat_not (x k).1 _ _ _
  rw [hw]; ring

/-- Exact Poincaré CPT covariance for the antiunitary CPT family on `FermionicFockHilbert m`. -/
theorem freeDiracCPTFamily_poincare_covariant {m : ℝ} (hm : 0 < m) (u : ℂ) (hu : ‖u‖ = 1)
    (a : Momentum) (A : SL2C) (ψ : FermionicFockHilbert m) :
    freeDiracCPTFamily hm u hu (fermionicFockPoincareRep hm ⟨A, a⟩ ψ) =
      fermionicFockPoincareRep hm ⟨A, -a⟩ (freeDiracCPTFamily hm u hu ψ) :=
  lp.ext (funext fun n => Subtype.ext (diracLpCPTFamily_diracLpUnitary hm n u hu a A (ψ n).1))

/-- **Exact Poincaré CPT Covariance on `FermionicFockHilbert m`:**
`Θ (U ⟨A, a⟩ ψ) = U ⟨A, -a⟩ (Θ ψ)` for all `a : Momentum`, `A : SL2C`, and `ψ : FermionicFockHilbert m`. -/
theorem freeDiracCPT_poincare_covariant {m : ℝ} (hm : 0 < m) (a : Momentum) (A : SL2C)
    (ψ : FermionicFockHilbert m) :
    freeDiracCPT hm (fermionicFockPoincareRep hm ⟨A, a⟩ ψ) =
      fermionicFockPoincareRep hm ⟨A, -a⟩ (freeDiracCPT hm ψ) :=
  freeDiracCPTFamily_poincare_covariant hm I Complex.norm_I a A ψ

theorem freeDiracCPT_poincare_covariant' {m : ℝ} (hm : 0 < m) (g : PoincareCover)
    (ψ : FermionicFockHilbert m) :
    freeDiracCPT hm ((freeDiracWightmanField hm).U g ψ) =
      (freeDiracWightmanField hm).U ⟨g.rot, -g.trans⟩ (freeDiracCPT hm ψ) := by
  rcases g with ⟨A, a⟩; exact freeDiracCPT_poincare_covariant hm a A ψ

/-! ### Section 3: Dirac CPT Matrix `i γ₅`, Spinor Intertwining, & CAR Intertwining -/

/-- Explicit 4D Dirac CPT spinor matrix `S_CPT = i γ₅` and its Hermitian adjoint `-i γ₅`. -/
def diracCPTMat : Matrix (Fin 4) (Fin 4) ℂ := I • gamma5
def diracCPTMatAdj : Matrix (Fin 4) (Fin 4) ℂ := (-I) • gamma5

lemma gamma5_real_entry (α β : Fin 4) : star (gamma5 α β) = gamma5 α β := by
  fin_cases α <;> fin_cases β <;> simp [gamma5_eq_block4, block4]

lemma diracCPTMat_conjTranspose : diracCPTMatᴴ = diracCPTMatAdj := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracCPTMat, diracCPTMatAdj, gamma5_eq_block4, block4]

lemma diracCPTMat_sq : diracCPTMat * diracCPTMat = -1 := by
  unfold diracCPTMat; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, gamma5_sq, neg_one_smul]

lemma diracCPTMat_unitary : diracCPTMatᴴ * diracCPTMat = 1 := by
  rw [diracCPTMat_conjTranspose]; unfold diracCPTMat diracCPTMatAdj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, gamma5_sq]

lemma diracCPTMat_comm_diracSpinor (A : SL2C) :
    diracCPTMat * diracSpinorMat A = diracSpinorMat A * diracCPTMat := by
  unfold diracCPTMat; rw [Matrix.smul_mul, Matrix.mul_smul, diracSpinor_comm_gamma5]

lemma diracCPTMat_conj_gamma (μ : Fin 4) :
    diracCPTMat * diracGamma μ * diracCPTMatᴴ = -diracGamma μ := by
  rw [diracCPTMat_conjTranspose]; unfold diracCPTMat diracCPTMatAdj
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  simpa only [gamma5_inv] using cpt_conj_gamma μ

lemma gamma5_mul_diracUMat {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    gamma5 * diracUMat hm q = -diracVMat hm q := by
  unfold diracUMat diracVMat
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← diracSpinor_comm_gamma5, Matrix.mul_assoc, ← smul_neg, ← Matrix.mul_neg]
  congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [gamma5_eq_block4, block4, Matrix.mul_apply, Fin.sum_univ_four]

lemma gamma5_mul_diracVMat {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    gamma5 * diracVMat hm q = -diracUMat hm q := by
  calc gamma5 * diracVMat hm q = -(gamma5 * (gamma5 * diracUMat hm q)) := by rw [gamma5_mul_diracUMat, Matrix.mul_neg, neg_neg]
    _ = -((gamma5 * gamma5) * diracUMat hm q) := by rw [Matrix.mul_assoc]
    _ = -diracUMat hm q := by rw [gamma5_sq, Matrix.one_mul]

lemma sum_gamma5_uSpinor {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) (s : Fin 2) (α : Fin 4) :
    ∑ β : Fin 4, gamma5 α β * uSpinor hm q s β = -vSpinor hm q s α := by
  simpa [uSpinor, vSpinor, Matrix.mul_apply] using
    congr_fun (congr_fun (gamma5_mul_diracUMat hm q) α) ⟨s.val, by omega⟩

lemma sum_gamma5_vSpinor {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) (s : Fin 2) (α : Fin 4) :
    ∑ β : Fin 4, gamma5 α β * vSpinor hm q s β = -uSpinor hm q s α := by
  simpa [uSpinor, vSpinor, Matrix.mul_apply] using
    congr_fun (congr_fun (gamma5_mul_diracVMat hm q) α) ⟨s.val, by omega⟩

private def fin1DiracLpEquiv (m : ℝ) :
    Lp ℂ 2 (diracModeMeasure m) ≃ₗᵢ[ℂ] Lp ℂ 2 (prodMeasure (diracModeMeasure m) 1) where
  toLinearMap := (Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv (mp_fin1DiracEquiv m)).toLinearMap
  invFun := Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm
  left_inv f := Lp.ext (by
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving fin1DiracEquiv (mp_fin1DiracEquiv m) f) (mp_fin1DiracEquiv m).symm,
      (mp_fin1DiracEquiv m).symm.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f (mp_fin1DiracEquiv m))]
      with x h1 h2
    change (Lp.compMeasurePreserving fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm
      (Lp.compMeasurePreserving fin1DiracEquiv (mp_fin1DiracEquiv m) f)) x = f x
    rw [h1, Function.comp_apply, h2, Function.comp_apply, fin1DiracEquiv.apply_symm_apply])
  right_inv f := Lp.ext (by
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm f) (mp_fin1DiracEquiv m),
      (mp_fin1DiracEquiv m).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f (mp_fin1DiracEquiv m).symm)]
      with x h1 h2
    change (Lp.compMeasurePreserving fin1DiracEquiv (mp_fin1DiracEquiv m)
      (Lp.compMeasurePreserving fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm f)) x = f x
    rw [h1, Function.comp_apply, h2, Function.comp_apply, fin1DiracEquiv.symm_apply_apply])
  norm_map' f := (Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv (mp_fin1DiracEquiv m)).norm_map f

/-- 1-particle antiunitary CPT operator on `Lp ℂ 2 (diracModeMeasure m)` via `fin1DiracEquiv`. -/
def diracOneParticleCPTFamily (m : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    Lp ℂ 2 (diracModeMeasure m) ≃ₗᵢ⋆[ℂ] Lp ℂ 2 (diracModeMeasure m) :=
  (fin1DiracLpEquiv m).trans ((diracLpCPTFamily m 1 u hu).trans (fin1DiracLpEquiv m).symm)

lemma diracOneParticleCPTFamily_coeFn (m : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    (diracOneParticleCPTFamily m u hu ψ : DiracModeIdx → ℂ) =ᵐ[diracModeMeasure m]
      fun x => diracModeCPTPhase u x.1 * star (ψ (diracModeFlip x)) := by
  let ψ1 := Lp.compMeasurePreserving fin1DiracEquiv (mp_fin1DiracEquiv m) ψ
  filter_upwards [Lp.coeFn_compMeasurePreserving (diracLpCPTFamily m 1 u hu ψ1) (mp_fin1DiracEquiv m).symm,
    (mp_fin1DiracEquiv m).symm.quasiMeasurePreserving.ae (diracLpCPTFamily_coeFn m 1 u hu ψ1),
    (measurePreserving_diracModeFlip m).quasiMeasurePreserving.ae
      ((mp_fin1DiracEquiv m).symm.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving ψ (mp_fin1DiracEquiv m)))]
    with x h1 h2 h3
  change (Lp.compMeasurePreserving fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm (diracLpCPTFamily m 1 u hu ψ1)) x = _
  rw [h1, Function.comp_apply, h2]; unfold diracLpCPTRaw
  have hflip : diracModeFlipPi (fin1DiracEquiv.symm x) = fin1DiracEquiv.symm (diracModeFlip x) := rfl
  rw [hflip, Finset.univ_unique, Finset.prod_singleton]
  have h3' : ψ1 (fin1DiracEquiv.symm (diracModeFlip x)) = ψ (diracModeFlip x) := by
    simpa only [Function.comp_apply, fin1DiracEquiv.apply_symm_apply] using h3
  rw [h3']; rfl

lemma diracSectorCPTFamily_createSector (m : ℝ) {n : ℕ} (u : ℂ) (hu : ‖u‖ = 1)
    (ψ : Lp ℂ 2 (diracModeMeasure m)) (f : SectorLp (diracModeMeasure m) false n) :
    diracSectorCPTFamily m (n + 1) u hu (createSector (diracModeMeasure m) false ψ f) =
      createSector (diracModeMeasure m) false (diracOneParticleCPTFamily m u hu ψ)
        (diracSectorCPTFamily m n u hu f) := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [diracLpCPTFamily_coeFn m (n + 1) u hu (createSector (diracModeMeasure m) false ψ f).1,
    (measurePreserving_diracModeFlipPi m (n + 1)).quasiMeasurePreserving.ae (createSector_coeFn_fermi ψ f),
    createSector_coeFn_fermi (diracOneParticleCPTFamily m u hu ψ) (diracSectorCPTFamily m n u hu f),
    ae_all_iff.mpr fun k : Fin (n + 1) => (qmp_eval_fermi m k).ae (diracOneParticleCPTFamily_coeFn m u hu ψ),
    ae_all_iff.mpr fun k : Fin (n + 1) => (qmp_succAbove_fermi m k).ae (diracLpCPTFamily_coeFn m n u hu f.1)]
    with x h1 h2 h3 hψ hf
  change (diracLpCPTFamily m (n + 1) u hu (createSector (diracModeMeasure m) false ψ f).1) x =
    (createSector (diracModeMeasure m) false (diracOneParticleCPTFamily m u hu ψ) (diracSectorCPTFamily m n u hu f)).1 x
  rw [h1, h3]; unfold diracLpCPTRaw; rw [h2]; unfold createRaw
  rw [Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, map_sum, ← mul_assoc, mul_comm (∏ j : Fin (n + 1), _),
    mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  have hψk : diracOneParticleCPTFamily m u hu ψ (x k) = diracModeCPTPhase u (x k).1 * star (ψ (diracModeFlip (x k))) := hψ k
  have hfk : (diracSectorCPTFamily m n u hu f).1 (x ∘ k.succAbove) =
      (∏ i : Fin n, diracModeCPTPhase u (x (k.succAbove i)).1) * star (f.1 (diracModeFlipPi (x ∘ k.succAbove))) := hf k
  rw [hψk, hfk, Fin.prod_univ_succAbove _ k, map_mul, map_mul, map_pow, ← Complex.star_def, star_statSign]
  change (diracModeCPTPhase u (x k).1 * ∏ i : Fin n, diracModeCPTPhase u (x (k.succAbove i)).1) *
      (statSign false ^ k.val * star (ψ (diracModeFlip (x k))) * star (f.1 (diracModeFlipPi (x ∘ k.succAbove)))) = _
  ring

lemma diracSectorCPTFamily_annihilSector (m : ℝ) {n : ℕ} (u : ℂ) (hu : ‖u‖ = 1)
    (ψ : Lp ℂ 2 (diracModeMeasure m)) (g : SectorLp (diracModeMeasure m) false (n + 1)) :
    diracSectorCPTFamily m n u hu (annihilSector (diracModeMeasure m) false ψ g) =
      annihilSector (diracModeMeasure m) false (diracOneParticleCPTFamily m u hu ψ)
        (diracSectorCPTFamily m (n + 1) u hu g) := by
  refine ext_inner_left ℂ fun h => ?_
  let T := diracSectorCPTFamily m n u hu; let T' := diracSectorCPTFamily m (n + 1) u hu
  have h1 : ⟪h, T (annihilSector (diracModeMeasure m) false ψ g)⟫_ℂ =
      ⟪annihilSector (diracModeMeasure m) false ψ g, T.symm h⟫_ℂ := by
    conv_lhs => rw [← T.apply_symm_apply h]; exact antiunitary_inner T _ _
  have h2 : ⟪annihilSector (diracModeMeasure m) false ψ g, T.symm h⟫_ℂ =
      ⟪g, createSector (diracModeMeasure m) false ψ (T.symm h)⟫_ℂ := by
    rw [← inner_conj_symm, ← inner_conj_symm (x := g)]
    exact congr_arg (starRingEnd ℂ) (inner_createSector_left (diracModeMeasure m) false ψ (T.symm h) g).symm
  have h3 : ⟪g, createSector (diracModeMeasure m) false ψ (T.symm h)⟫_ℂ =
      ⟪T' (createSector (diracModeMeasure m) false ψ (T.symm h)), T' g⟫_ℂ := (antiunitary_inner T' _ _).symm
  rw [h1, h2, h3, diracSectorCPTFamily_createSector, T.apply_symm_apply]
  exact inner_createSector_left (diracModeMeasure m) false (diracOneParticleCPTFamily m u hu ψ) h (T' g)

lemma diracDomCPTFamily_fermiCreate (m : ℝ) (u : ℂ) (hu : ‖u‖ = 1)
    (ψ : Lp ℂ 2 (diracModeMeasure m)) (Φ : FermionicFockDom m) :
    diracDomCPTFamily m u hu (fermiCreate m ψ Φ) =
      fermiCreate m (diracOneParticleCPTFamily m u hu ψ) (diracDomCPTFamily m u hu Φ) := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ _ _ ih => simp only [map_add, ih, diracDomCPTFamily_single, createOp_single, diracSectorCPTFamily_createSector]

lemma diracDomCPTFamily_fermiAnnihil (m : ℝ) (u : ℂ) (hu : ‖u‖ = 1)
    (ψ : Lp ℂ 2 (diracModeMeasure m)) (Φ : FermionicFockDom m) :
    diracDomCPTFamily m u hu (fermiAnnihil m ψ Φ) =
      fermiAnnihil m (diracOneParticleCPTFamily m u hu ψ) (diracDomCPTFamily m u hu Φ) := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ _ _ ih =>
    cases n with
    | zero => simp only [map_add, ih, diracDomCPTFamily_single, annihilOp_single_zero, map_zero]
    | succ k => simp only [map_add, ih, diracDomCPTFamily_single, annihilOp_single_succ, diracSectorCPTFamily_annihilSector]

end
end SymmetryPhysics.Spacetime.Wightman
