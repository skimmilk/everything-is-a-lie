/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterBlockDef

/-!
# Flavor / `G_refl` Symmetries of `blockMat` & Rank-1 Scalar Pullout

Proves that the innermost touching block kernel `blockMat rp S₀ a b β κ f' f` is flavor-diagonal
(`blockMat_off_flavor`), flavor-independent (`blockMat_diag_const`), and `G_refl`-commuting
(`commSpin12_blockMat`), and applies `spin_sandwich_pullout` to prove `blockOpG_eq_pullout`.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Grassmann
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.FradkinShenkerSUN MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

section InnermostBlockPullout
variable {L : Fin 4 → ℕ} {Nf N : ℕ}

/-! ### 3. Flavor `U(1)`, Flavor-Swap & `G_refl` Symmetries of `blockMat` -/

private def flavorAut (σf : Equiv.Perm (Fin Nf)) (ph : Fin Nf → ℂ) :
    Grassmann (2 * nQ L Nf N) →ₐ[ℂ] Grassmann (2 * nQ L Nf N) :=
  monomialPairAut
    ((qcdEquiv L Nf N).symm.trans ((Equiv.prodCongr (Equiv.refl (Site4D L))
      (Equiv.prodCongr σf (Equiv.refl (Fin 4 × Fin N)))).trans (qcdEquiv L Nf N)))
    (fun i => ph ((qcdEquiv L Nf N).symm i).2.1)

private lemma flavorAut_qBar (σf : Equiv.Perm (Fin Nf)) (ph : Fin Nf → ℂ) (x : Site4D L) (f : Fin Nf) (α : Fin 4) (a : Fin N) :
    flavorAut (L := L) (N := N) σf ph (qBar x f α a) = ph f • qBar x (σf f) α a := by
  unfold flavorAut qBar; rw [monomialPairAut_psiBar]; simp

private lemma flavorAut_qPsi (σf : Equiv.Perm (Fin Nf)) (ph : Fin Nf → ℂ) (x : Site4D L) (f : Fin Nf) (α : Fin 4) (a : Fin N) :
    flavorAut (L := L) (N := N) σf ph (qPsi x f α a) = star (ph f) • qPsi x (σf f) α a := by
  unfold flavorAut qPsi; rw [monomialPairAut_psi]; simp

private lemma flavorAut_massAll (σf : Equiv.Perm (Fin Nf)) (ph : Fin Nf → ℂ) (hph : ∀ f, ph f * star (ph f) = 1) :
    flavorAut (L := L) (N := N) σf ph (massAll L Nf N) = massAll L Nf N := by
  unfold massAll massOn massAt
  simp only [map_sum, map_mul, flavorAut_qBar, flavorAut_qPsi, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  refine Finset.sum_congr rfl fun x _ => Fintype.sum_equiv σf _ _ fun f =>
    Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun a _ => by
      rw [mul_comm (star (ph f)) (ph f), hph f, one_smul]

private lemma flavorAut_fwdHopG (σf : Equiv.Perm (Fin Nf)) (ph : Fin Nf → ℂ) (hph : ∀ f, ph f * star (ph f) = 1)
    (e : Link4D L) (u : CompactSU N) (κ : ℝ) :
    flavorAut (L := L) (N := N) σf ph (fwdHopG (Nf := Nf) e u κ) = fwdHopG (Nf := Nf) e u κ := by
  unfold fwdHopG
  simp only [map_sum, map_smul, map_mul, flavorAut_qBar, flavorAut_qPsi, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  exact Fintype.sum_equiv σf _ _ fun f => Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      congr 1; calc _ = (-(κ : ℂ) * stepSpinMat (e.1, false) α β * u.1 a b) * (ph f * star (ph f)) := by ring
        _ = _ := by rw [hph f, mul_one]

private lemma flavorAut_bwdHopG (σf : Equiv.Perm (Fin Nf)) (ph : Fin Nf → ℂ) (hph : ∀ f, ph f * star (ph f) = 1)
    (e : Link4D L) (u : CompactSU N) (κ : ℝ) :
    flavorAut (L := L) (N := N) σf ph (bwdHopG (Nf := Nf) e u κ) = bwdHopG (Nf := Nf) e u κ := by
  unfold bwdHopG
  simp only [map_sum, map_smul, map_mul, flavorAut_qBar, flavorAut_qPsi, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  exact Fintype.sum_equiv σf _ _ fun f => Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      congr 1; calc _ = (-(κ : ℂ) * stepSpinMat (e.1, true) α β * star u.1 a b) * (ph f * star (ph f)) := by ring
        _ = _ := by rw [hph f, mul_one]

private lemma flavorAut_prod_even {ι : Type*} [DecidableEq ι]
    (σf : Equiv.Perm (Fin Nf)) (ph : Fin Nf → ℂ)
    (s : Finset ι) (F : ι → EvenGrassmann (2 * nQ L Nf N))
    (h : ∀ i ∈ s, flavorAut (L := L) (N := N) σf ph (F i).1 = (F i).1) :
    flavorAut (L := L) (N := N) σf ph (∏ i ∈ s, F i).1 = (∏ i ∈ s, F i).1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, EvenGrassmann.val_mul, map_mul,
      h i (Finset.mem_insert_self i s), ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

private lemma flavorAut_num_inner (σf : Equiv.Perm (Fin Nf)) (ph : Fin Nf → ℂ) (hph : ∀ f, ph f * star (ph f) = 1)
    (rp : RectParams L) (S₀ : Finset (OrbitAtom L)) (a b : ℕ) (U : Config4D N L) (β κ : ℝ) :
    flavorAut (L := L) (N := N) σf ph (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1 =
      (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1 := by
  have hlink : ∀ e, flavorAut (L := L) (N := N) σf ph (linkHoppingG (Nf := Nf) e (U e) κ) = linkHoppingG (Nf := Nf) e (U e) κ := fun e => by
    rw [linkHoppingG, map_add, flavorAut_fwdHopG σf ph hph, flavorAut_bwdHopG σf ph hph]
  have hbare : ∀ k, flavorAut (L := L) (N := N) σf ph (bareOppG (Nf := Nf) rp k (U (rectLinkAt rp k)) κ) =
      bareOppG (Nf := Nf) rp k (U (rectLinkAt rp k)) κ := fun k => by
    unfold bareOppG; split_ifs; exact flavorAut_bwdHopG σf ph hph _ _ _; exact flavorAut_fwdHopG σf ph hph _ _ _
  have hgExp : ∀ x, flavorAut (L := L) (N := N) σf ph (gExp x) = gExp (flavorAut σf ph x) := fun x =>
    monomialPairAut_gExp _ _ x
  have h1 := flavorAut_prod_even σf ph (S₀ \ onLoopAtoms rp)
    (fun x => bulkAtomWeightE (Nf := Nf) x U β κ) fun x _ => by
      cases x with
      | inl o_p => rw [bulkAtomWeightE_inl_val, map_smul, map_one]
      | inr o_l =>
        rw [bulkAtomWeightE_inr_val, linkOrbitWeightE_val, map_sub, map_one, hgExp, map_sum]
        exact congrArg (fun x => gExp x - 1) (Finset.sum_congr rfl fun e _ => hlink e)
  have h2 := flavorAut_prod_even σf ph
    ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ plaqAtomLinks S₀)
    (fun k => EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ)) fun k _ => by
      change flavorAut (L := L) (N := N) σf ph (gExp (linkHoppingG (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ)) =
        gExp (linkHoppingG (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ)
      rw [hgExp, hlink]
  have h3 := flavorAut_prod_even σf ph
    ((Finset.univ : Finset (Fin rp.perim)).filter fun k => onLoopAtom rp k ∈ S₀)
    (fun k => remLoopE (Nf := Nf) rp k (U (rectLinkAt rp k)) κ) fun k _ => by
      change flavorAut (L := L) (N := N) σf ph (gExp (linkHoppingG (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ) -
        bareOppG (Nf := Nf) rp k (U (rectLinkAt rp k)) κ) =
        gExp (linkHoppingG (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ) -
        bareOppG (Nf := Nf) rp k (U (rectLinkAt rp k)) κ
      rw [map_sub, hgExp, hlink, hbare]
  have h4 := flavorAut_prod_even σf ph
    ((Finset.Ico a b).filter fun j => rectLinkAt rp (rectIdx rp j) ∉ polymerLinks S₀)
    (fun j => bareOppE (Nf := Nf) rp (rectIdx rp j) (U (rectLinkAt rp (rectIdx rp j))) κ) fun j _ => hbare _
  rw [EvenGrassmann.val_mul, map_mul]
  unfold numWeightE innerBareE
  rw [EvenGrassmann.val_mul, EvenGrassmann.val_mul, map_mul, map_mul, h1, h2, h3, h4]

private lemma blockMat_flavor_symm (σf : Equiv.Perm (Fin Nf)) (ph : Fin Nf → ℂ) (hph : ∀ f, ph f * star (ph f) = 1)
    (rp : RectParams L) (S₀ : Finset (OrbitAtom L)) (a b : ℕ) (β κ : ℝ) (f' f : Fin Nf) (γ δ : Fin 4) :
    blockMat (N := N) rp S₀ a b β κ f' f γ δ = (star (ph f') * ph f) * blockMat (N := N) rp S₀ a b β κ (σf f') (σf f) γ δ := by
  unfold blockMat; simp only [Matrix.of_apply]
  rw [show (star (ph f') * ph f) * (((1 : ℂ) / (N : ℂ)) ^ 2 * (κ : ℂ) ^ 2 * _) =
      ((1 : ℂ) / (N : ℂ)) ^ 2 * (κ : ℂ) ^ 2 * ∑ c_a : Fin N, ∑ c_b : Fin N,
        (star (ph f') * ph f) * berezinInt (gIntCfg N fun U : Config4D N L =>
          gExp (massAll L Nf N) * (qPsi (rectVertAt rp (rectIdx rp b)) (σf f') γ c_b *
            (rectArcMat rp U a (b - a) c_a c_b • (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) *
            qBar (rectVertAt rp (rectIdx rp a)) (σf f) δ c_a)) by
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]
  congr 1; refine Finset.sum_congr rfl fun c_a _ => Finset.sum_congr rfl fun c_b _ => ?_
  change (∫ U : Config4D N L, berezinInt (gExp (massAll L Nf N) * (qPsi (rectVertAt rp (rectIdx rp b)) f' γ c_b *
      (rectArcMat rp U a (b - a) c_a c_b • (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) *
      qBar (rectVertAt rp (rectIdx rp a)) f δ c_a)) ∂(μConfig4D N L)) =
    (star (ph f') * ph f) * ∫ U : Config4D N L, berezinInt (gExp (massAll L Nf N) * (qPsi (rectVertAt rp (rectIdx rp b)) (σf f') γ c_b *
      (rectArcMat rp U a (b - a) c_a c_b • (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) *
      qBar (rectVertAt rp (rectIdx rp a)) (σf f) δ c_a)) ∂(μConfig4D N L)
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [← berezinInt_monomialPairAut _ _ (fun i => hph ((qcdEquiv L Nf N).symm i).2.1)]
  change berezinInt (flavorAut (L := L) (N := N) σf ph _) = _
  have hgExp_f : ∀ x, flavorAut (L := L) (N := N) σf ph (gExp x) = gExp (flavorAut (L := L) (N := N) σf ph x) :=
    fun x => monomialPairAut_gExp _ _ x
  rw [map_mul (flavorAut (L := L) (N := N) σf ph), map_mul (flavorAut (L := L) (N := N) σf ph),
    map_mul (flavorAut (L := L) (N := N) σf ph), hgExp_f, flavorAut_massAll σf ph hph,
    flavorAut_qPsi, map_smul (flavorAut (L := L) (N := N) σf ph), flavorAut_num_inner σf ph hph, flavorAut_qBar,
    Algebra.smul_mul_assoc (star (ph f')), Algebra.smul_mul_assoc (star (ph f')),
    Algebra.mul_smul_comm (ph f), Algebra.mul_smul_comm (star (ph f')),
    Algebra.mul_smul_comm (ph f), map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

theorem blockMat_off_flavor (rp : RectParams L) (S₀ : Finset (OrbitAtom L)) (a b : ℕ) (β κ : ℝ)
    {f' f : Fin Nf} (hne : f' ≠ f) : blockMat (N := N) rp S₀ a b β κ f' f = 0 := by
  ext γ δ
  let ph : Fin Nf → ℂ := fun x => if x = f' then Complex.I else 1
  have hph : ∀ x, ph x * star (ph x) = 1 := fun x => by
    dsimp only [ph]; split_ifs <;> simp
  have h := blockMat_flavor_symm (N := N) (Equiv.refl (Fin Nf)) ph hph rp S₀ a b β κ f' f γ δ
  simp only [Equiv.refl_apply, ph, ↓reduceIte, if_neg hne.symm, Complex.star_def, Complex.conj_I, mul_one] at h
  exact (mul_eq_zero.mp (show (1 + Complex.I) * blockMat (N := N) rp S₀ a b β κ f' f γ δ = 0 by linear_combination h)).resolve_left
    (by intro h0; have := congrArg Complex.re h0; simp at this)

theorem blockMat_diag_const (rp : RectParams L) (S₀ : Finset (OrbitAtom L)) (a b : ℕ) (β κ : ℝ)
    (f f₀ : Fin Nf) : blockMat (N := N) rp S₀ a b β κ f f = blockMat (N := N) rp S₀ a b β κ f₀ f₀ := by
  ext γ δ
  have h := blockMat_flavor_symm (N := N) (Equiv.swap f f₀) (fun _ => 1) (fun _ => by simp) rp S₀ a b β κ f f γ δ
  simpa using h

private lemma reflGrassAut_bareOppG (j : Fin 4) (hj : j = 1 ∨ j = 2)
    (τ : Equiv.Perm (Fin 4)) (ph : Fin 4 → ℂ) (S : Matrix (Fin 4) (Fin 4) ℂ)
    (hU : S * Sᴴ = 1) (hS : ∀ α β, S α β = if α = τ β then ph β else 0)
    (hγ : ∀ μ : Fin 4, Sᴴ * γE μ * S = if μ = j then -γE μ else γE μ)
    (rp : RectParams L) (k : Fin rp.perim) (U : Config4D N L) (κ : ℝ) :
    siteSpinAut (Nf := Nf) (N := N) (reflSitePerm j) τ ph
      (bareOppG (Nf := Nf) rp k (reflAxisConfig j U (rectLinkAt rp k)) κ) =
    bareOppG (Nf := Nf) rp k (U (rectLinkAt rp k)) κ := by
  have hdir : (rectLinkAt rp k).1 ≠ j := by
    have h03 := rectDirAt_dir03 rp k; unfold revDir at h03
    rcases rectLinkAt_geom rp k with ⟨ht, hf⟩
    cases hb : (rectOrientedLinkAt rp k).2
    · rw [(hf hb).1]; rcases h03 with h | h <;> rcases hj with rfl | rfl <;> (rw [h]; decide)
    · rw [(ht hb).1]; rcases h03 with h | h <;> rcases hj with rfl | rfl <;> (rw [h]; decide)
  have hfixL : reflAxisLink j (rectLinkAt rp k) = rectLinkAt rp k := by
    rcases hj with rfl | rfl
    · simpa [gActLink] using gActLink_rectLinkAt rp (true, false) k
    · simpa [gActLink] using gActLink_rectLinkAt rp (false, true) k
  have hcfg : reflAxisConfig j U (rectLinkAt rp k) = U (rectLinkAt rp k) := by
    simp [reflAxisConfig, hdir, hfixL]
  have haux : ∀ (x' y' : Site4D L) (d : DirStep) (hd : d.1 ≠ j) (M_c : Matrix (Fin N) (Fin N) ℂ),
      siteSpinAut (Nf := Nf) (N := N) (reflSitePerm j) τ ph
        (∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ b : Fin N,
          (-(κ : ℂ) * stepSpinMat d α β * M_c a b) • (qBar x' f α a * qPsi y' f β b)) =
      ∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ b : Fin N,
        (-(κ : ℂ) * stepSpinMat d α β * M_c a b) •
          (qBar (reflAxisSite j x') f α a * qPsi (reflAxisSite j y') f β b) := fun x' y' d hd M_c => by
    rw [map_sum]; refine Finset.sum_congr rfl fun f _ => ?_
    rw [hop_reord, hop_reord, map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul]; congr 1
    rw [siteSpinAut_bilinear (reflSitePerm j) τ ph S hS]
    have hSγ : S * γE d.1 * Sᴴ = γE d.1 := by
      have h := hγ d.1; rw [if_neg hd] at h
      calc S * γE d.1 * Sᴴ = S * (Sᴴ * γE d.1 * S) * Sᴴ := by rw [h]
        _ = (S * Sᴴ) * γE d.1 * (S * Sᴴ) := by simp only [Matrix.mul_assoc]
        _ = γE d.1 := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    have hstepS : S * stepSpinMat d * Sᴴ = stepSpinMat d := by
      rcases d with ⟨μ, b⟩; cases b <;> simp [stepSpinMat, sub_mul, mul_sub, add_mul, mul_add, hU, hSγ]
    simp_rw [hstepS]; rfl
  have hfixV : ∀ m : Fin rp.perim, reflAxisSite j (rectVertAt rp m) = rectVertAt rp m := fun m => by
    rcases hj with rfl | rfl
    · simpa [gActSite] using gActSite_rectVertAt rp (true, false) m
    · simpa [gActSite] using gActSite_rectVertAt rp (false, true) m
  have hfix_base : reflAxisSite j (rectLinkAt rp k).2.1 = (rectLinkAt rp k).2.1 := by
    have hfixL' : (⟨(rectLinkAt rp k).1, ⟨reflAxisSite j (rectLinkAt rp k).2.1,
        by simpa [reflAxisSite_apply_ne j hdir] using (rectLinkAt rp k).2.2⟩⟩ : Link4D L) = rectLinkAt rp k := by
      rwa [reflAxisLink_eq_ne hdir] at hfixL
    exact congrArg (fun e : Link4D L => e.2.1) hfixL'
  have hfix_step : reflAxisSite j (stepSite (rectLinkAt rp k).2.1 (rectLinkAt rp k).1 (rectLinkAt rp k).2.2) =
      stepSite (rectLinkAt rp k).2.1 (rectLinkAt rp k).1 (rectLinkAt rp k).2.2 := by
    rw [reflAxisSite_stepSite_ne hdir]; congr 1
  rw [hcfg]; unfold bareOppG; split_ifs
  · unfold bwdHopG; rw [haux _ _ _ hdir, hfix_step, hfix_base]
  · unfold fwdHopG; rw [haux _ _ _ hdir, hfix_base, hfix_step]

private lemma siteSpinAut_prod_even {ι : Type*} [DecidableEq ι]
    (σ : Equiv.Perm (Site4D L)) (τ : Equiv.Perm (Fin 4)) (ph : Fin 4 → ℂ)
    (s : Finset ι) (F G : ι → EvenGrassmann (2 * nQ L Nf N))
    (h : ∀ i ∈ s, siteSpinAut (Nf := Nf) (N := N) σ τ ph (F i).1 = (G i).1) :
    siteSpinAut (Nf := Nf) (N := N) σ τ ph (∏ i ∈ s, F i).1 = (∏ i ∈ s, G i).1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, EvenGrassmann.val_mul, EvenGrassmann.val_mul,
      map_mul, h i (Finset.mem_insert_self i s), ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

private lemma reflGrassAut_num_inner (j : Fin 4) (hj : j = 1 ∨ j = 2)
    (τ : Equiv.Perm (Fin 4)) (ph : Fin 4 → ℂ) (S : Matrix (Fin 4) (Fin 4) ℂ)
    (hU : S * Sᴴ = 1) (hS : ∀ α β, S α β = if α = τ β then ph β else 0)
    (hγ : ∀ μ : Fin 4, Sᴴ * γE μ * S = if μ = j then -γE μ else γE μ)
    (rp : RectParams L) {S₀ : Finset (OrbitAtom L)} (hS₀ : S₀ ⊆ allOrbitAtoms L) (a b : ℕ)
    (U : Config4D N L) (β κ : ℝ) :
    siteSpinAut (Nf := Nf) (N := N) (reflSitePerm j) τ ph
      (numWeightE (Nf := Nf) rp S₀ (reflAxisConfig j U) β κ * innerBareE (Nf := Nf) rp S₀ a b (reflAxisConfig j U) κ).1 =
    (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1 := by
  have hlink : ∀ e, siteSpinAut (Nf := Nf) (N := N) (reflSitePerm j) τ ph
      (linkHoppingG (Nf := Nf) e (reflAxisConfig j U e) κ) = linkHoppingG (Nf := Nf) (reflAxisLink j e) (U (reflAxisLink j e)) κ :=
    reflGrassAut_linkHoppingG j τ ph S hU hS hγ U κ
  have hfixL : ∀ k : Fin rp.perim, reflAxisLink j (rectLinkAt rp k) = rectLinkAt rp k := fun k => by
    rcases hj with rfl | rfl
    · simpa [gActLink] using gActLink_rectLinkAt rp (true, false) k
    · simpa [gActLink] using gActLink_rectLinkAt rp (false, true) k
  have h1 := siteSpinAut_prod_even (reflSitePerm j) τ ph (S₀ \ onLoopAtoms rp)
    (fun x => bulkAtomWeightE (Nf := Nf) x (reflAxisConfig j U) β κ)
    (fun x => bulkAtomWeightE (Nf := Nf) x U β κ) fun x hx => by
    have hxAll := hS₀ (Finset.mem_sdiff.mp hx).1
    cases x with
    | inl o_p =>
      rw [bulkAtomWeightE_inl_val, bulkAtomWeightE_inl_val, map_smul, map_one]
      refine congrArg (fun r : ℝ => (r : ℂ) • (1 : Grassmann (2 * nQ L Nf N))) ?_
      have hoP : o_p ∈ allPlaqOrbits L := by
        rcases Finset.mem_union.mp hxAll with h1 | h2
        · rcases Finset.mem_map.mp h1 with ⟨o', ho', h'⟩; exact Sum.inl.inj h' ▸ ho'
        · rcases Finset.mem_map.mp h2 with ⟨_, _, h'⟩; cases h'
      rcases Finset.mem_image.mp hoP with ⟨p₀, _, rfl⟩
      unfold plaqOrbitWeight; refine congrArg (· - 1) ?_
      refine Finset.prod_bij (fun p _ => reflAxisPlaq j p) (fun p hp => ?_)
        (fun p₁ _ p₂ _ h => by have := congrArg (reflAxisPlaq j) h; rwa [reflAxisPlaq_invol, reflAxisPlaq_invol] at this)
        (fun p hp => ⟨reflAxisPlaq j p, ?_, reflAxisPlaq_invol j p⟩)
        (fun p _ => by rw [linkWeight_plaqHol4D_reflAxisConfig])
      · rcases Finset.mem_image.mp hp with ⟨g, _, rfl⟩
        rcases hj with rfl | rfl
        · exact Finset.mem_image.mpr ⟨(Bool.xor true g.1, g.2), Finset.mem_univ _, by simpa [gActPlaq] using gActPlaq_mul (true, false) g p₀⟩
        · exact Finset.mem_image.mpr ⟨(g.1, Bool.xor true g.2), Finset.mem_univ _, by simpa [gActPlaq] using gActPlaq_mul (false, true) g p₀⟩
      · rcases Finset.mem_image.mp hp with ⟨g, _, rfl⟩
        rcases hj with rfl | rfl
        · exact Finset.mem_image.mpr ⟨(Bool.xor true g.1, g.2), Finset.mem_univ _, by simpa [gActPlaq] using gActPlaq_mul (true, false) g p₀⟩
        · exact Finset.mem_image.mpr ⟨(g.1, Bool.xor true g.2), Finset.mem_univ _, by simpa [gActPlaq] using gActPlaq_mul (false, true) g p₀⟩
    | inr o_l =>
      rw [bulkAtomWeightE_inr_val, bulkAtomWeightE_inr_val, linkOrbitWeightE_val, linkOrbitWeightE_val,
        map_sub, map_one, siteSpinAut_gExp, map_sum]
      refine congrArg (fun x => gExp x - 1) ?_
      have hoL : o_l ∈ allLinkOrbits L := by
        rcases Finset.mem_union.mp hxAll with h1 | h2
        · rcases Finset.mem_map.mp h1 with ⟨_, _, h'⟩; cases h'
        · rcases Finset.mem_map.mp h2 with ⟨o', ho', h'⟩; exact Sum.inr.inj h' ▸ ho'
      rcases Finset.mem_image.mp hoL with ⟨e₀, _, rfl⟩
      refine Finset.sum_bij (fun e _ => reflAxisLink j e) (fun e he => ?_)
        (fun e₁ _ e₂ _ h => by have := congrArg (reflAxisLink j) h; rwa [reflAxisLink_invol, reflAxisLink_invol] at this)
        (fun e he => ⟨reflAxisLink j e, ?_, reflAxisLink_invol j e⟩)
        (fun e _ => hlink e)
      · rcases Finset.mem_image.mp he with ⟨g, _, rfl⟩
        rcases hj with rfl | rfl
        · exact Finset.mem_image.mpr ⟨(Bool.xor true g.1, g.2), Finset.mem_univ _, by simpa [gActLink] using gActLink_mul (true, false) g e₀⟩
        · exact Finset.mem_image.mpr ⟨(g.1, Bool.xor true g.2), Finset.mem_univ _, by simpa [gActLink] using gActLink_mul (false, true) g e₀⟩
      · rcases Finset.mem_image.mp he with ⟨g, _, rfl⟩
        rcases hj with rfl | rfl
        · exact Finset.mem_image.mpr ⟨(Bool.xor true g.1, g.2), Finset.mem_univ _, by simpa [gActLink] using gActLink_mul (true, false) g e₀⟩
        · exact Finset.mem_image.mpr ⟨(g.1, Bool.xor true g.2), Finset.mem_univ _, by simpa [gActLink] using gActLink_mul (false, true) g e₀⟩
  have h2 := siteSpinAut_prod_even (reflSitePerm j) τ ph
    ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ plaqAtomLinks S₀)
    (fun k => EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (reflAxisConfig j U (rectLinkAt rp k)) κ))
    (fun k => EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ)) fun k _ => by
      change siteSpinAut (Nf := Nf) (N := N) (reflSitePerm j) τ ph
        (gExp (linkHoppingG (Nf := Nf) (rectLinkAt rp k) (reflAxisConfig j U (rectLinkAt rp k)) κ)) =
        gExp (linkHoppingG (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ)
      rw [siteSpinAut_gExp, hlink, hfixL]
  have h3 := siteSpinAut_prod_even (reflSitePerm j) τ ph
    ((Finset.univ : Finset (Fin rp.perim)).filter fun k => onLoopAtom rp k ∈ S₀)
    (fun k => remLoopE (Nf := Nf) rp k (reflAxisConfig j U (rectLinkAt rp k)) κ)
    (fun k => remLoopE (Nf := Nf) rp k (U (rectLinkAt rp k)) κ) fun k _ => by
      change siteSpinAut (Nf := Nf) (N := N) (reflSitePerm j) τ ph
        (gExp (linkHoppingG (Nf := Nf) (rectLinkAt rp k) (reflAxisConfig j U (rectLinkAt rp k)) κ) -
          bareOppG (Nf := Nf) rp k (reflAxisConfig j U (rectLinkAt rp k)) κ) =
        gExp (linkHoppingG (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ) -
          bareOppG (Nf := Nf) rp k (U (rectLinkAt rp k)) κ
      rw [map_sub, siteSpinAut_gExp, hlink, hfixL, reflGrassAut_bareOppG j hj τ ph S hU hS hγ rp k U κ]
  have h4 := siteSpinAut_prod_even (reflSitePerm j) τ ph
    ((Finset.Ico a b).filter fun j' => rectLinkAt rp (rectIdx rp j') ∉ polymerLinks S₀)
    (fun j' => bareOppE (Nf := Nf) rp (rectIdx rp j') (reflAxisConfig j U (rectLinkAt rp (rectIdx rp j'))) κ)
    (fun j' => bareOppE (Nf := Nf) rp (rectIdx rp j') (U (rectLinkAt rp (rectIdx rp j'))) κ) fun j' _ =>
      reflGrassAut_bareOppG j hj τ ph S hU hS hγ rp (rectIdx rp j') U κ
  rw [EvenGrassmann.val_mul, EvenGrassmann.val_mul, map_mul]
  unfold numWeightE innerBareE
  rw [EvenGrassmann.val_mul, EvenGrassmann.val_mul, EvenGrassmann.val_mul, EvenGrassmann.val_mul,
    map_mul, map_mul, h1, h2, h3, h4]

private lemma blockMat_spin_comm (j : Fin 4) (hj : j = 1 ∨ j = 2)
    (τ : Equiv.Perm (Fin 4)) (ph : Fin 4 → ℂ) (hph : ∀ α, ph α * star (ph α) = 1)
    (S : Matrix (Fin 4) (Fin 4) ℂ) (hU : S * Sᴴ = 1) (hU' : Sᴴ * S = 1)
    (hS : ∀ α β, S α β = if α = τ β then ph β else 0)
    (hγ : ∀ μ : Fin 4, Sᴴ * γE μ * S = if μ = j then -γE μ else γE μ)
    (rp : RectParams L) {S₀ : Finset (OrbitAtom L)} (hS₀ : S₀ ⊆ allOrbitAtoms L)
    (a b : ℕ) (β κ : ℝ) (f₀ : Fin Nf) :
    S * blockMat (N := N) rp S₀ a b β κ f₀ f₀ = blockMat (N := N) rp S₀ a b β κ f₀ f₀ * S := by
  have hfixV : ∀ m : Fin rp.perim, reflAxisSite j (rectVertAt rp m) = rectVertAt rp m := fun m => by
    rcases hj with rfl | rfl
    · simpa [gActSite] using gActSite_rectVertAt rp (true, false) m
    · simpa [gActSite] using gActSite_rectVertAt rp (false, true) m
  have hrect_refl : ∀ U : Config4D N L, rectArcMat rp (reflAxisConfig j U) a (b - a) = rectArcMat rp U a (b - a) := fun U =>
    rectArcMat_linkDep rp a (b - a) fun i _ => by
      have hdir : (rectLinkAt rp (rectIdx rp (a + i))).1 ≠ j := by
        have h03 := rectDirAt_dir03 rp (rectIdx rp (a + i)); unfold revDir at h03
        rcases rectLinkAt_geom rp (rectIdx rp (a + i)) with ⟨ht, hf⟩
        cases hb : (rectOrientedLinkAt rp (rectIdx rp (a + i))).2
        · rw [(hf hb).1]; rcases h03 with h | h <;> rcases hj with rfl | rfl <;> (rw [h]; decide)
        · rw [(ht hb).1]; rcases h03 with h | h <;> rcases hj with rfl | rfl <;> (rw [h]; decide)
      have hfixL : reflAxisLink j (rectLinkAt rp (rectIdx rp (a + i))) = rectLinkAt rp (rectIdx rp (a + i)) := by
        rcases hj with rfl | rfl
        · simpa [gActLink] using gActLink_rectLinkAt rp (true, false) _
        · simpa [gActLink] using gActLink_rectLinkAt rp (false, true) _
      simp [reflAxisConfig, hdir, hfixL]
  have hentry : ∀ γ δ : Fin 4,
      blockMat rp S₀ a b β κ f₀ f₀ γ δ = (star (ph γ) * ph δ) * blockMat rp S₀ a b β κ f₀ f₀ (τ γ) (τ δ) := fun γ δ => by
    unfold blockMat; simp only [Matrix.of_apply]
    rw [show (star (ph γ) * ph δ) * (((1 : ℂ) / (N : ℂ)) ^ 2 * (κ : ℂ) ^ 2 * _) =
        ((1 : ℂ) / (N : ℂ)) ^ 2 * (κ : ℂ) ^ 2 * ∑ c_a : Fin N, ∑ c_b : Fin N,
          (star (ph γ) * ph δ) * berezinInt (gIntCfg N fun U : Config4D N L =>
            gExp (massAll L Nf N) * (qPsi (rectVertAt rp (rectIdx rp b)) f₀ (τ γ) c_b *
              (rectArcMat rp U a (b - a) c_a c_b • (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) *
              qBar (rectVertAt rp (rectIdx rp a)) f₀ (τ δ) c_a)) by
      simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]
    congr 1; refine Finset.sum_congr rfl fun c_a _ => Finset.sum_congr rfl fun c_b _ => ?_
    change (∫ U : Config4D N L, berezinInt (gExp (massAll L Nf N) * (qPsi (rectVertAt rp (rectIdx rp b)) f₀ γ c_b *
        (rectArcMat rp U a (b - a) c_a c_b • (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) *
        qBar (rectVertAt rp (rectIdx rp a)) f₀ δ c_a)) ∂(μConfig4D N L)) =
      (star (ph γ) * ph δ) * ∫ U : Config4D N L, berezinInt (gExp (massAll L Nf N) * (qPsi (rectVertAt rp (rectIdx rp b)) f₀ (τ γ) c_b *
        (rectArcMat rp U a (b - a) c_a c_b • (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) *
        qBar (rectVertAt rp (rectIdx rp a)) f₀ (τ δ) c_a)) ∂(μConfig4D N L)
    rw [← integral_const_mul]
    have hcont : Continuous fun U : Config4D N L => berezinInt (gExp (massAll L Nf N) *
        (qPsi (rectVertAt rp (rectIdx rp b)) f₀ γ c_b *
          (rectArcMat rp U a (b - a) c_a c_b • (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) *
          qBar (rectVertAt rp (rectIdx rp a)) f₀ δ c_a)) :=
      continuous_berezinInt_const_mul _ (continuous_mul_cfg (G := fun _ => qBar (rectVertAt rp (rectIdx rp a)) f₀ δ c_a)
        (continuous_const_mul_cfg _ fun T => by
          simp only [Grassmann.smul_apply]
          exact (continuous_rectArcMat_entry rp a (b - a) c_a c_b).mul
            (show Continuous fun U : Config4D N L => (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1 T from
              continuous_mul_cfg (continuous_numWeightE (Nf := Nf) rp S₀ β κ) (continuous_innerBareE (Nf := Nf) rp S₀ a b κ) T))
        (fun _ => continuous_const))
    rw [← mp_integral_comp (measurePreserving_reflAxisConfig N j) hcont]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [← berezinInt_siteSpinAut (reflSitePerm j) τ ph hph]
    rw [map_mul (siteSpinAut (Nf := Nf) (N := N) (reflSitePerm j) τ ph),
      map_mul (siteSpinAut (Nf := Nf) (N := N) (reflSitePerm j) τ ph),
      map_mul (siteSpinAut (Nf := Nf) (N := N) (reflSitePerm j) τ ph),
      siteSpinAut_gExp, siteSpinAut_massAll (reflSitePerm j) τ ph hph,
      siteSpinAut_qPsi, map_smul (siteSpinAut (Nf := Nf) (N := N) (reflSitePerm j) τ ph),
      reflGrassAut_num_inner j hj τ ph S hU hS hγ rp hS₀ a b U β κ,
      siteSpinAut_qBar, hrect_refl U]
    change berezinInt (gExp (massAll L Nf N) *
      ((star (ph γ) • qPsi (reflAxisSite j _) f₀ (τ γ) c_b) * _ * (ph δ • qBar (reflAxisSite j _) f₀ (τ δ) c_a))) = _
    rw [hfixV, hfixV, Algebra.smul_mul_assoc (star (ph γ)), Algebra.smul_mul_assoc (star (ph γ)),
      Algebra.mul_smul_comm (ph δ), Algebra.mul_smul_comm (star (ph γ)),
      Algebra.mul_smul_comm (ph δ), map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hconj : S * blockMat (N := N) rp S₀ a b β κ f₀ f₀ * Sᴴ = blockMat (N := N) rp S₀ a b β κ f₀ f₀ := by
    ext α' β'
    obtain ⟨γ, rfl⟩ := τ.surjective α'; obtain ⟨δ, rfl⟩ := τ.surjective β'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hS]
    rw [Finset.sum_eq_single δ (fun y _ hy => by simp [Ne.symm hy]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single γ (fun x _ hx => by simp [Ne.symm hx]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]; rw [hentry γ δ]
    calc ph γ * ((star (ph γ) * ph δ) * blockMat rp S₀ a b β κ f₀ f₀ (τ γ) (τ δ)) * star (ph δ)
        = (ph γ * star (ph γ)) * (ph δ * star (ph δ)) * blockMat rp S₀ a b β κ f₀ f₀ (τ γ) (τ δ) := by ring
      _ = blockMat rp S₀ a b β κ f₀ f₀ (τ γ) (τ δ) := by rw [hph γ, hph δ, one_mul, one_mul]
  calc S * blockMat rp S₀ a b β κ f₀ f₀
      = (S * blockMat rp S₀ a b β κ f₀ f₀ * Sᴴ) * S := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hU', Matrix.mul_one]
    _ = blockMat rp S₀ a b β κ f₀ f₀ * S := by rw [hconj]

theorem commSpin12_blockMat (rp : RectParams L) {S₀ : Finset (OrbitAtom L)} (hS₀ : S₀ ⊆ allOrbitAtoms L)
    (a b : ℕ) (β κ : ℝ) (f₀ : Fin Nf) : CommSpin12 (blockMat (N := N) rp S₀ a b β κ f₀ f₀) :=
  ⟨blockMat_spin_comm (N := N) 1 (Or.inl rfl) spinSwap0123 spinRefl1Phase spinRefl1Phase_unit spinRefl1
      spinRefl1_unitary.2 spinRefl1_unitary.1 spinRefl1_eq_monomial
      (fun μ => by split_ifs with h <;> simpa [h] using spinRefl1_conj_γE μ) rp hS₀ a b β κ f₀,
   blockMat_spin_comm (N := N) 2 (Or.inr rfl) (Equiv.refl (Fin 4)) spinRefl2Phase spinRefl2Phase_unit spinRefl2
      spinRefl2_unitary.2 spinRefl2_unitary.1 spinRefl2_eq_monomial
      (fun μ => by split_ifs with h <;> simpa [h] using spinRefl2_conj_γE μ) rp hS₀ a b β κ f₀⟩

/-! ### 4. Exact Color-Independent Rank-1 Scalar Pullout -/

/-- Canonical color-independent scalar pulled out of an innermost touching block `S₀` on `[a, b]`. -/
def blockPulloutScalar (hNf : 1 ≤ Nf) (rp : RectParams L) (S₀ : Finset (OrbitAtom L)) (a b : ℕ)
    (β κ : ℝ) : ℂ :=
  ((N : ℂ) / (-(κ : ℂ) ^ (b - a + 2))) *
    spinPulloutCoeff
      (bareArcSpin rp (a + rp.perim - 1) (b - a + 2))
      (stepSpinMat (revDir (rectDirAt rp (rectIdx rp b))))
      (stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + rp.perim - 1)))))
      (blockMat (N := N) rp S₀ a b β κ ⟨0, hNf⟩ ⟨0, hNf⟩)

/-- **Exact Innermost-Block Rank-1 Pullout:**
`blockOpG rp S₀ a b c₁ c₂ β κ = blockPulloutScalar • bareArcG rp (a + P - 1) (b - a + 2) c₁ c₂ κ`. -/
theorem blockOpG_eq_pullout (hN : 1 ≤ N) (hNf : 1 ≤ Nf) {κ : ℝ} (hκ : κ ≠ 0)
    (rp : RectParams L) {S₀ : Finset (OrbitAtom L)} (hS₀ : S₀ ⊆ allOrbitAtoms L)
    {a b : ℕ} (hab : a ≤ b) (hlen : b - a + 2 ≤ rp.perim)
    (hv_prev : rectVertAt rp (rectIdx rp (a + rp.perim - 1)) ∉ polymerSites S₀ ∪ innerVerts rp a b)
    (hv_next : rectVertAt rp (rectNextIdx rp (rectIdx rp b)) ∉ polymerSites S₀ ∪ innerVerts rp a b)
    (c₁ c₂ : Fin N) (β : ℝ) :
    blockOpG (Nf := Nf) rp S₀ a b c₁ c₂ β κ =
      blockPulloutScalar (N := N) hNf rp S₀ a b β κ •
        bareArcG (Nf := Nf) rp (a + rp.perim - 1) (b - a + 2) c₁ c₂ κ := by
  rw [blockOpG_eq_sandwich rp S₀ hv_prev hv_next hab c₁ c₂ β κ]
  have hsand : stepSpinMat (revDir (rectDirAt rp (rectIdx rp b))) *
      blockMat (N := N) rp S₀ a b β κ ⟨0, hNf⟩ ⟨0, hNf⟩ *
      stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + rp.perim - 1)))) =
      spinPulloutCoeff
        (bareArcSpin rp (a + rp.perim - 1) (b - a + 2))
        (stepSpinMat (revDir (rectDirAt rp (rectIdx rp b))))
        (stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + rp.perim - 1)))))
        (blockMat (N := N) rp S₀ a b β κ ⟨0, hNf⟩ ⟨0, hNf⟩) •
      bareArcSpin rp (a + rp.perim - 1) (b - a + 2) := by
    have hM0_eq := bareArcSpin_sandwich rp hab
    have hM0_ne : bareArcSpin rp (a + rp.perim - 1) (b - a + 2) ≠ 0 := bareArcSpin_ne_zero rp _ hlen
    rw [hM0_eq] at hM0_ne ⊢
    exact spin_sandwich_pullout (rectDirAt_dir03 rp _) (rectDirAt_dir03 rp _)
      (commSpin12_bareArcSpin rp a (b - a)) (commSpin12_blockMat rp hS₀ a b β κ ⟨0, hNf⟩) hM0_ne
  have hdiag_sum : ∀ f' : Fin Nf,
      (∑ f : Fin Nf, ∑ α' : Fin 4, ∑ β' : Fin 4,
        (stepSpinMat (revDir (rectDirAt rp (rectIdx rp b))) * blockMat (N := N) rp S₀ a b β κ f' f *
          stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + rp.perim - 1))))) α' β' •
        (qBar (rectVertAt rp (rectNextIdx rp (rectIdx rp b))) f' α' c₂ *
         qPsi (rectVertAt rp (rectIdx rp (a + rp.perim - 1))) f β' c₁)) =
      ∑ α' : Fin 4, ∑ β' : Fin 4,
        (stepSpinMat (revDir (rectDirAt rp (rectIdx rp b))) * blockMat (N := N) rp S₀ a b β κ ⟨0, hNf⟩ ⟨0, hNf⟩ *
          stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + rp.perim - 1))))) α' β' •
        (qBar (rectVertAt rp (rectNextIdx rp (rectIdx rp b))) f' α' c₂ *
         qPsi (rectVertAt rp (rectIdx rp (a + rp.perim - 1))) f' β' c₁) := fun f' => by
    rw [Finset.sum_eq_single f' (fun f _ hne => by
      rw [blockMat_off_flavor rp S₀ a b β κ (Ne.symm hne)]; simp) (fun h => absurd (Finset.mem_univ _) h)]
    rw [blockMat_diag_const rp S₀ a b β κ f' ⟨0, hNf⟩]
  simp_rw [hdiag_sum, hsand, Matrix.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum]
  have hidx_end : rectIdx rp ((a + rp.perim - 1) + (b - a + 2)) = rectNextIdx rp (rectIdx rp b) := by
    have hP := rp.perim_pos; rw [rectNextIdx_rectIdx]
    exact Fin.ext (by simp [rectIdx, show (a + rp.perim - 1) + (b - a + 2) = (b + 1) + rp.perim by omega])
  unfold blockPulloutScalar bareArcG
  rw [hidx_end, smul_smul, smul_smul]; congr 1
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hκ0 : (κ : ℂ) ≠ 0 := by simpa using hκ
  have hpow0 : -((κ : ℂ) ^ (b - a + 2)) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hκ0)
  field_simp [hN0, hpow0]


end InnermostBlockPullout

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
