/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalFilteredDGA

/-!
# Edge Homomorphisms and Algebraic Serre Exact Sequence for Filtered Rational DGAs

Building on `RationalFilteredDGA`, constructs the base and fiber edge homomorphisms and proves
algebraic Serre exactness for any `FilteredRatDGA` whose interior `E_2`-page entries vanish in
total degrees `k` and `k + 1`:

1. **Edge maps (`baseEdge`, `fiberEdge`).**
2. **Page-collapse equivalences (`fiberPageEquiv`, `basePageEquiv`).**
3. **Algebraic Serre exactness (`dgaTransgression`, `dga_exact_at_total`, `dga_exact_at_fiber`,
   `dga_exact_at_base`).**
-/

noncomputable section

universe u

namespace SymmetryPhysics.Topology.GeometricBordism.RationalFilteredDGA

namespace FilteredRatDGA

variable (C : FilteredRatDGA.{u})

/-! ### 1. Base and Fiber Edge Homomorphisms -/

/-- Base edge homomorphism `E_2^{p, 0} →ₗ[ℚ] H^p(C)`. -/
def baseEdge (p : ℕ) : C.Page 2 p p →ₗ[ℚ] C.Cohomology p :=
  Submodule.liftQ (C.denomInZ 2 p p)
    { toFun := fun z => C.cohomologyMk p ⟨z.1, C.eq_zero_of_mem_F_of_lt (by omega) z.2.2⟩
      map_add' := fun z₁ z₂ => map_add (C.cohomologyMk p)
        ⟨z₁.1, C.eq_zero_of_mem_F_of_lt (by omega) z₁.2.2⟩
        ⟨z₂.1, C.eq_zero_of_mem_F_of_lt (by omega) z₂.2.2⟩
      map_smul' := fun c z => map_smul (C.cohomologyMk p) c
        ⟨z.1, C.eq_zero_of_mem_F_of_lt (by omega) z.2.2⟩ }
    (fun z hz => by
      rw [LinearMap.mem_ker]; change C.cohomologyMk p _ = 0
      rcases Submodule.mem_sup.mp hz with ⟨u, hu, b, hb, hzu⟩
      rw [C.eq_zero_of_mem_F_of_lt (Nat.lt_succ_self p) hu.1, zero_add] at hzu
      cases p with
      | zero => rw [B, Submodule.mem_bot] at hb; exact (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext (hzu.symm.trans hb))
      | succ m => rcases hb with ⟨_, w, _, hw⟩; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, Subtype.ext (hw.trans hzu)⟩)

lemma baseEdge_mk (p : ℕ) (z : C.Z 2 p p) :
    C.baseEdge p (C.pageMk 2 p p z) = C.cohomologyMk p ⟨z.1, C.eq_zero_of_mem_F_of_lt (by omega) z.2.2⟩ := rfl

/-- Fiber edge homomorphism `H^q(C) →ₗ[ℚ] E_2^{0, q}`. -/
def fiberEdge (q : ℕ) : C.Cohomology q →ₗ[ℚ] C.Page 2 0 q :=
  Submodule.liftQ (C.coboundaries q)
    { toFun := fun z => C.pageMk 2 0 q ⟨z.1, by simp [C.F_zero],
        show C.d q z.1 ∈ C.F 2 (q + 1) by rw [show C.d q z.1 = 0 from z.2]; exact (C.F _ _).zero_mem⟩
      map_add' := fun z₁ z₂ => map_add (C.pageMk 2 0 q)
        ⟨z₁.1, by simp [C.F_zero], show C.d q z₁.1 ∈ C.F 2 (q + 1) by rw [show C.d q z₁.1 = 0 from z₁.2]; exact (C.F _ _).zero_mem⟩
        ⟨z₂.1, by simp [C.F_zero], show C.d q z₂.1 ∈ C.F 2 (q + 1) by rw [show C.d q z₂.1 = 0 from z₂.2]; exact (C.F _ _).zero_mem⟩
      map_smul' := fun c z => map_smul (C.pageMk 2 0 q) c
        ⟨z.1, by simp [C.F_zero], show C.d q z.1 ∈ C.F 2 (q + 1) by rw [show C.d q z.1 = 0 from z.2]; exact (C.F _ _).zero_mem⟩ }
    (fun z hz => by
      rw [LinearMap.mem_ker]; change C.pageMk 2 0 q _ = 0; rw [pageMk_eq_zero_iff]
      cases q with
      | zero => rw [coboundaries, Submodule.mem_bot] at hz; simp [congrArg Subtype.val hz]
      | succ m => rcases hz with ⟨w, hw⟩; exact Submodule.mem_sup_right ⟨by simp [C.F_zero], w, by simp [C.F_zero], congrArg Subtype.val hw⟩)

lemma fiberEdge_mk (q : ℕ) (z : C.cocycles q) :
    C.fiberEdge q (C.cohomologyMk q z) = C.pageMk 2 0 q ⟨z.1, by simp [C.F_zero],
      show C.d q z.1 ∈ C.F 2 (q + 1) by rw [show C.d q z.1 = 0 from z.2]; exact (C.F _ _).zero_mem⟩ := rfl

/-! ### 2. Page Collapse and Algebraic Transgression -/

lemma subsingleton_E_of_E2 {p q : ℕ} (h2 : Subsingleton (C.E 2 p q)) : ∀ r ≥ 2, Subsingleton (C.E r p q) := by
  intro r hr; induction r, hr using Nat.le_induction with
  | base => exact h2
  | succ k _ ih =>
    have hsub : Subsingleton (LinearMap.ker (C.diff k p (p + q))) := ⟨fun a b => Subtype.ext (ih.elim a.1 b.1)⟩
    let S := Submodule.comap (LinearMap.ker (C.diff k p (p + q))).subtype (C.incomingRange k p (p + q))
    have : Subsingleton (LinearMap.ker (C.diff k p (p + q)) ⧸ S) :=
      ⟨fun a b => Submodule.Quotient.induction_on S a fun x => Submodule.Quotient.induction_on S b fun y =>
        (Submodule.Quotient.eq S).mpr (by rw [hsub.elim x y, sub_self]; exact S.zero_mem)⟩
    exact (C.pageSuccEquiv k p (p + q)).toEquiv.subsingleton

def pageSuccIsoOfZero (t p n : ℕ)
    (hinc : ∀ x ∈ C.incomingRange t p n, x = 0) (hd : ∀ y : C.Page t p n, C.diff t p n y = 0) :
    C.Page (t + 1) p n ≃ₗ[ℚ] C.Page t p n :=
  (C.pageSuccEquiv t p n).trans <| LinearEquiv.ofBijective
    ((LinearMap.ker (C.diff t p n)).subtype.comp <| Submodule.liftQ _ LinearMap.id (fun ⟨x, _⟩ hx => Subtype.ext (hinc x hx)))
    ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => Submodule.Quotient.induction_on _ x (fun ⟨y, _⟩ hy => by
        have hy0 : y = 0 := hy; subst hy0; exact Submodule.zero_mem _) hx),
     fun y => ⟨Submodule.Quotient.mk ⟨y, hd y⟩, rfl⟩⟩

lemma filtCohomology_eq_of_E2_vanish {k : ℕ} (hk : 1 ≤ k)
    (hvan : ∀ p, 0 < p → p < k → Subsingleton (C.E 2 p (k - p))) :
    C.filtCohomology 1 k = C.filtCohomology k k := by
  have hstep : ∀ p, 1 ≤ p → p < k → C.filtCohomology p k = C.filtCohomology (p + 1) k := fun p hp hpk => by
    have hE := C.subsingleton_E_of_E2 (hvan p hp hpk) (k + 2) (by omega)
    have hAG : Subsingleton (C.AssocGraded p (k - p)) :=
      (C.convergenceEquiv (r := k + 2) (by omega) (by omega)).symm.toEquiv.subsingleton
    refine le_antisymm (fun x hx => ?_) (C.filtCohomology_antitone p k)
    have hAG' : Subsingleton (C.filtCohomology p k ⧸ Submodule.comap (C.filtCohomology p k).subtype (C.filtCohomology (p + 1) k)) :=
      (show p + (k - p) = k by omega) ▸ hAG
    exact Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp (hAG'.elim (Submodule.Quotient.mk ⟨x, hx⟩) 0))
  suffices ∀ d, 1 + d ≤ k → C.filtCohomology 1 k = C.filtCohomology (1 + d) k by
    simpa [Nat.add_sub_cancel' hk] using this (k - 1) (by omega)
  intro d; induction d with
  | zero => intro _; rfl
  | succ d ih => intro hd; exact (ih (by omega)).trans (hstep (1 + d) (by omega) (by omega))

private def fiberPageEquivAux {k : ℕ} (hvan : ∀ p q, 0 < p → 0 < q → p + q = k + 1 → Subsingleton (C.E 2 p q)) :
    ∀ d : ℕ, 2 + d ≤ k + 1 → C.Page (2 + d) 0 k ≃ₗ[ℚ] C.Page 2 0 k
  | 0, _ => LinearEquiv.refl ℚ _
  | d + 1, hd =>
    let t := 2 + d
    have hE := C.subsingleton_E_of_E2 (hvan t (k + 1 - t) (by omega) (by omega) (by omega)) t (by omega)
    (C.pageSuccIsoOfZero t 0 k
      (fun x hx => by unfold incomingRange at hx; rw [dif_neg (by omega), Submodule.mem_bot] at hx; exact hx)
      (fun y => (C.pageCast t (Nat.zero_add t) (by omega : k + 1 = t + (k + 1 - t))).injective
        (hE.elim _ (C.pageCast t (Nat.zero_add t) (by omega : k + 1 = t + (k + 1 - t)) 0)))).trans
      (fiberPageEquivAux hvan d (by omega))

private lemma fiberPageEquivAux_mk {k : ℕ} (hvan : ∀ p q, 0 < p → 0 < q → p + q = k + 1 → Subsingleton (C.E 2 p q))
    (d : ℕ) (hd : 2 + d ≤ k + 1) (z : C.Z (2 + d) 0 k) :
    C.fiberPageEquivAux hvan d hd (C.pageMk (2 + d) 0 k z) = C.pageMk 2 0 k ⟨z.1, C.Z_antitone_r (by omega) 0 k z.2⟩ := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih (by omega) ⟨z.1, C.Z_antitone_r (Nat.le_succ (2 + d)) 0 k z.2⟩

private def basePageEquivAux {k : ℕ} (hvan : ∀ p q, 0 < p → 0 < q → p + q = k → Subsingleton (C.E 2 p q)) :
    ∀ d : ℕ, 2 + d ≤ k + 1 → C.Page (2 + d) (k + 1) (k + 1) ≃ₗ[ℚ] C.Page 2 (k + 1) (k + 1)
  | 0, _ => LinearEquiv.refl ℚ _
  | d + 1, hd =>
    let t := 2 + d
    have hE := C.subsingleton_E_of_E2 (hvan (k + 1 - t) (t - 1) (by omega) (by omega) (by omega)) t (by omega)
    (C.pageSuccIsoOfZero t (k + 1) (k + 1)
      (fun x hx => by
        unfold incomingRange at hx; rw [dif_pos (by omega)] at hx; rcases hx with ⟨w, rfl⟩
        have hw0 : w = 0 := (C.pageCast t rfl (by omega : k = (k + 1 - t) + (t - 1))).injective
          (hE.elim _ (C.pageCast t rfl (by omega : k = (k + 1 - t) + (t - 1)) 0))
        rw [hw0, map_zero])
      (fun y => Submodule.Quotient.induction_on _ y fun z => by
        change C.diff t (k + 1) (k + 1) (C.pageMk t (k + 1) (k + 1) z) = 0; rw [diff_mk, pageMk_eq_zero_iff]
        change C.d (k + 1) z.1 ∈ C.denom t (k + 1 + t) (k + 1 + 1)
        rw [C.eq_zero_of_mem_F_of_lt (by omega) z.2.2]; exact (C.denom _ _ _).zero_mem)).trans
      (basePageEquivAux hvan d (by omega))

private lemma basePageEquivAux_mk {k : ℕ} (hvan : ∀ p q, 0 < p → 0 < q → p + q = k → Subsingleton (C.E 2 p q))
    (d : ℕ) (hd : 2 + d ≤ k + 1) (z : C.Z (2 + d) (k + 1) (k + 1)) :
    C.basePageEquivAux hvan d hd (C.pageMk (2 + d) (k + 1) (k + 1) z) =
      C.pageMk 2 (k + 1) (k + 1) ⟨z.1, C.Z_antitone_r (by omega) (k + 1) (k + 1) z.2⟩ := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih (by omega) ⟨z.1, C.Z_antitone_r (Nat.le_succ (2 + d)) _ _ z.2⟩

private def pageRCast {r₁ r₂ : ℕ} (hr : r₁ = r₂) (p n : ℕ) : C.Page r₁ p n ≃ₗ[ℚ] C.Page r₂ p n := hr ▸ LinearEquiv.refl ℚ _
private lemma pageRCast_mk {r₁ r₂ : ℕ} (hr : r₁ = r₂) (p n : ℕ) (z : C.Z r₁ p n) :
    C.pageRCast hr p n (C.pageMk r₁ p n z) = C.pageMk r₂ p n ⟨z.1, hr ▸ z.2⟩ := by subst hr; rfl

def fiberPageEquiv {k : ℕ} (hk : 1 ≤ k) (hvan : ∀ p q, 0 < p → 0 < q → p + q = k + 1 → Subsingleton (C.E 2 p q)) :
    C.Page (k + 1) 0 k ≃ₗ[ℚ] C.Page 2 0 k :=
  (C.pageRCast (by omega : k + 1 = 2 + (k - 1)) 0 k).trans (C.fiberPageEquivAux hvan (k - 1) (by omega))

lemma fiberPageEquiv_mk {k : ℕ} (hk : 1 ≤ k) (hvan : ∀ p q, 0 < p → 0 < q → p + q = k + 1 → Subsingleton (C.E 2 p q))
    (z : C.Z (k + 1) 0 k) : C.fiberPageEquiv hk hvan (C.pageMk (k + 1) 0 k z) = C.pageMk 2 0 k ⟨z.1, C.Z_antitone_r (by omega) 0 k z.2⟩ := by
  change C.fiberPageEquivAux hvan (k - 1) (by omega) (C.pageRCast (by omega) 0 k (C.pageMk (k + 1) 0 k z)) = _
  rw [pageRCast_mk, fiberPageEquivAux_mk]

def basePageEquiv {k : ℕ} (hk : 1 ≤ k) (hvan : ∀ p q, 0 < p → 0 < q → p + q = k → Subsingleton (C.E 2 p q)) :
    C.Page (k + 1) (k + 1) (k + 1) ≃ₗ[ℚ] C.Page 2 (k + 1) (k + 1) :=
  (C.pageRCast (by omega : k + 1 = 2 + (k - 1)) (k + 1) (k + 1)).trans (C.basePageEquivAux hvan (k - 1) (by omega))

lemma basePageEquiv_mk {k : ℕ} (hk : 1 ≤ k) (hvan : ∀ p q, 0 < p → 0 < q → p + q = k → Subsingleton (C.E 2 p q))
    (z : C.Z (k + 1) (k + 1) (k + 1)) :
    C.basePageEquiv hk hvan (C.pageMk (k + 1) (k + 1) (k + 1) z) = C.pageMk 2 (k + 1) (k + 1) ⟨z.1, C.Z_antitone_r (by omega) (k + 1) (k + 1) z.2⟩ := by
  change C.basePageEquivAux hvan (k - 1) (by omega) (C.pageRCast (by omega) (k + 1) (k + 1) (C.pageMk (k + 1) (k + 1) (k + 1) z)) = _
  rw [pageRCast_mk, basePageEquivAux_mk]

/-- Algebraic transgression differential `d_{k+1} : E_2^{0, k} →ₗ[ℚ] E_2^{k+1, 0}`. -/
def dgaTransgression {k : ℕ} (hk : 1 ≤ k)
    (hvanK : ∀ p q, 0 < p → 0 < q → p + q = k → Subsingleton (C.E 2 p q))
    (hvanK1 : ∀ p q, 0 < p → 0 < q → p + q = k + 1 → Subsingleton (C.E 2 p q)) :
    C.Page 2 0 k →ₗ[ℚ] C.Page 2 (k + 1) (k + 1) :=
  (C.basePageEquiv hk hvanK).toLinearMap.comp <|
    ((C.pageCast (k + 1) (Nat.zero_add (k + 1)) rfl).toLinearMap.comp (C.diff (k + 1) 0 k)).comp
      (C.fiberPageEquiv hk hvanK1).symm.toLinearMap

/-! ### 3. Algebraic Serre Exactness -/

theorem dga_exact_at_total {k : ℕ} (hk : 1 ≤ k) (hvan : ∀ p, 0 < p → p < k → Subsingleton (C.E 2 p (k - p))) :
    LinearMap.range (C.baseEdge k) = LinearMap.ker (C.fiberEdge k) := by
  have h1 : LinearMap.range (C.baseEdge k) = C.filtCohomology k k := by
    ext x; refine Submodule.Quotient.induction_on _ x fun z => ?_; constructor
    · rintro ⟨y, hy⟩; refine Submodule.Quotient.induction_on _ y (fun w hw => ?_) hy
      change C.baseEdge k (C.pageMk 2 k k w) = _ at hw
      rw [← hw, baseEdge_mk]; exact ⟨⟨w.1, C.eq_zero_of_mem_F_of_lt (by omega) w.2.2⟩, w.2.1, rfl⟩
    · rintro ⟨w, hwF, hwq⟩
      exact ⟨C.pageMk 2 k k ⟨w.1, hwF, by change C.d k w.1 ∈ C.F (k + 2) (k + 1); rw [show C.d k w.1 = 0 from w.2]; exact (C.F _ _).zero_mem⟩,
        by rw [baseEdge_mk]; exact hwq⟩
  have h2 : LinearMap.ker (C.fiberEdge k) = C.filtCohomology 1 k := by
    ext x; refine Submodule.Quotient.induction_on _ x fun z => ?_
    change C.fiberEdge k (C.cohomologyMk k z) = 0 ↔ C.cohomologyMk k z ∈ C.filtCohomology 1 k
    rw [fiberEdge_mk, pageMk_eq_zero_iff]; constructor
    · intro hden; rcases Submodule.mem_sup.mp hden with ⟨u, hu, b, hb, hzu⟩
      cases k with
      | zero => omega
      | succ k' =>
        rcases hb with ⟨_, w, _, rfl⟩
        have hdu : C.d (k' + 1) u = 0 := by
          have hz : C.d (k' + 1) z.1 = 0 := z.2; rw [← hzu, map_add, C.d_d, add_zero] at hz; exact hz
        refine ⟨⟨u, hdu⟩, hu.1, (Submodule.Quotient.eq _).mpr ⟨-w, Subtype.ext ?_⟩⟩
        change C.d k' (-w) = u - z.1; rw [map_neg, ← hzu, sub_add_cancel_left]
    · rintro ⟨w, hwF, hwq⟩
      cases k with
      | zero => omega
      | succ k' =>
        rcases (Submodule.Quotient.eq _).mp hwq with ⟨u, hu⟩
        have hdu : C.d k' u = w.1 - z.1 := congrArg Subtype.val hu
        rw [show z.1 = w.1 + C.d k' (-u) by rw [map_neg, hdu, neg_sub, add_sub_cancel]]
        exact Submodule.add_mem_sup ⟨hwF, show C.d (k' + 1) w.1 ∈ C.F 2 (k' + 2) by
          rw [show C.d (k' + 1) w.1 = 0 from w.2]; exact (C.F _ _).zero_mem⟩ ⟨by simp [C.F_zero], -u, by simp [C.F_zero], rfl⟩
  rw [h1, h2, C.filtCohomology_eq_of_E2_vanish hk hvan]

theorem dga_exact_at_fiber {k : ℕ} (hk : 1 ≤ k)
    (hvanK : ∀ p q, 0 < p → 0 < q → p + q = k → Subsingleton (C.E 2 p q))
    (hvanK1 : ∀ p q, 0 < p → 0 < q → p + q = k + 1 → Subsingleton (C.E 2 p q)) :
    LinearMap.range (C.fiberEdge k) = LinearMap.ker (C.dgaTransgression hk hvanK hvanK1) := by
  let eF := C.fiberPageEquiv hk hvanK1
  ext x; obtain ⟨y, rfl⟩ := eF.surjective x; refine Submodule.Quotient.induction_on _ y fun z => ?_
  have heq : C.dgaTransgression hk hvanK hvanK1 (eF (C.pageMk (k + 1) 0 k z)) = 0 ↔ C.diff (k + 1) 0 k (C.pageMk (k + 1) 0 k z) = 0 := by
    simp [dgaTransgression, eF]
  change (∃ u, C.fiberEdge k u = eF (C.pageMk (k + 1) 0 k z)) ↔
    C.dgaTransgression hk hvanK hvanK1 (eF (C.pageMk (k + 1) 0 k z)) = 0
  rw [heq]; constructor
  · rintro ⟨u, hu⟩; refine Submodule.Quotient.induction_on _ u (fun w hw => ?_) hu
    change C.fiberEdge k (C.cohomologyMk k w) = _ at hw; rw [fiberEdge_mk] at hw
    have hwz : C.pageMk (k + 1) 0 k ⟨w.1, by simp [C.F_zero], show C.d k w.1 ∈ C.F (0 + (k + 1)) (k + 1) by
        rw [show C.d k w.1 = 0 from w.2]; exact (C.F _ _).zero_mem⟩ = C.pageMk (k + 1) 0 k z :=
      eF.injective ((C.fiberPageEquiv_mk hk hvanK1 _).trans hw)
    rw [← hwz, diff_mk, pageMk_eq_zero_iff]
    change C.d k w.1 ∈ C.denom (k + 1) (0 + (k + 1)) (k + 1); rw [show C.d k w.1 = 0 from w.2]; exact (C.denom _ _ _).zero_mem
  · intro hdz
    obtain ⟨w, hw⟩ := (C.pageSuccEquiv (k + 1) 0 k).surjective (Submodule.Quotient.mk ⟨C.pageMk (k + 1) 0 k z, hdz⟩)
    refine Submodule.Quotient.induction_on _ w (fun u hu => ?_) hw
    refine ⟨C.cohomologyMk k ⟨u.1, C.eq_zero_of_mem_F_of_lt (by omega) u.2.2⟩, ?_⟩
    rw [fiberEdge_mk, ← C.fiberPageEquiv_mk hk hvanK1 ⟨u.1, C.Z_antitone_r (Nat.le_succ _) 0 k u.2⟩]; congr 1
    have hdiff := (Submodule.Quotient.eq _).mp ((C.pageSuccEquiv_mk (k + 1) 0 k u).symm.trans hu)
    change C.pageMk (k + 1) 0 k ⟨u.1, _⟩ - C.pageMk (k + 1) 0 k z ∈ C.incomingRange (k + 1) 0 k at hdiff
    unfold incomingRange at hdiff; rw [dif_neg (by omega), Submodule.mem_bot] at hdiff; exact sub_eq_zero.mp hdiff

theorem dga_exact_at_base {k : ℕ} (hk : 1 ≤ k)
    (hvanK : ∀ p q, 0 < p → 0 < q → p + q = k → Subsingleton (C.E 2 p q))
    (hvanK1 : ∀ p q, 0 < p → 0 < q → p + q = k + 1 → Subsingleton (C.E 2 p q)) :
    LinearMap.ker (C.baseEdge (k + 1)) = LinearMap.range (C.dgaTransgression hk hvanK hvanK1) := by
  let eF := C.fiberPageEquiv hk hvanK1; let eB := C.basePageEquiv hk hvanK
  ext x; obtain ⟨y, rfl⟩ := eB.surjective x; refine Submodule.Quotient.induction_on _ y fun z => ?_
  change C.baseEdge (k + 1) (eB (C.pageMk (k + 1) (k + 1) (k + 1) z)) = 0 ↔ _
  rw [C.basePageEquiv_mk hk hvanK z, baseEdge_mk]; constructor
  · intro hz; rcases (Submodule.Quotient.mk_eq_zero _).mp hz with ⟨w, hw⟩
    have hdw : C.d k w = z.1 := congrArg Subtype.val hw
    let wZ : C.Z (k + 1) 0 k := ⟨w, by simp [C.F_zero], show C.d k w ∈ C.F (0 + (k + 1)) (k + 1) by rw [hdw, Nat.zero_add]; exact z.2.1⟩
    refine ⟨eF (C.pageMk (k + 1) 0 k wZ), ?_⟩
    change eB (C.pageCast (k + 1) (Nat.zero_add (k + 1)) rfl (C.diff (k + 1) 0 k (eF.symm (eF (C.pageMk (k + 1) 0 k wZ))))) =
      eB (C.pageMk (k + 1) (k + 1) (k + 1) z)
    rw [LinearEquiv.symm_apply_apply, diff_mk, pageCast_mk]; congr 2; exact Subtype.ext hdw
  · rintro ⟨u, hu⟩; obtain ⟨v, rfl⟩ := eF.surjective u; refine Submodule.Quotient.induction_on _ v (fun w hw => ?_) hu
    change eB (C.pageCast (k + 1) (Nat.zero_add (k + 1)) rfl (C.diff (k + 1) 0 k (eF.symm (eF (C.pageMk (k + 1) 0 k w))))) =
      eB (C.pageMk (k + 1) (k + 1) (k + 1) z) at hw
    rw [LinearEquiv.symm_apply_apply, diff_mk, pageCast_mk] at hw
    have hden := (C.pageMk_eq_zero_iff (⟨C.d k w.1, by simpa [Nat.zero_add] using C.d_mem_Z w.2⟩ - z)).mp
      (by rw [map_sub, sub_eq_zero]; exact eB.injective hw)
    rcases Submodule.mem_sup.mp hden with ⟨a, ha, b, hb, hsum⟩
    rw [C.eq_zero_of_mem_F_of_lt (by omega) ha.1, zero_add] at hsum; rcases hb with ⟨_, v, _, rfl⟩
    change C.d k v = C.d k w.1 - z.1 at hsum
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨w.1 - v, Subtype.ext ?_⟩
    change C.d k (w.1 - v) = z.1; rw [map_sub, hsum, sub_sub_cancel]

end FilteredRatDGA

/-- Non-vacuous sanity check: algebraic Serre exactness at `H^1(sanityRatDGA)` holds with
`ker (fiberEdge 1) = range (baseEdge 1)`. -/
theorem sanityRatDGA_exact_at_one :
    LinearMap.range (sanityRatDGA.baseEdge 1) = LinearMap.ker (sanityRatDGA.fiberEdge 1) :=
  sanityRatDGA.dga_exact_at_total le_rfl (fun p hp hlt => by omega)

end SymmetryPhysics.Topology.GeometricBordism.RationalFilteredDGA
