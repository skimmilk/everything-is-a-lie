/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SerreE2EdgeMaps

/-!
# Algebraic Serre Exact Sequence on Filtered Mod-2 DGAs

Establishes the algebraic Serre exact sequence for any `FilteredMod2DGA` `C` whose interior
`E_2`-page entries vanish in total degrees `k` and `k + 1`:

1. **Page-collapse isomorphisms (`fiberPageEquiv`, `basePageEquiv`):** identifies
   `E_{k+1}^{0, k} ≃ₗ E_2^{0, k}` and `E_{k+1}^{k+1, 0} ≃ₗ E_2^{k+1, 0}`.
2. **Algebraic Serre exactness (`dgaTransgression`, `dga_exact_at_total`, `dga_exact_at_fiber`,
   `dga_exact_at_base`):** exactness of `E_2^{k, 0} → H^k(C) → E_2^{0, k} → E_2^{k+1, 0}`.
3. **Converse transgression bridge (`isTransgression_of_dga_diff`):** every `d_{k+1}` differential
   on `serreDGA p'` witnesses a simplicial transgression `IsTransgression p' b₀' k`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open SSet
open scoped BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.TransgressionSS

namespace SymmetryPhysics.Topology.GeometricBordism.FilteredDGASerre

lemma subsingleton_E_of_E2 (C : FilteredMod2DGA.{0}) {p q : ℕ}
    (h2 : Subsingleton (C.E 2 p q)) : ∀ r ≥ 2, Subsingleton (C.E r p q) := by
  intro r hr; induction r, hr using Nat.le_induction with
  | base => exact h2
  | succ k _ ih =>
    have hsub : Subsingleton (LinearMap.ker (C.diff k p (p + q))) := ⟨fun a b => Subtype.ext (ih.elim a.1 b.1)⟩
    let S := Submodule.comap (LinearMap.ker (C.diff k p (p + q))).subtype (C.incomingRange k p (p + q))
    have : Subsingleton (LinearMap.ker (C.diff k p (p + q)) ⧸ S) :=
      ⟨fun a b => Submodule.Quotient.induction_on S a fun x => Submodule.Quotient.induction_on S b fun y =>
        (Submodule.Quotient.eq S).mpr (by rw [hsub.elim x y, sub_self]; exact S.zero_mem)⟩
    exact (C.pageSuccEquiv k p (p + q)).toEquiv.subsingleton

private def pageSuccIsoOfZero (C : FilteredMod2DGA.{0}) (t p n : ℕ)
    (hinc : ∀ x ∈ C.incomingRange t p n, x = 0) (hd : ∀ y : C.Page t p n, C.diff t p n y = 0) :
    C.Page (t + 1) p n ≃ₗ[ZMod 2] C.Page t p n :=
  (C.pageSuccEquiv t p n).trans <| LinearEquiv.ofBijective
    ((LinearMap.ker (C.diff t p n)).subtype.comp <| Submodule.liftQ _ LinearMap.id (fun ⟨x, _⟩ hx => Subtype.ext (hinc x hx)))
    ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => Submodule.Quotient.induction_on _ x (fun ⟨y, _⟩ hy => by
        have hy0 : y = 0 := hy; subst hy0; exact Submodule.zero_mem _) hx),
     fun y => ⟨Submodule.Quotient.mk ⟨y, hd y⟩, rfl⟩⟩

lemma filtCohomology_eq_of_E2_vanish (C : FilteredMod2DGA.{0}) {k : ℕ} (hk : 1 ≤ k)
    (hvan : ∀ p, 0 < p → p < k → Subsingleton (C.E 2 p (k - p))) :
    C.filtCohomology 1 k = C.filtCohomology k k := by
  have hstep : ∀ p, 1 ≤ p → p < k → C.filtCohomology p k = C.filtCohomology (p + 1) k := fun p hp hpk => by
    have hE := subsingleton_E_of_E2 C (hvan p hp hpk) (k + 2) (by omega)
    have hAG : Subsingleton (C.AssocGraded p (k - p)) := (C.convergenceEquiv (r := k + 2) (by omega) (by omega)).symm.toEquiv.subsingleton
    refine le_antisymm (fun x hx => ?_) (C.filtCohomology_antitone p k)
    have hAG' : Subsingleton (C.filtCohomology p k ⧸ Submodule.comap (C.filtCohomology p k).subtype (C.filtCohomology (p + 1) k)) :=
      (show p + (k - p) = k by omega) ▸ hAG
    exact Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp (hAG'.elim (Submodule.Quotient.mk ⟨x, hx⟩) 0))
  suffices ∀ d, 1 + d ≤ k → C.filtCohomology 1 k = C.filtCohomology (1 + d) k by
    simpa [Nat.add_sub_cancel' hk] using this (k - 1) (by omega)
  intro d; induction d with
  | zero => intro _; rfl
  | succ d ih => intro hd; exact (ih (by omega)).trans (hstep (1 + d) (by omega) (by omega))

private def fiberPageEquivAux (C : FilteredMod2DGA.{0}) {k : ℕ}
    (hvan : ∀ p q, 0 < p → 0 < q → p + q = k + 1 → Subsingleton (C.E 2 p q)) :
    ∀ d : ℕ, 2 + d ≤ k + 1 → C.Page (2 + d) 0 k ≃ₗ[ZMod 2] C.Page 2 0 k := fun d =>
  match d with
  | 0 => fun _ => LinearEquiv.refl (ZMod 2) _
  | d + 1 => fun hd =>
    let t := 2 + d
    have hE := subsingleton_E_of_E2 C (hvan t (k + 1 - t) (by omega) (by omega) (by omega)) t (by omega)
    (pageSuccIsoOfZero C t 0 k
      (fun x hx => by unfold FilteredMod2DGA.incomingRange at hx; rw [dif_neg (by omega), Submodule.mem_bot] at hx; exact hx)
      (fun y => (C.pageCast t (Nat.zero_add t) (by omega : k + 1 = t + (k + 1 - t))).injective
        (hE.elim _ (C.pageCast t (Nat.zero_add t) (by omega : k + 1 = t + (k + 1 - t)) 0)))).trans
      (fiberPageEquivAux C hvan d (by omega))

private lemma fiberPageEquivAux_mk (C : FilteredMod2DGA.{0}) {k : ℕ}
    (hvan : ∀ p q, 0 < p → 0 < q → p + q = k + 1 → Subsingleton (C.E 2 p q))
    (d : ℕ) (hd : 2 + d ≤ k + 1) (z : C.Z (2 + d) 0 k) :
    fiberPageEquivAux C hvan d hd (C.pageMk (2 + d) 0 k z) = C.pageMk 2 0 k ⟨z.1, C.Z_antitone_r (by omega) 0 k z.2⟩ := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih (by omega) ⟨z.1, C.Z_antitone_r (Nat.le_succ (2 + d)) 0 k z.2⟩

private def basePageEquivAux (C : FilteredMod2DGA.{0}) {k : ℕ}
    (hvan : ∀ p q, 0 < p → 0 < q → p + q = k → Subsingleton (C.E 2 p q)) :
    ∀ d : ℕ, 2 + d ≤ k + 1 → C.Page (2 + d) (k + 1) (k + 1) ≃ₗ[ZMod 2] C.Page 2 (k + 1) (k + 1) := fun d =>
  match d with
  | 0 => fun _ => LinearEquiv.refl (ZMod 2) _
  | d + 1 => fun hd =>
    let t := 2 + d
    have hE := subsingleton_E_of_E2 C (hvan (k + 1 - t) (t - 1) (by omega) (by omega) (by omega)) t (by omega)
    (pageSuccIsoOfZero C t (k + 1) (k + 1)
      (fun x hx => by
        unfold FilteredMod2DGA.incomingRange at hx; rw [dif_pos (by omega)] at hx; rcases hx with ⟨w, rfl⟩
        have hw0 : w = 0 := (C.pageCast t rfl (by omega : k = (k + 1 - t) + (t - 1))).injective
          (hE.elim _ (C.pageCast t rfl (by omega : k = (k + 1 - t) + (t - 1)) 0))
        rw [hw0, map_zero])
      (fun y => Submodule.Quotient.induction_on _ y fun z => by
        change C.diff t (k + 1) (k + 1) (C.pageMk t (k + 1) (k + 1) z) = 0
        rw [FilteredMod2DGA.diff_mk, FilteredMod2DGA.pageMk_eq_zero_iff]
        change C.d (k + 1) z.1 ∈ C.denom t (k + 1 + t) (k + 1 + 1)
        rw [C.eq_zero_of_mem_F_of_lt (by omega) z.2.2]; exact (C.denom _ _ _).zero_mem)).trans
      (basePageEquivAux C hvan d (by omega))

private lemma basePageEquivAux_mk (C : FilteredMod2DGA.{0}) {k : ℕ}
    (hvan : ∀ p q, 0 < p → 0 < q → p + q = k → Subsingleton (C.E 2 p q))
    (d : ℕ) (hd : 2 + d ≤ k + 1) (z : C.Z (2 + d) (k + 1) (k + 1)) :
    basePageEquivAux C hvan d hd (C.pageMk (2 + d) (k + 1) (k + 1) z) =
      C.pageMk 2 (k + 1) (k + 1) ⟨z.1, C.Z_antitone_r (by omega) (k + 1) (k + 1) z.2⟩ := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih (by omega) ⟨z.1, C.Z_antitone_r (Nat.le_succ (2 + d)) _ _ z.2⟩

private def pageRCast (C : FilteredMod2DGA.{0}) {r₁ r₂ : ℕ} (hr : r₁ = r₂) (p n : ℕ) :
    C.Page r₁ p n ≃ₗ[ZMod 2] C.Page r₂ p n :=
  hr ▸ LinearEquiv.refl (ZMod 2) _

private lemma pageRCast_mk (C : FilteredMod2DGA.{0}) {r₁ r₂ : ℕ} (hr : r₁ = r₂) (p n : ℕ) (z : C.Z r₁ p n) :
    pageRCast C hr p n (C.pageMk r₁ p n z) = C.pageMk r₂ p n ⟨z.1, hr ▸ z.2⟩ := by
  subst hr; rfl

/-- Canonical identification `E_{k+1}^{0, k} ≃ₗ E_2^{0, k}` under interior `E_2` vanishing in degree `k + 1`. -/
def fiberPageEquiv (C : FilteredMod2DGA.{0}) {k : ℕ} (hk : 1 ≤ k)
    (hvan : ∀ p q, 0 < p → 0 < q → p + q = k + 1 → Subsingleton (C.E 2 p q)) :
    C.Page (k + 1) 0 k ≃ₗ[ZMod 2] C.Page 2 0 k :=
  (pageRCast C (by omega : k + 1 = 2 + (k - 1)) 0 k).trans (fiberPageEquivAux C hvan (k - 1) (by omega))

lemma fiberPageEquiv_mk (C : FilteredMod2DGA.{0}) {k : ℕ} (hk : 1 ≤ k)
    (hvan : ∀ p q, 0 < p → 0 < q → p + q = k + 1 → Subsingleton (C.E 2 p q)) (z : C.Z (k + 1) 0 k) :
    fiberPageEquiv C hk hvan (C.pageMk (k + 1) 0 k z) = C.pageMk 2 0 k ⟨z.1, C.Z_antitone_r (by omega) 0 k z.2⟩ := by
  change fiberPageEquivAux C hvan (k - 1) (by omega) (pageRCast C (by omega) 0 k (C.pageMk (k + 1) 0 k z)) = _
  rw [pageRCast_mk, fiberPageEquivAux_mk]

/-- Canonical identification `E_{k+1}^{k+1, 0} ≃ₗ E_2^{k+1, 0}` under interior `E_2` vanishing in degree `k`. -/
def basePageEquiv (C : FilteredMod2DGA.{0}) {k : ℕ} (hk : 1 ≤ k)
    (hvan : ∀ p q, 0 < p → 0 < q → p + q = k → Subsingleton (C.E 2 p q)) :
    C.Page (k + 1) (k + 1) (k + 1) ≃ₗ[ZMod 2] C.Page 2 (k + 1) (k + 1) :=
  (pageRCast C (by omega : k + 1 = 2 + (k - 1)) (k + 1) (k + 1)).trans (basePageEquivAux C hvan (k - 1) (by omega))

lemma basePageEquiv_mk (C : FilteredMod2DGA.{0}) {k : ℕ} (hk : 1 ≤ k)
    (hvan : ∀ p q, 0 < p → 0 < q → p + q = k → Subsingleton (C.E 2 p q)) (z : C.Z (k + 1) (k + 1) (k + 1)) :
    basePageEquiv C hk hvan (C.pageMk (k + 1) (k + 1) (k + 1) z) =
      C.pageMk 2 (k + 1) (k + 1) ⟨z.1, C.Z_antitone_r (by omega) (k + 1) (k + 1) z.2⟩ := by
  change basePageEquivAux C hvan (k - 1) (by omega) (pageRCast C (by omega) (k + 1) (k + 1) (C.pageMk (k + 1) (k + 1) (k + 1) z)) = _
  rw [pageRCast_mk, basePageEquivAux_mk]

/-- Algebraic transgression differential `d_{k+1} : E_2^{0, k} →ₗ E_2^{k+1, 0}`. -/
def dgaTransgression (C : FilteredMod2DGA.{0}) {k : ℕ} (hk : 1 ≤ k)
    (hvanK : ∀ p q, 0 < p → 0 < q → p + q = k → Subsingleton (C.E 2 p q))
    (hvanK1 : ∀ p q, 0 < p → 0 < q → p + q = k + 1 → Subsingleton (C.E 2 p q)) :
    C.Page 2 0 k →ₗ[ZMod 2] C.Page 2 (k + 1) (k + 1) :=
  (basePageEquiv C hk hvanK).toLinearMap.comp <|
    ((C.pageCast (k + 1) (Nat.zero_add (k + 1)) rfl).toLinearMap.comp (C.diff (k + 1) 0 k)).comp
      (fiberPageEquiv C hk hvanK1).symm.toLinearMap

/-- Algebraic Serre exactness at `H^k(C)`: `im(baseEdge k) = ker(fiberEdge k)`. -/
theorem dga_exact_at_total (C : FilteredMod2DGA.{0}) {k : ℕ} (hk : 1 ≤ k)
    (hvan : ∀ p, 0 < p → p < k → Subsingleton (C.E 2 p (k - p))) :
    LinearMap.range (C.baseEdge k) = LinearMap.ker (C.fiberEdge k) := by
  have h1 : LinearMap.range (C.baseEdge k) = C.filtCohomology k k := by
    ext x; refine Submodule.Quotient.induction_on _ x fun z => ?_; constructor
    · rintro ⟨y, hy⟩; refine Submodule.Quotient.induction_on _ y (fun w hw => ?_) hy
      change C.baseEdge k (C.pageMk 2 k k w) = _ at hw
      rw [← hw, FilteredMod2DGA.baseEdge_mk]; exact ⟨⟨w.1, C.eq_zero_of_mem_F_of_lt (by omega) w.2.2⟩, w.2.1, rfl⟩
    · rintro ⟨w, hwF, hwq⟩
      exact ⟨C.pageMk 2 k k ⟨w.1, hwF, by change C.d k w.1 ∈ C.F (k + 2) (k + 1); rw [show C.d k w.1 = 0 from w.2]; exact (C.F _ _).zero_mem⟩,
        by rw [FilteredMod2DGA.baseEdge_mk]; exact hwq⟩
  have h2 : LinearMap.ker (C.fiberEdge k) = C.filtCohomology 1 k := by
    ext x; refine Submodule.Quotient.induction_on _ x fun z => ?_
    change C.fiberEdge k (C.cohomologyMk k z) = 0 ↔ C.cohomologyMk k z ∈ C.filtCohomology 1 k
    rw [FilteredMod2DGA.fiberEdge_mk, FilteredMod2DGA.pageMk_eq_zero_iff]; constructor
    · intro hden; rcases Submodule.mem_sup.mp hden with ⟨u, hu, b, hb, hzu⟩
      cases k with
      | zero => omega
      | succ k' =>
        rcases hb with ⟨_, w, _, rfl⟩
        have hdu : C.d (k' + 1) u = 0 := by
          have hz : C.d (k' + 1) z.1 = 0 := z.2; have hzu' : u + C.d k' w = z.1 := hzu
          rw [← hzu', map_add, C.d_d, add_zero] at hz; exact hz
        refine ⟨⟨u, hdu⟩, hu.1, (Submodule.Quotient.eq _).mpr ⟨w, Subtype.ext ?_⟩⟩
        change C.d k' w = u - z.1; rw [C.zmod2_sub_eq_add, ← hzu, ← add_assoc, C.zmod2_add_self, zero_add]
    · rintro ⟨w, hwF, hwq⟩
      cases k with
      | zero => omega
      | succ k' =>
        rcases (Submodule.Quotient.eq _).mp hwq with ⟨u, hu⟩
        have hdu : C.d k' u = w.1 + z.1 := by
          have h := congrArg Subtype.val hu; change C.d k' u = w.1 - z.1 at h; rw [C.zmod2_sub_eq_add] at h; exact h
        rw [show z.1 = w.1 + C.d k' u by rw [hdu, ← add_assoc, C.zmod2_add_self, zero_add]]
        exact Submodule.add_mem_sup ⟨hwF, show C.d (k' + 1) w.1 ∈ C.F (0 + 1 + 1) (k' + 1 + 1) by
          rw [show C.d (k' + 1) w.1 = 0 from w.2]; exact (C.F _ _).zero_mem⟩ ⟨by simp [C.F_zero], u, by simp [C.F_zero], rfl⟩
  rw [h1, h2, filtCohomology_eq_of_E2_vanish C hk hvan]

/-- Algebraic Serre exactness at `E_2^{0, k}`: `im(fiberEdge k) = ker(dgaTransgression)`. -/
theorem dga_exact_at_fiber (C : FilteredMod2DGA.{0}) {k : ℕ} (hk : 1 ≤ k)
    (hvanK : ∀ p q, 0 < p → 0 < q → p + q = k → Subsingleton (C.E 2 p q))
    (hvanK1 : ∀ p q, 0 < p → 0 < q → p + q = k + 1 → Subsingleton (C.E 2 p q)) :
    LinearMap.range (C.fiberEdge k) = LinearMap.ker (dgaTransgression C hk hvanK hvanK1) := by
  let eF := fiberPageEquiv C hk hvanK1
  ext x; obtain ⟨y, rfl⟩ := eF.surjective x; refine Submodule.Quotient.induction_on _ y fun z => ?_
  have heq : dgaTransgression C hk hvanK hvanK1 (eF (C.pageMk (k + 1) 0 k z)) = 0 ↔
      C.diff (k + 1) 0 k (C.pageMk (k + 1) 0 k z) = 0 := by simp [dgaTransgression, eF]
  change (∃ u, C.fiberEdge k u = eF (C.pageMk (k + 1) 0 k z)) ↔ dgaTransgression C hk hvanK hvanK1 (eF (C.pageMk (k + 1) 0 k z)) = 0
  rw [heq]; constructor
  · rintro ⟨u, hu⟩; refine Submodule.Quotient.induction_on _ u (fun w hw => ?_) hu
    change C.fiberEdge k (C.cohomologyMk k w) = _ at hw; rw [FilteredMod2DGA.fiberEdge_mk] at hw
    have hwz : C.pageMk (k + 1) 0 k ⟨w.1, by simp [C.F_zero], show C.d k w.1 ∈ C.F (0 + (k + 1)) (k + 1) by
        rw [show C.d k w.1 = 0 from w.2]; exact (C.F _ _).zero_mem⟩ =
      C.pageMk (k + 1) 0 k z := eF.injective ((fiberPageEquiv_mk C hk hvanK1 _).trans hw)
    rw [← hwz, FilteredMod2DGA.diff_mk, FilteredMod2DGA.pageMk_eq_zero_iff]
    change C.d k w.1 ∈ C.denom (k + 1) (0 + (k + 1)) (k + 1); rw [show C.d k w.1 = 0 from w.2]; exact (C.denom _ _ _).zero_mem
  · intro hdz
    obtain ⟨w, hw⟩ := (C.pageSuccEquiv (k + 1) 0 k).surjective (Submodule.Quotient.mk ⟨C.pageMk (k + 1) 0 k z, hdz⟩)
    refine Submodule.Quotient.induction_on _ w (fun u hu => ?_) hw
    refine ⟨C.cohomologyMk k ⟨u.1, C.eq_zero_of_mem_F_of_lt (by omega) u.2.2⟩, ?_⟩
    rw [FilteredMod2DGA.fiberEdge_mk, ← fiberPageEquiv_mk C hk hvanK1 ⟨u.1, C.Z_antitone_r (Nat.le_succ _) 0 k u.2⟩]
    congr 1
    have hdiff := (Submodule.Quotient.eq _).mp ((FilteredMod2DGA.pageSuccEquiv_mk C (k + 1) 0 k u).symm.trans hu)
    change C.pageMk (k + 1) 0 k ⟨u.1, _⟩ - C.pageMk (k + 1) 0 k z ∈ C.incomingRange (k + 1) 0 k at hdiff
    unfold FilteredMod2DGA.incomingRange at hdiff; rw [dif_neg (by omega), Submodule.mem_bot] at hdiff
    exact sub_eq_zero.mp hdiff

/-- Algebraic Serre exactness at `E_2^{k+1, 0}`: `ker(baseEdge (k + 1)) = im(dgaTransgression)`. -/
theorem dga_exact_at_base (C : FilteredMod2DGA.{0}) {k : ℕ} (hk : 1 ≤ k)
    (hvanK : ∀ p q, 0 < p → 0 < q → p + q = k → Subsingleton (C.E 2 p q))
    (hvanK1 : ∀ p q, 0 < p → 0 < q → p + q = k + 1 → Subsingleton (C.E 2 p q)) :
    LinearMap.ker (C.baseEdge (k + 1)) = LinearMap.range (dgaTransgression C hk hvanK hvanK1) := by
  let eF := fiberPageEquiv C hk hvanK1; let eB := basePageEquiv C hk hvanK
  ext x; obtain ⟨y, rfl⟩ := eB.surjective x; refine Submodule.Quotient.induction_on _ y fun z => ?_
  change C.baseEdge (k + 1) (eB (C.pageMk (k + 1) (k + 1) (k + 1) z)) = 0 ↔ _
  rw [basePageEquiv_mk C hk hvanK z, FilteredMod2DGA.baseEdge_mk]; constructor
  · intro hz; rcases (Submodule.Quotient.mk_eq_zero _).mp hz with ⟨w, hw⟩
    have hdw : C.d k w = z.1 := congrArg Subtype.val hw
    let wZ : C.Z (k + 1) 0 k := ⟨w, by simp [C.F_zero], show C.d k w ∈ C.F (0 + (k + 1)) (k + 1) by rw [hdw, Nat.zero_add]; exact z.2.1⟩
    refine ⟨eF (C.pageMk (k + 1) 0 k wZ), ?_⟩
    change eB (C.pageCast (k + 1) (Nat.zero_add (k + 1)) rfl (C.diff (k + 1) 0 k (eF.symm (eF (C.pageMk (k + 1) 0 k wZ))))) =
      eB (C.pageMk (k + 1) (k + 1) (k + 1) z)
    rw [LinearEquiv.symm_apply_apply, FilteredMod2DGA.diff_mk, FilteredMod2DGA.pageCast_mk]; congr 2; exact Subtype.ext hdw
  · rintro ⟨u, hu⟩; obtain ⟨v, rfl⟩ := eF.surjective u; refine Submodule.Quotient.induction_on _ v (fun w hw => ?_) hu
    change eB (C.pageCast (k + 1) (Nat.zero_add (k + 1)) rfl (C.diff (k + 1) 0 k (eF.symm (eF (C.pageMk (k + 1) 0 k w))))) =
      eB (C.pageMk (k + 1) (k + 1) (k + 1) z) at hw
    rw [LinearEquiv.symm_apply_apply, FilteredMod2DGA.diff_mk, FilteredMod2DGA.pageCast_mk] at hw
    have hden := (C.pageMk_eq_zero_iff (⟨C.d k w.1, by simpa [Nat.zero_add] using C.d_mem_Z w.2⟩ - z)).mp
      (by rw [map_sub, sub_eq_zero]; exact eB.injective hw)
    rcases Submodule.mem_sup.mp hden with ⟨a, ha, b, hb, hsum⟩
    rw [C.eq_zero_of_mem_F_of_lt (by omega) ha.1, zero_add] at hsum; rcases hb with ⟨_, v, _, rfl⟩
    change C.d k v = C.d k w.1 - z.1 at hsum
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨w.1 + v, Subtype.ext ?_⟩
    change C.d k (w.1 + v) = z.1; rw [map_add, hsum, C.zmod2_sub_eq_add, ← add_assoc, C.zmod2_add_self, zero_add]

/-- Every `d_{k+1}` differential on `serreDGA p'` witnesses `IsTransgression p' b₀' k`. -/
theorem isTransgression_of_dga_diff {E' B' : SSet.{0}} (p' : E' ⟶ B') (b₀' : B' _⦋0⦌)
    {k : ℕ} (hk : 1 ≤ k) (α : (serreDGA p').Z (k + 1) 0 k) (y : Mod2CapProduct.Cohomology B' (k + 1))
    (hdiff : (serreDGA p').pageCast (k + 1) (Nat.zero_add (k + 1)) rfl ((serreDGA p').diff (k + 1) 0 k
        ((serreDGA p').pageMk (k + 1) 0 k α)) = serreBaseEdgeMap p' (k + 1) (k + 1) (by omega) y) :
    IsTransgression p' b₀' k
      (serreFiberEdgeMap p' b₀' k ((serreDGA p').pageMk 2 0 k ⟨α.1, (serreDGA p').Z_antitone_r (by omega) 0 k α.2⟩)) y := by
  obtain ⟨w, rfl⟩ := (normCohomologyEquiv B' (k + 1)).surjective y
  refine Submodule.Quotient.induction_on _ w (fun η hdiff => ?_) hdiff
  rw [FilteredMod2DGA.diff_mk, FilteredMod2DGA.pageCast_mk] at hdiff
  have hbase : serreBaseEdgeMap p' (k + 1) (k + 1) (by omega) (normCohomologyEquiv B' (k + 1) (normCohomologyMk B' (k + 1) η)) =
      (serreDGA p').pageMk (k + 1) (k + 1) (k + 1) ⟨normCochainMap p' (k + 1) η.1, normCochainMap_mem_baseFilt p' (k + 1) η.1, by
        change normCoboundary E' (k + 1) (normCochainMap p' (k + 1) η.1) ∈ baseFilt p' ((k + 1) + (k + 1)) (k + 1 + 1)
        rw [← normCochainMap_coboundary, show normCoboundary B' (k + 1) η.1 = 0 from η.2, map_zero]; exact (baseFilt _ _ _).zero_mem⟩ := by
    unfold serreBaseEdgeMap; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
  change _ = serreBaseEdgeMap p' (k + 1) (k + 1) (by omega) (normCohomologyEquiv B' (k + 1) (normCohomologyMk B' (k + 1) η)) at hdiff
  rw [hbase] at hdiff
  let C := serreDGA p'
  let y0 : C.A (k + 1) := normCochainMap p' (k + 1) η.1
  have hden : C.d k α.1 - y0 ∈ C.denom (k + 1) (k + 1) (k + 1) := by
    let z1 : C.Z (k + 1) (k + 1) (k + 1) := ⟨C.d k α.1, by simpa [Nat.zero_add] using C.d_mem_Z α.2⟩
    let z2 : C.Z (k + 1) (k + 1) (k + 1) := ⟨y0, normCochainMap_mem_baseFilt p' (k + 1) η.1, by
      change normCoboundary E' (k + 1) (normCochainMap p' (k + 1) η.1) ∈ baseFilt p' ((k + 1) + (k + 1)) (k + 1 + 1)
      rw [← normCochainMap_coboundary, show normCoboundary B' (k + 1) η.1 = 0 from η.2, map_zero]; exact (baseFilt _ _ _).zero_mem⟩
    exact (C.pageMk_eq_zero_iff (z1 - z2)).mp (by rw [map_sub, sub_eq_zero]; exact hdiff)
  rcases Submodule.mem_sup.mp hden with ⟨a, ha, b, hb, hsum⟩
  have ha0 : a = 0 := C.eq_zero_of_mem_F_of_lt (by omega) ha.1
  rcases hb with ⟨_, γ, hγF, rfl⟩
  let a0 : NormCochain E' k := α.1; let γ' : NormCochain E' k := γ; let α' : NormCochain E' k := a0 + γ'
  have hsum_val : ∀ σ, Mod2CapProduct.coboundary E' k γ'.1 σ = Mod2CapProduct.coboundary E' k a0.1 σ - Mod2CapProduct.cochainMap p' (k + 1) η.1.1 σ := fun σ => by
    have h0 : (a : NormCochain E' (k + 1)).1 σ + Mod2CapProduct.coboundary E' k γ'.1 σ =
        Mod2CapProduct.coboundary E' k a0.1 σ - Mod2CapProduct.cochainMap p' (k + 1) η.1.1 σ :=
      congrFun (congrArg Subtype.val hsum) σ
    rw [show (a : NormCochain E' (k + 1)).1 σ = 0 from congrFun (congrArg Subtype.val ha0) σ, zero_add] at h0; exact h0
  have hγF' : γ' ∈ baseFilt p' 1 k := by
    change γ ∈ (serreDGA p').F 1 k; simpa [Nat.add_sub_cancel_left] using hγF
  have hγ0 : normCochainMap (fiberSubcomplex p' b₀').ι k γ' = 0 := baseFilt_vanish_on_fiber p' b₀' le_rfl hγF'
  have hdα' : Mod2CapProduct.coboundary E' k α'.1 = Mod2CapProduct.cochainMap p' (k + 1) η.1.1 := funext fun σ => by
    change Mod2CapProduct.coboundary E' k (a0.1 + γ'.1) σ = _
    rw [map_add, Pi.add_apply, hsum_val σ, zmod2_sub_eq_add, ← add_assoc, zmod2_add_self, zero_add]
  have hη_rel : η.1.1 ∈ relCochains B' (basepointSubcomplex B' b₀') (k + 1) := funext fun ⟨σ, hσ⟩ => by
    rcases (Subcomplex.mem_ofSimplex_obj_iff b₀' σ).mp hσ with ⟨φ, hφ⟩; exact η.1.2 σ ⟨0, by omega, φ, b₀', hφ⟩
  have hB_eq : (relToAbsBasepointEquiv B' b₀' k).symm (normCohomologyEquiv B' (k + 1) (normCohomologyMk B' (k + 1) η)) =
      relCohomologyMk B' (basepointSubcomplex B' b₀') (k + 1) ⟨η.1.1, hη_rel, congrArg Subtype.val η.2⟩ :=
    (relToAbsBasepointEquiv B' b₀' k).injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
  unfold IsTransgression; change _ = pairRelMap p' _ (k + 1) ((relToAbsBasepointEquiv B' b₀' k).symm (normCohomologyEquiv B' (k + 1) (normCohomologyMk B' (k + 1) η)))
  rw [hB_eq]
  change relCohomologyMk E' (fiberSubcomplex p' b₀') (k + 1) ⟨Mod2CapProduct.coboundary E' k (extendZero E' (fiberSubcomplex p' b₀') k (Mod2CapProduct.cochainMap (fiberSubcomplex p' b₀').ι k a0.1)),
      by change Mod2CapProduct.cochainMap (fiberSubcomplex p' b₀').ι (k + 1) _ = 0
         rw [Mod2CapProduct.cochainMap_coboundary, cochainMap_extendZero, ← Mod2CapProduct.cochainMap_coboundary]
         exact congrArg Subtype.val (baseFilt_vanish_on_fiber p' b₀' (by decide : 1 ≤ 0 + 2) ((serreDGA p').Z_antitone_r (by omega) 0 k α.2).2),
      Mod2CapProduct.coboundary_coboundary E' k _⟩ =
    relCohomologyMk E' (fiberSubcomplex p' b₀') (k + 1) ⟨Mod2CapProduct.cochainMap p' (k + 1) η.1.1,
      funext fun ⟨σ, hσ⟩ => congrFun hη_rel ⟨p'.app (op ⦋k + 1⦌) σ, hσ⟩,
      by change Mod2CapProduct.coboundary E' (k + 1) _ = 0
         rw [← Mod2CapProduct.cochainMap_coboundary, show Mod2CapProduct.coboundary B' (k + 1) η.1.1 = 0 from congrArg Subtype.val η.2, map_zero]⟩
  rw [← sub_eq_zero, ← map_sub, relCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨⟨extendZero E' (fiberSubcomplex p' b₀') k (Mod2CapProduct.cochainMap (fiberSubcomplex p' b₀').ι k a0.1) + α'.1,
    funext fun ⟨σ, hσ⟩ => by
      change extendZero E' (fiberSubcomplex p' b₀') k _ σ + (a0.1 σ + γ'.1 σ) = 0
      simp only [extendZero, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hσ, show γ'.1 σ = 0 from congrFun (congrArg Subtype.val hγ0) ⟨σ, hσ⟩, add_zero]
      exact zmod2_add_self _⟩,
    Subtype.ext (funext fun σ => by
      change Mod2CapProduct.coboundary E' k
        (extendZero E' (fiberSubcomplex p' b₀') k (Mod2CapProduct.cochainMap (fiberSubcomplex p' b₀').ι k a0.1) + α'.1) σ =
        Mod2CapProduct.coboundary E' k (extendZero E' (fiberSubcomplex p' b₀') k _) σ - Mod2CapProduct.cochainMap p' (k + 1) η.1.1 σ
      rw [map_add, Pi.add_apply, hdα', zmod2_sub_eq_add])⟩

/-- Non-vacuous sanity check: `dga_exact_at_total` at `k = 1` holds unconditionally for any
filtered mod-2 DGA (since there is no integer `p` with `0 < p < 1`). -/
theorem filteredDGASerre_sanity (C : FilteredMod2DGA.{0}) :
    LinearMap.range (C.baseEdge 1) = LinearMap.ker (C.fiberEdge 1) :=
  dga_exact_at_total C le_rfl (fun _ hp hpk => by omega)

end SymmetryPhysics.Topology.GeometricBordism.FilteredDGASerre
