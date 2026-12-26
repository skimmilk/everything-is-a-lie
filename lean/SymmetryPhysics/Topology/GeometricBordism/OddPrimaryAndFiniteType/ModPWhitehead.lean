/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPWhiteheadCore

/-!
# Unconditional `K(B, m)` Vanishing and Three-Step Odd-Primary Whitehead Killing

Building on `ModPWhiteheadCore`, establishes:

1. **Unconditional `H^{m+2}` and `H^{m+3}` vanishing for `K(B, m)` (`emNsmul`,
   `simplicialEM_zmod_pow_modP_vanish_two_three`, `fg_em_modP_vanish_two_three`):** for every odd
   prime `p`, every `m ≥ 7`, and every finitely generated abelian group `B`, both
   `H^{m+2}(K(B, m); 𝔽_p)` and `H^{m+3}(K(B, m); 𝔽_p)` vanish.
2. **Three-step Whitehead killing (`no_p_torsion_of_mspin_modP_profile`):** any `(k - 1)`-connected
   Kan complex `X` (`k ≥ 8`) with finitely generated `π_{m+2}(X)` (`m + 2 ≤ k + 5`), a pointed map
   `f : X ⟶ K(ℤ, k)` inducing a bijection on `H^k(-; 𝔽_p)`, and `H^{k+d}(X; 𝔽_p) = 0` for
   `d ∈ {1, 2, 5}` has finite `π_{k+5}(X)` of order coprime to `p`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism
open KanHomotopy SimplicialHurewicz SimplicialEM SimplicialEMLoop KanLoop KanLoopPi
open SingleGroupKan SimplicialPostnikov KanSpectrumHofib Mod2Whitehead
open SimplicialSerre ModPTopology ModPSerre ModPKZ

namespace SymmetryPhysics.Topology.GeometricBordism.ModPWhitehead

/-! ### 1. Unconditional `H^{m+2}` and `H^{m+3}` Vanishing for `K(B, m)` (`B` FG, `m ≥ 7`) -/

section FGEMVanishing

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- Multiplication-by-`r` endomorphism `× r : K(G, n) ⟶ K(G, n)`. -/
def emNsmul (G : Type) [AddCommGroup G] (r n : ℕ) : simplicialEM G n ⟶ simplicialEM G n where
  app _ := TypeCat.ofHom fun α => r • α
  naturality _ _ _ := by ext α; apply Subtype.ext; funext _; rfl

lemma emNsmul_base (G : Type) [AddCommGroup G] (r n : ℕ) :
    (emNsmul G r n).app (op ⦋0⦌) (simplicialEMBase G n) = simplicialEMBase G n :=
  Subtype.ext (funext fun _ => nsmul_zero r)

private lemma kanPi_emNsmul (G : Type) [AddCommGroup G] (r m n : ℕ)
    (a : Additive (kanPi (simplicialEM G m) (simplicialEMBase G m) (n + 1))) :
    (kanPiMonoidHom (emNsmul G r m) (emNsmul_base G r m) n).toAdditive a = r • a := by
  induction r with
  | zero =>
    change Additive.ofMul (kanPiMap (emNsmul G 0 m) (emNsmul_base G 0 m) (n + 1) (Additive.toMul a)) = 0
    refine Quot.inductionOn (Additive.toMul a) fun s => ?_
    change Additive.ofMul (kanPiMk _) = Additive.ofMul (kanPiMk RelativeMorphism.const)
    congr 2; apply RelativeMorphism.ext; ext q x; apply Subtype.ext; funext φ; exact zero_nsmul _
  | succ r ih =>
    rw [succ_nsmul, ← ih]
    obtain ⟨a', rfl⟩ := Additive.ofMul.surjective a
    refine Quot.inductionOn a' fun s => ?_
    change Additive.ofMul (kanPiMk (ptSimplexMap (emNsmul G (r + 1) m) (emNsmul_base G (r + 1) m) s)) =
      Additive.ofMul (kanPiMk (ptSimplexMap (emNsmul G r m) (emNsmul_base G r m) s) * kanPiMk s)
    rw [kanPi_simplicialEM_mul_eq_add G m n]
    congr 1; apply (simplicialEM_relRepresentability G Δ[n + 1] ∂Δ[n + 1] m).injective
    have hadd_rep : simplicialEM_relRepresentability G Δ[n + 1] ∂Δ[n + 1] m
        (@Add.add (SimplicialHomotopyGroup G (n + 1) m) _ (kanPiMk (ptSimplexMap (emNsmul G r m) (emNsmul_base G r m) s)) (kanPiMk s)) =
        simplicialEM_relRepresentability G Δ[n + 1] ∂Δ[n + 1] m (kanPiMk (ptSimplexMap (emNsmul G r m) (emNsmul_base G r m) s)) +
        simplicialEM_relRepresentability G Δ[n + 1] ∂Δ[n + 1] m (kanPiMk s) := by
      let e := simplicialEM_relRepresentability G Δ[n + 1] ∂Δ[n + 1] m
      exact e.apply_symm_apply (e (kanPiMk (ptSimplexMap (emNsmul G r m) (emNsmul_base G r m) s)) + e (kanPiMk s))
    rw [hadd_rep]
    have hmap : ∀ k, (simplicialEMHomEquivCocycles G Δ[n + 1] m (s.map ≫ emNsmul G k m)).1 =
        k • (simplicialEMHomEquivCocycles G Δ[n + 1] m s.map).1 := fun _ => funext fun _ => rfl
    change QuotientAddGroup.mk' (RelCoboundaries G Δ[n + 1] ∂Δ[n + 1] m) _ =
      QuotientAddGroup.mk' (RelCoboundaries G Δ[n + 1] ∂Δ[n + 1] m) _ +
      QuotientAddGroup.mk' (RelCoboundaries G Δ[n + 1] ∂Δ[n + 1] m) _
    rw [← map_add]; congr 1; apply Subtype.ext
    change (simplicialEMHomEquivCocycles G Δ[n + 1] m (s.map ≫ emNsmul G (r + 1) m)).1 =
      (simplicialEMHomEquivCocycles G Δ[n + 1] m (s.map ≫ emNsmul G r m)).1 + (simplicialEMHomEquivCocycles G Δ[n + 1] m s.map).1
    rw [hmap (r + 1), hmap r, succ_nsmul]

/-- For every odd prime `p`, `m ≥ 7`, and `r : ℕ`, `H^{m+2}(K(ℤ/p^r, m); 𝔽_p) = 0` and
`H^{m+3}(K(ℤ/p^r, m); 𝔽_p) = 0`. -/
theorem simplicialEM_zmod_pow_modP_vanish_two_three (hp2 : p ≠ 2) {m r : ℕ} (hm : 7 ≤ m) :
    Subsingleton (ModPCohomology p (simplicialEM (ZMod (p ^ r)) m) (m + 2)) ∧
    Subsingleton (ModPCohomology p (simplicialEM (ZMod (p ^ r)) m) (m + 3)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hp : Nat.Prime p := Fact.out
  have hpr_ne : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  let f := emNsmul ℤ (p ^ r) (m' + 2); let y₀ := simplicialEMBase ℤ (m' + 2)
  have hf0 : f.app (op ⦋0⦌) y₀ = y₀ := emNsmul_base ℤ (p ^ r) (m' + 2)
  let F := kanHofibR f y₀; let f₀ := kanHofibRBase f hf0
  have _ : KanComplex F := kanHofibR_kanComplex f y₀
  have hL0 := kanLoopSpaceR_connected y₀ (kanPi_simplicialEM_ne ℤ (by omega))
  have hFne : ∀ k ≠ m' + 1, Subsingleton (kanPi F f₀ k) := fun k hk => by
    cases k with
    | zero => exact kanHofibR_connected f hf0 (kanPi_simplicialEM_ne ℤ (by omega)) hL0
    | succ k' =>
      have hconst : ∀ a : kanPi F f₀ (k' + 1), a = 1 := fun a => by
        have hpa : kanPiMonoidHom f hf0 k' (kanPiMonoidHom (kanHofibRProj f y₀) (x₀ := f₀) (y₀ := y₀) rfl k' a) = 1 :=
          (kanHofibR_exact_at_source f hf0 k' _).mpr ⟨a, rfl⟩
        have hproj : kanPiMonoidHom (kanHofibRProj f y₀) (x₀ := f₀) (y₀ := y₀) rfl k' a = 1 := by
          by_cases hk1 : k' = m' + 1
          · subst hk1
            have hadd : (kanPiMonoidHom f hf0 (m' + 1)).toAdditive (Additive.ofMul (kanPiMonoidHom (kanHofibRProj f y₀) (x₀ := f₀) (y₀ := y₀) rfl (m' + 1) a)) = 0 :=
              congrArg Additive.ofMul hpa
            rw [kanPi_emNsmul ℤ (p ^ r) (m' + 2) (m' + 1)] at hadd
            have hz := congrArg (kanPi_simplicialEM_self_succ ℤ (m' + 1)) hadd
            rw [map_nsmul, map_zero, nsmul_eq_mul] at hz
            exact Additive.ofMul.injective ((kanPi_simplicialEM_self_succ ℤ (m' + 1)).injective
              (((mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hpr_ne)).trans (map_zero _).symm))
          · exact (kanPi_simplicialEM_ne ℤ (by omega)).elim _ 1
        obtain ⟨y, rfl⟩ := (kanHofibR_exact_at_hofib f hf0 k' a).mp hproj
        rw [(kanPi_simplicialEM_ne ℤ (by omega)).elim y 1, map_one]
      exact ⟨fun a b => (hconst a).trans (hconst b).symm⟩
  let δ : ℤ →+ Additive (kanPi F f₀ (m' + 1)) :=
    (kanHofibRDelta f hf0 m').toAdditive.comp (kanPi_simplicialEM_self_succ ℤ (m' + 1)).symm.toAddMonoidHom
  have hδ_surj : Function.Surjective δ := fun a => by
    obtain ⟨y, hy⟩ := (kanHofibR_exact_at_hofib f hf0 m' (Additive.toMul a)).mp ((kanPi_simplicialEM_ne ℤ (by omega)).elim _ 1)
    exact ⟨kanPi_simplicialEM_self_succ ℤ (m' + 1) (Additive.ofMul y), by
      change Additive.ofMul (kanHofibRDelta f hf0 m' _) = a
      simp [AddEquiv.symm_apply_apply, hy]⟩
  have hδ_ker : ∀ z : ℤ, δ z = 0 ↔ ((p ^ r : ℕ) : ℤ) ∣ z := fun z => by
    change kanHofibRDelta f hf0 m' (Additive.toMul ((kanPi_simplicialEM_self_succ ℤ (m' + 1)).symm z)) = 1 ↔ _
    rw [kanHofibR_exact_at_target f hf0 m']; constructor
    · rintro ⟨x, hx⟩
      have h1 := congrArg (kanPi_simplicialEM_self_succ ℤ (m' + 1)) (congrArg Additive.ofMul hx)
      change (kanPi_simplicialEM_self_succ ℤ (m' + 1)) ((kanPiMonoidHom f hf0 (m' + 1)).toAdditive (Additive.ofMul x)) =
        (kanPi_simplicialEM_self_succ ℤ (m' + 1)) ((kanPi_simplicialEM_self_succ ℤ (m' + 1)).symm z) at h1
      rw [kanPi_emNsmul ℤ (p ^ r) (m' + 2) (m' + 1), map_nsmul, nsmul_eq_mul, AddEquiv.apply_symm_apply] at h1
      exact ⟨kanPi_simplicialEM_self_succ ℤ (m' + 1) (Additive.ofMul x), h1.symm⟩
    · rintro ⟨w, rfl⟩
      refine ⟨Additive.toMul ((kanPi_simplicialEM_self_succ ℤ (m' + 1)).symm w), Additive.ofMul.injective ?_⟩
      change (kanPiMonoidHom f hf0 (m' + 1)).toAdditive ((kanPi_simplicialEM_self_succ ℤ (m' + 1)).symm w) =
        (kanPi_simplicialEM_self_succ ℤ (m' + 1)).symm (((p ^ r : ℕ) : ℤ) * w)
      rw [kanPi_emNsmul ℤ (p ^ r) (m' + 2) (m' + 1), ← map_nsmul, nsmul_eq_mul]
  let eZ : ZMod (p ^ r) ≃+ Additive (kanPi F f₀ (m' + 1)) :=
    (Int.quotientZMultiplesNatEquivZMod (p ^ r)).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq (by
        ext z; simp only [AddSubgroup.mem_zmultiples_iff, AddMonoidHom.mem_ker, hδ_ker, dvd_iff_exists_eq_mul_left, zsmul_eq_mul]
        exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩)).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective δ hδ_surj))
  have hF_equiv : ∀ k, ModPCohomology p (simplicialEM (ZMod (p ^ r)) (m' + 1)) k ≃+ ModPCohomology p F k :=
    fun k => singleGroupKanEquiv_modP_of_addEquiv p (ZMod (p ^ r)) f₀ m' hFne eZ.symm k
  have hLne : ∀ k ≠ m' + 1, Subsingleton (kanPi (kanLoopSpaceR (simplicialEM ℤ (m' + 2)) y₀) (kanLoopRBase _ y₀) k) := fun k hk => by
    cases k with
    | zero => exact hL0
    | succ k' => exact (kanLoopRPiMulEquiv _ y₀ k').toEquiv.subsingleton_congr.mpr (kanPi_simplicialEM_ne ℤ (by omega))
  let eLm : Additive (kanPi (kanLoopSpaceR (simplicialEM ℤ (m' + 2)) y₀) (kanLoopRBase _ y₀) (m' + 1)) ≃+ ℤ :=
    (MulEquiv.toAdditive (kanLoopRPiMulEquiv _ y₀ m')).trans (kanPi_simplicialEM_self_succ ℤ (m' + 1))
  have hL_equiv : ∀ k, ModPCohomology p (simplicialEM ℤ (m' + 1)) k ≃+ ModPCohomology p (kanLoopSpaceR (simplicialEM ℤ (m' + 2)) y₀) k :=
    fun k => singleGroupKanEquiv_modP_of_addEquiv p ℤ (kanLoopRBase _ y₀) m' hLne eLm k
  have hvan : ∀ d ∈ ({2, 3} : Finset ℕ), Subsingleton (ModPCohomology p F (m' + 1 + d)) := fun d hd => by
    have hdb : d = 2 ∨ d = 3 := by simpa using hd
    obtain ⟨_, hex_tot, _, _⟩ := kanHofibR_modP_serre_exact p f hf0 (m := m' + 2) (n := m' + 1) (by omega)
      (fun _ hj => kanPi_simplicialEM_ne ℤ (by omega)) hL0
      (fun q hq0 hqm => (hL_equiv q).toEquiv.subsingleton_congr.mp (em_modP_vanish_lt p ℤ hq0 hqm))
      (k := m' + 1 + d) (by omega) (by omega)
    have hB0 : Subsingleton (ModPCohomology p (simplicialEM ℤ (m' + 2)) (m' + 1 + d)) := by
      rcases hdb with rfl | rfl
      · exact (kz_modP_vanish_ge_seven p hp2 (m' + 2) (by omega)).1
      · exact (kz_modP_vanish_ge_seven p hp2 (m' + 2) (by omega)).2.1
    have hL0' : Subsingleton (ModPCohomology p (kanLoopSpaceR (simplicialEM ℤ (m' + 2)) y₀) (m' + 1 + d)) :=
      (hL_equiv (m' + 1 + d)).toEquiv.subsingleton_congr.mp <| by
        rcases hdb with rfl | rfl
        · exact (kz_modP_vanish_ge_seven p hp2 (m' + 1) hm).2.1
        · exact (kz_modP_vanish_ge_seven p hp2 (m' + 1) hm).2.2.1
    have h0 : ∀ u : ModPCohomology p F (m' + 1 + d), u = 0 := fun u => by
      have hu : u ∈ LinearMap.ker (modPCohomologyMap p (kanHofibRFiberIncl f hf0) (m' + 1 + d)) := by
        rw [LinearMap.mem_ker]; exact hL0'.elim _ 0
      rw [← hex_tot] at hu; rcases hu with ⟨w, rfl⟩; rw [hB0.elim w 0, map_zero]
    exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩
  exact ⟨(hF_equiv (m' + 1 + 2)).toEquiv.subsingleton_congr.mpr (hvan 2 (by simp)),
    (hF_equiv (m' + 1 + 3)).toEquiv.subsingleton_congr.mpr (hvan 3 (by simp))⟩

private def simplicialEMIsoOfAddEquiv {G H : Type} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (n : ℕ) :
    simplicialEM G n ≅ simplicialEM H n where
  hom := { app := fun _ => TypeCat.ofHom fun α => ⟨fun φ => e (α.1 φ), funext fun τ => by
      simp only [SimplicialEM.coboundary_apply, Pi.zero_apply]; simp_rw [← map_zsmul e]; rw [← map_sum]
      exact (congrArg e (congrFun α.2 τ)).trans (map_zero e)⟩, naturality := fun _ _ _ => rfl }
  inv := { app := fun _ => TypeCat.ofHom fun α => ⟨fun φ => e.symm (α.1 φ), funext fun τ => by
      simp only [SimplicialEM.coboundary_apply, Pi.zero_apply]; simp_rw [← map_zsmul e.symm]; rw [← map_sum]
      exact (congrArg e.symm (congrFun α.2 τ)).trans (map_zero e.symm)⟩, naturality := fun _ _ _ => rfl }
  hom_inv_id := by ext _ α; apply Subtype.ext; funext φ; exact e.symm_apply_apply _
  inv_hom_id := by ext _ α; apply Subtype.ext; funext φ; exact e.apply_symm_apply _

private def simplicialEMProdIso (G₁ G₂ : Type) [AddCommGroup G₁] [AddCommGroup G₂] (n : ℕ) :
    simplicialEM G₁ n ⊗ simplicialEM G₂ n ≅ simplicialEM (G₁ × G₂) n where
  hom := { app := fun _ => TypeCat.ofHom fun ⟨α, β⟩ => ⟨fun φ => (α.1 φ, β.1 φ), funext fun τ => by
      simp only [SimplicialEM.coboundary_apply, Pi.zero_apply]
      exact Prod.ext (by simpa [Prod.fst_sum] using congrFun α.2 τ) (by simpa [Prod.snd_sum] using congrFun β.2 τ)⟩, naturality := fun _ _ _ => rfl }
  inv := { app := fun _ => TypeCat.ofHom fun γ =>
      (⟨fun φ => (γ.1 φ).1, funext fun τ => by simpa [SimplicialEM.coboundary_apply, Prod.fst_sum] using congrArg Prod.fst (congrFun γ.2 τ)⟩,
       ⟨fun φ => (γ.1 φ).2, funext fun τ => by simpa [SimplicialEM.coboundary_apply, Prod.snd_sum] using congrArg Prod.snd (congrFun γ.2 τ)⟩), naturality := fun _ _ _ => rfl }
  hom_inv_id := by apply CartesianMonoidalCategory.hom_ext <;> (ext _ ⟨_, _⟩; rfl)
  inv_hom_id := by ext _ γ; apply Subtype.ext; funext φ; exact Prod.eta _

private lemma simplicialEM_prod_modP_vanish (G₁ G₂ : Type) [AddCommGroup G₁] [AddCommGroup G₂]
    {m k : ℕ} (hm : 2 ≤ m) (hk0 : 1 ≤ k) (hk2m : k < 2 * m)
    (h1 : Subsingleton (ModPCohomology p (simplicialEM G₁ m) k))
    (h2 : Subsingleton (ModPCohomology p (simplicialEM G₂ m) k)) :
    Subsingleton (ModPCohomology p (simplicialEM (G₁ × G₂) m) k) := by
  let B := simplicialEM G₁ m; let F := simplicialEM G₂ m
  let b₀ := simplicialEMBase G₁ m; let f₀ := simplicialEMBase G₂ m
  have : HomotopicalAlgebra.Fibration (fst B F) := by
    rw [modelCategoryQuillen.fibration_iff]; rintro _ _ _ h
    simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h; obtain ⟨r, ⟨i⟩⟩ := h
    refine ⟨fun {u v} huv => ?_⟩
    obtain ⟨lF, hlF⟩ := KanComplex.hornFilling (u ≫ snd B F)
    exact ⟨⟨⟨lift v lF, CartesianMonoidalCategory.hom_ext _ _ (by rw [Category.assoc, lift_fst]; exact huv.w.symm)
      (by rw [Category.assoc, lift_snd]; exact hlF.symm), by simp⟩⟩⟩
  let isoF : (kanFiber (fst B F) b₀ : SSet.{0}) ≅ F :=
    { hom := { app := fun _ => TypeCat.ofHom fun x => x.1.2, naturality := fun _ _ _ => rfl }
      inv :=
        { app := fun q => TypeCat.ofHom fun y => ⟨(constSimplex b₀ q.unop.len, y),
            (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mpr ⟨q.unop.const ⦋0⦌ 0, rfl⟩⟩
          naturality := fun _ _ _ => by ext y; apply Subtype.ext; exact Prod.ext (by
            change B.map _ b₀ = B.map _ (B.map _ b₀); rw [← Functor.map_comp_apply]; congr 1) rfl }
      hom_inv_id := by
        ext q x; apply Subtype.ext; refine Prod.ext ?_ rfl
        rcases (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mp x.2 with ⟨φ, hφ⟩
        change B.map (q.unop.const ⦋0⦌ 0).op b₀ = (fst B F).app q x.1
        rw [← hφ, show φ = q.unop.const ⦋0⦌ 0 from by ext a; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (φ.toOrderHom a).2)]
      inv_hom_id := rfl }
  let f₀F := isoF.inv.app (op ⦋0⦌) f₀
  have hF0 := kanPi_subsingleton_of_iso isoF (x₀ := f₀F) (y₀ := f₀) rfl (kanPi_simplicialEM_ne G₂ (by omega : 0 ≠ m))
  have hFlt : ∀ q, 0 < q → q < m → Subsingleton (ModPCohomology p (kanFiber (fst B F) b₀ : SSet.{0}) q) :=
    fun q hq0 hqm => (modPCohomologyEquivOfIso p isoF q).toEquiv.subsingleton_congr.mp (em_modP_vanish_lt p G₂ hq0 hqm)
  have hex := modPSerre_exact_at_total p (fst B F) b₀ hm (fun _ hj => kanPi_simplicialEM_ne G₁ (by omega))
    f₀F hF0 hFlt (k := k) hk0 (by omega)
  have hF2 : Subsingleton (ModPCohomology p (kanFiber (fst B F) b₀ : SSet.{0}) k) :=
    (modPCohomologyEquivOfIso p isoF k).toEquiv.subsingleton_congr.mp h2
  have hprod : Subsingleton (ModPCohomology p (B ⊗ F) k) := ⟨fun a b => by
    have hz : ∀ u : ModPCohomology p (B ⊗ F) k, u = 0 := fun u => by
      have hu : u ∈ LinearMap.ker (modPCohomologyMap p (TransgressionSS.fiberSubcomplex (fst B F) b₀).ι k) := by
        rw [LinearMap.mem_ker]; exact hF2.elim _ 0
      rw [← hex] at hu; rcases hu with ⟨w, rfl⟩; rw [h1.elim w 0, map_zero]
    rw [hz a, hz b]⟩
  exact (modPCohomologyEquivOfIso p (simplicialEMProdIso G₁ G₂ m) k).toEquiv.subsingleton_congr.mpr hprod

/-- **Unconditional `H^{m+2}` and `H^{m+3}` vanishing for `K(B, m)`:** for every odd prime `p`,
every `m ≥ 7`, and every finitely generated abelian group `B`, both `H^{m+2}(K(B, m); 𝔽_p)` and
`H^{m+3}(K(B, m); 𝔽_p)` vanish. -/
theorem fg_em_modP_vanish_two_three (hp2 : p ≠ 2) {m : ℕ} (hm : 7 ≤ m)
    (B : Type) [AddCommGroup B] [AddGroup.FG B] :
    Subsingleton (ModPCohomology p (simplicialEM B m) (m + 2)) ∧
    Subsingleton (ModPCohomology p (simplicialEM B m) (m + 3)) := by
  obtain ⟨n, ι, _, q, hq, e, ⟨eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod B
  have hcomb : ∀ {A G₁ G₂ : Type} [AddCommGroup A] [AddCommGroup G₁] [AddCommGroup G₂] (eA : A ≃+ G₁ × G₂),
      (Subsingleton (ModPCohomology p (simplicialEM G₁ m) (m + 2)) ∧ Subsingleton (ModPCohomology p (simplicialEM G₁ m) (m + 3))) →
      (Subsingleton (ModPCohomology p (simplicialEM G₂ m) (m + 2)) ∧ Subsingleton (ModPCohomology p (simplicialEM G₂ m) (m + 3))) →
      Subsingleton (ModPCohomology p (simplicialEM A m) (m + 2)) ∧ Subsingleton (ModPCohomology p (simplicialEM A m) (m + 3)) :=
    fun eA h1 h2 =>
      ⟨(modPCohomologyEquivOfIso p (simplicialEMIsoOfAddEquiv eA m) (m + 2)).toEquiv.subsingleton_congr.mp
        (simplicialEM_prod_modP_vanish p _ _ (by omega) (by omega) (by omega) h1.1 h2.1),
       (modPCohomologyEquivOfIso p (simplicialEMIsoOfAddEquiv eA m) (m + 3)).toEquiv.subsingleton_congr.mp
        (simplicialEM_prod_modP_vanish p _ _ (by omega) (by omega) (by omega) h1.2 h2.2)⟩
  have hvan_free : ∀ k : ℕ, Subsingleton (ModPCohomology p (simplicialEM (Fin k → ℤ) m) (m + 2)) ∧
      Subsingleton (ModPCohomology p (simplicialEM (Fin k → ℤ) m) (m + 3)) := by
    intro k; induction k with
    | zero =>
      have : Subsingleton (Fin 0 → ℤ) := ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
      have hcop : ¬ p ∣ Nat.card (Fin 0 → ℤ) := by rw [Nat.card_unique]; exact (Fact.out : Nat.Prime p).not_dvd_one
      exact ⟨em_modP_cohomology_vanish_of_coprime_card p _ hcop m (by omega) (m + 2) (by omega),
        em_modP_cohomology_vanish_of_coprime_card p _ hcop m (by omega) (m + 3) (by omega)⟩
    | succ k ih =>
      have hZ := kz_modP_vanish_ge_seven p hp2 m hm
      let eSplit : (Fin (k + 1) → ℤ) ≃+ ℤ × (Fin k → ℤ) :=
        { toFun := fun f => (f 0, fun i => f i.succ), invFun := fun ⟨a, g⟩ => Fin.cases a g,
          left_inv := fun f => funext (Fin.cases rfl fun _ => rfl), right_inv := fun ⟨_, _⟩ => rfl, map_add' := fun _ _ => rfl }
      exact hcomb eSplit ⟨hZ.2.1, hZ.2.2.1⟩ ih
  have hvan_tor : ∀ (l : List ι), Subsingleton (ModPCohomology p (simplicialEM (∀ i : Fin l.length, ZMod (q (l.get i) ^ e (l.get i))) m) (m + 2)) ∧
      Subsingleton (ModPCohomology p (simplicialEM (∀ i : Fin l.length, ZMod (q (l.get i) ^ e (l.get i))) m) (m + 3)) := by
    intro l; induction l with
    | nil =>
      have : Subsingleton (∀ i : Fin 0, ZMod (q ([].get i) ^ e ([].get i))) := ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
      have hcop : ¬ p ∣ Nat.card (∀ i : Fin 0, ZMod (q ([].get i) ^ e ([].get i))) := by
        rw [Nat.card_unique]; exact (Fact.out : Nat.Prime p).not_dvd_one
      exact ⟨em_modP_cohomology_vanish_of_coprime_card p _ hcop m (by omega) (m + 2) (by omega),
        em_modP_cohomology_vanish_of_coprime_card p _ hcop m (by omega) (m + 3) (by omega)⟩
    | cons a l ih =>
      let eSplit : (∀ i : Fin (a :: l).length, ZMod (q ((a :: l).get i) ^ e ((a :: l).get i))) ≃+
          ZMod (q a ^ e a) × (∀ i : Fin l.length, ZMod (q (l.get i) ^ e (l.get i))) :=
        { toFun := fun f => (f 0, fun i => f i.succ), invFun := fun ⟨x, g⟩ i => Fin.cases x g i,
          left_inv := fun f => funext (Fin.cases rfl fun _ => rfl), right_inv := fun ⟨_, _⟩ => rfl, map_add' := fun _ _ => rfl }
      refine hcomb eSplit ?_ ih
      by_cases hqa : q a = p
      · rw [hqa]; exact simplicialEM_zmod_pow_modP_vanish_two_three p hp2 hm
      · have : NeZero (q a ^ e a) := ⟨pow_ne_zero _ (hq a).ne_zero⟩
        have hcop : ¬ p ∣ Nat.card (ZMod (q a ^ e a)) := by
          rw [Nat.card_eq_fintype_card, ZMod.card]; intro hdvd
          exact hqa ((Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime p) (hq a)).mp
            ((Fact.out : Nat.Prime p).prime.dvd_of_dvd_pow hdvd)).symm
        exact ⟨em_modP_cohomology_vanish_of_coprime_card p _ hcop m (by omega) (m + 2) (by omega),
          em_modP_cohomology_vanish_of_coprime_card p _ hcop m (by omega) (m + 3) (by omega)⟩
  let l : List ι := (Finset.univ : Finset ι).toList
  have hl_nodup : l.Nodup := Finset.nodup_toList _
  let eIdx : Fin l.length ≃ ι := Equiv.ofBijective (fun i => l.get i)
    ⟨fun i j h => (List.Nodup.get_inj_iff hl_nodup).mp h,
     fun a => let ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr (Finset.mem_univ a)); ⟨⟨i, hi⟩, hget⟩⟩
  let eDir : (DirectSum ι fun i => ZMod (q i ^ e i)) ≃+ (∀ i : Fin l.length, ZMod (q (l.get i) ^ e (l.get i))) :=
    { toFun := fun x i => x (l.get i), invFun := fun f => ∑ i : Fin l.length, DirectSum.of (fun j => ZMod (q j ^ e j)) (l.get i) (f i)
      left_inv := fun x => by
        ext j; obtain ⟨k, rfl⟩ := eIdx.surjective j; dsimp only; rw [DirectSum.sum_apply, Finset.sum_eq_single k]
        · exact DirectSum.of_eq_same (β := fun t => ZMod (q t ^ e t)) _ _
        · intro i _ hij; exact DirectSum.of_eq_of_ne (β := fun t => ZMod (q t ^ e t)) _ _ _ (fun h => hij (eIdx.injective h.symm))
        · intro hk; exact absurd (Finset.mem_univ k) hk
      right_inv := fun f => funext fun j => by
        dsimp only; rw [DirectSum.sum_apply, Finset.sum_eq_single j]
        · exact DirectSum.of_eq_same (β := fun k => ZMod (q k ^ e k)) _ _
        · intro i _ hij; exact DirectSum.of_eq_of_ne (β := fun k => ZMod (q k ^ e k)) _ _ _ (fun h => hij (eIdx.injective h.symm))
        · intro hj; exact absurd (Finset.mem_univ _) hj
      map_add' := fun _ _ => rfl }
  exact hcomb (eqv.trans (AddEquiv.prodCongr { Finsupp.equivFunOnFinite with map_add' := fun _ _ => rfl } eDir)) (hvan_free n) (hvan_tor l)

end FGEMVanishing

/-! ### 2. Three-Step Whitehead Killing for the `MSpin` Odd-Primary Profile -/

section WhiteheadKilling

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- Connectivity and high-degree homotopy preservation of `kanHofibR (postnikovProj Y n) _`. -/
private lemma postnikovHofib_pi {Y : SSet.{0}} [KanComplex Y] (y₀ : Y _⦋0⦌) (n : ℕ) (hn : 1 ≤ n)
    (hY0 : Subsingleton (kanPi Y y₀ 0)) (hY1 : Subsingleton (kanPi Y y₀ 1)) :
    let pMap := postnikovProj Y n; let p₀ := postnikovBase Y n y₀
    let F := kanHofibR pMap p₀; let f₀ : F _⦋0⦌ := kanHofibRBase pMap (y₀ := p₀) rfl
    (∀ j ≤ n, Subsingleton (kanPi F f₀ j)) ∧
    (∀ j, n < j → Function.Bijective (kanPiMap (kanHofibRProj pMap p₀) (x₀ := f₀) (y₀ := y₀) rfl j)) := by
  let P := postnikovStage Y n; let pMap := postnikovProj Y n; let p₀ := postnikovBase Y n y₀
  let F := kanHofibR pMap p₀; let f₀ : F _⦋0⦌ := kanHofibRBase pMap (y₀ := p₀) rfl
  have _ : KanComplex F := kanHofibR_kanComplex pMap p₀
  have hP1 : Subsingleton (kanPi P p₀ 1) :=
    (Equiv.ofBijective _ (postnikovProj_kanPi_bijective y₀ hn)).subsingleton_congr.mp hY1
  have hL0 := kanLoopSpaceR_connected p₀ hP1
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · cases j with
    | zero => exact kanHofibR_connected pMap (y₀ := p₀) rfl hY0 hL0
    | succ j' =>
      have hconst : ∀ a : kanPi F f₀ (j' + 1), a = 1 := fun a => by
        have hpa : kanPiMap pMap (y₀ := p₀) rfl (j' + 1) (kanPiMonoidHom (kanHofibRProj pMap p₀) rfl j' a) =
            kanPiMap pMap (y₀ := p₀) rfl (j' + 1) 1 :=
          ((kanHofibR_exact_at_source pMap (y₀ := p₀) rfl j' _).mpr ⟨a, rfl⟩).trans (kanPiMonoidHom pMap (y₀ := p₀) rfl j').map_one.symm
        have hproj := (postnikovProj_kanPi_bijective y₀ (n := n) (k := j' + 1) hj).1 hpa
        obtain ⟨y, rfl⟩ := (kanHofibR_exact_at_hofib pMap (y₀ := p₀) rfl j' a).mp hproj
        by_cases hlt : j' + 2 ≤ n
        · obtain ⟨u, hu⟩ := (postnikovProj_kanPi_bijective y₀ (n := n) (k := j' + 2) hlt).2 y
          exact (kanHofibR_exact_at_target pMap (y₀ := p₀) rfl j' y).mpr ⟨u, hu⟩
        · rw [(postnikovStage_kanPi_subsingleton y₀ (by omega)).elim y 1]; exact (kanHofibRDelta pMap (y₀ := p₀) rfl j').map_one
      exact ⟨fun a b => (hconst a).trans (hconst b).symm⟩
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine ⟨(injective_iff_map_eq_one (kanPiMonoidHom (kanHofibRProj pMap p₀) (x₀ := f₀) (y₀ := y₀) rfl j')).mpr fun a ha => ?_, fun x => ?_⟩
    · obtain ⟨y, rfl⟩ := (kanHofibR_exact_at_hofib pMap (y₀ := p₀) rfl j' a).mp ha
      rw [(postnikovStage_kanPi_subsingleton y₀ (by omega)).elim y 1]; exact (kanHofibRDelta pMap (y₀ := p₀) rfl j').map_one
    · exact (kanHofibR_exact_at_source pMap (y₀ := p₀) rfl j' x).mp ((postnikovStage_kanPi_subsingleton y₀ (by omega)).elim _ 1)

/-- Single-layer Whitehead killing: given an `(m' + 1)`-connected Kan complex `Y` (`m' ≥ 6`) with
finitely generated `π_{m'+2}(Y)` and `H^{m'+2+d}(Y; 𝔽_p) = 0` (`d ∈ {1, 2}`), passing to
`F := kanHofibR (postnikovProj Y (m' + 2)) _` yields an `(m' + 2)`-connected Kan complex
preserving `π_j` for `j > m' + 2` and keeping `H^{m'+2+d}(F; 𝔽_p) = 0`. -/
private theorem kill_single_pi_modP (hp2 : p ≠ 2) {Y : SSet.{0}} [KanComplex Y] (y₀ : Y _⦋0⦌)
    {m' d : ℕ} (hm : 6 ≤ m') (hd : d = 1 ∨ d = 2)
    (hYconn : ∀ j < m' + 2, Subsingleton (kanPi Y y₀ j)) (hfg : AddGroup.FG (Additive (kanPi Y y₀ (m' + 2))))
    (hYcoh : Subsingleton (ModPCohomology p Y (m' + 2 + d))) :
    let F := kanHofibR (postnikovProj Y (m' + 2)) (postnikovBase Y (m' + 2) y₀)
    let f₀ : F _⦋0⦌ := kanHofibRBase (postnikovProj Y (m' + 2)) (y₀ := postnikovBase Y (m' + 2) y₀) rfl
    (∀ j ≤ m' + 2, Subsingleton (kanPi F f₀ j)) ∧
    (∀ j, m' + 2 < j → Function.Bijective (kanPiMap (kanHofibRProj (postnikovProj Y (m' + 2)) (postnikovBase Y (m' + 2) y₀)) (x₀ := f₀) (y₀ := y₀) rfl j)) ∧
    Subsingleton (ModPCohomology p F (m' + 2 + d)) := by
  let P := postnikovStage Y (m' + 2); let pMap := postnikovProj Y (m' + 2); let p₀ := postnikovBase Y (m' + 2) y₀
  let F := kanHofibR pMap p₀; let f₀ : F _⦋0⦌ := kanHofibRBase pMap (y₀ := p₀) rfl
  have _ : KanComplex F := kanHofibR_kanComplex pMap p₀
  have hPne : ∀ j ≠ m' + 2, Subsingleton (kanPi P p₀ j) := fun j hj => by
    by_cases hjm : j < m' + 2
    · exact (Equiv.ofBijective _ (postnikovProj_kanPi_bijective y₀ (le_of_lt hjm))).subsingleton_congr.mp (hYconn j hjm)
    · exact postnikovStage_kanPi_subsingleton y₀ (by omega)
  have hL0 := kanLoopSpaceR_connected p₀ (hPne 1 (by omega))
  obtain ⟨hFconn, hFpi⟩ := postnikovHofib_pi y₀ (m' + 2) (by omega) (hYconn 0 (by omega)) (hYconn 1 (by omega))
  have hLne : ∀ k ≠ m' + 1, Subsingleton (kanPi (kanLoopSpaceR P p₀) (kanLoopRBase P p₀) k) := fun k hk => by
    cases k with
    | zero => exact hL0
    | succ k' => exact (kanLoopRPiMulEquiv P p₀ k').toEquiv.subsingleton_congr.mpr (hPne (k' + 2) (by omega))
  let eL : Additive (kanPi (kanLoopSpaceR P p₀) (kanLoopRBase P p₀) (m' + 1)) ≃+ Additive (kanPi Y y₀ (m' + 2)) :=
    (MulEquiv.toAdditive (kanLoopRPiMulEquiv P p₀ m')).trans (MulEquiv.toAdditive (postnikovProj_kanPiMulEquiv y₀ (n := m' + 2) (k := m' + 1) le_rfl).symm)
  have hL_equiv : ∀ k, ModPCohomology p (simplicialEM (Additive (kanPi Y y₀ (m' + 2))) (m' + 1)) k ≃+ ModPCohomology p (kanLoopSpaceR P p₀) k :=
    fun k => singleGroupKanEquiv_modP_of_addEquiv p _ (kanLoopRBase P p₀) m' hLne eL k
  have hL_van : Subsingleton (ModPCohomology p (kanLoopSpaceR P p₀) (m' + 2 + d)) := by
    have hfg_van := fg_em_modP_vanish_two_three p hp2 (m := m' + 1) (by omega) (Additive (kanPi Y y₀ (m' + 2)))
    refine (hL_equiv (m' + 2 + d)).toEquiv.subsingleton_congr.mp ?_
    rcases hd with rfl | rfl
    · exact hfg_van.1
    · exact hfg_van.2
  obtain ⟨_, hex_tot, _, _⟩ := kanHofibR_modP_serre_exact p pMap (y₀ := p₀) rfl
    (m := m' + 2) (n := m' + 1) (by omega) hYconn hL0
    (fun q hq0 hqm => (hL_equiv q).toEquiv.subsingleton_congr.mp (em_modP_vanish_lt p _ hq0 hqm))
    (k := m' + 2 + d) (by omega) (by omega)
  refine ⟨hFconn, hFpi, ⟨fun a b => ?_⟩⟩
  have h0 : ∀ u : ModPCohomology p F (m' + 2 + d), u = 0 := fun u => by
    have hu : u ∈ LinearMap.ker (modPCohomologyMap p (kanHofibRFiberIncl pMap (y₀ := p₀) rfl) (m' + 2 + d)) := by
      rw [LinearMap.mem_ker]; exact hL_van.elim _ 0
    rw [← hex_tot] at hu; rcases hu with ⟨w, rfl⟩; rw [hYcoh.elim w 0, map_zero]
  rw [h0 a, h0 b]

/-- **Three-Step Whitehead Killing (Odd-Primary):** for every odd prime `p`, if `X` is a
`(k - 1)`-connected Kan complex (`k ≥ 8`) with finitely generated `π_{m+2}(X)` for `m + 2 ≤ k + 5`,
a pointed map `f : X ⟶ K(ℤ, k)` inducing a bijection on `H^k(-; 𝔽_p)`, and `H^{k+d}(X; 𝔽_p) = 0`
for `d ∈ {1, 2, 5}`, then `π_{k+5}(X)` is finite of order coprime to `p`. -/
theorem no_p_torsion_of_mspin_modP_profile (hp2 : p ≠ 2) {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌)
    {k : ℕ} (hk : 8 ≤ k) (hXconn : ∀ j < k, Subsingleton (kanPi X x₀ j))
    (f : X ⟶ simplicialEM ℤ k) (hfx : f.app (op ⦋0⦌) x₀ = simplicialEMBase ℤ k)
    (hf_bij : Function.Bijective (modPCohomologyMap p f k))
    (hX1 : Subsingleton (ModPCohomology p X (k + 1))) (hX2 : Subsingleton (ModPCohomology p X (k + 2)))
    (hX5 : Subsingleton (ModPCohomology p X (k + 5)))
    (hfg : ∀ m, m + 2 ≤ k + 5 → AddGroup.FG (Additive (kanPi X x₀ (m + 2)))) :
    Finite (Additive (kanPi X x₀ (k + 5))) ∧ ¬ p ∣ Nat.card (Additive (kanPi X x₀ (k + 5))) ∧
      ∀ x : Additive (kanPi X x₀ (k + 5)), Nat.card (Additive (kanPi X x₀ (k + 5))) • x = 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  let y₀ := simplicialEMBase ℤ (k' + 2)
  let F := kanHofibR f y₀; let f₀ := kanHofibRBase f hfx
  have _ : KanComplex F := kanHofibR_kanComplex f y₀
  have hL0 := kanLoopSpaceR_connected y₀ (kanPi_simplicialEM_ne ℤ (by omega))
  have hLne : ∀ j ≠ k' + 1, Subsingleton (kanPi (kanLoopSpaceR (simplicialEM ℤ (k' + 2)) y₀) (kanLoopRBase _ y₀) j) := fun j hj => by
    cases j with
    | zero => exact hL0
    | succ j' => exact (kanLoopRPiMulEquiv _ y₀ j').toEquiv.subsingleton_congr.mpr (kanPi_simplicialEM_ne ℤ (by omega))
  let eL : Additive (kanPi (kanLoopSpaceR (simplicialEM ℤ (k' + 2)) y₀) (kanLoopRBase _ y₀) (k' + 1)) ≃+ ℤ :=
    (MulEquiv.toAdditive (kanLoopRPiMulEquiv _ y₀ k')).trans (kanPi_simplicialEM_self_succ ℤ (k' + 1))
  have hL_eq : ∀ q, ModPCohomology p (simplicialEM ℤ (k' + 1)) q ≃+ ModPCohomology p (kanLoopSpaceR (simplicialEM ℤ (k' + 2)) y₀) q :=
    fun q => singleGroupKanEquiv_modP_of_addEquiv p ℤ (kanLoopRBase _ y₀) k' hLne eL q
  have hFconn_low : ∀ j < k' + 1, Subsingleton (kanPi F f₀ j) := fun j hj => by
    cases j with
    | zero => exact kanHofibR_connected f hfx (hXconn 0 (by omega)) hL0
    | succ j' =>
      have hconst : ∀ a : kanPi F f₀ (j' + 1), a = 1 := fun a => by
        obtain ⟨y, rfl⟩ := (kanHofibR_exact_at_hofib f hfx j' a).mp ((hXconn (j' + 1) (by omega)).elim _ 1)
        rw [(kanPi_simplicialEM_ne ℤ (by omega)).elim y 1, map_one]
      exact ⟨fun a b => (hconst a).trans (hconst b).symm⟩
  have hF_km1 : Subsingleton (ModPCohomology p F (k' + 1)) := by
    have hhom0 : Subsingleton (Additive (kanPi F f₀ (k' + 1)) →+ ZMod p) := ⟨fun φ₁ φ₂ => by
      have hz : ∀ φ : Additive (kanPi F f₀ (k' + 1)) →+ ZMod p, φ = 0 := fun φ => by
        have hδ_surj : Function.Surjective (kanHofibRDelta f hfx k') := fun a =>
          (kanHofibR_exact_at_hofib f hfx k' a).mp ((hXconn (k' + 1) (by omega)).elim _ 1)
        let φY : Additive (kanPi (simplicialEM ℤ (k' + 2)) y₀ (k' + 2)) →+ ZMod p :=
          φ.comp (kanHofibRDelta f hfx k').toAdditive
        have hcomp0 : φY.comp (kanPiMonoidHom f hfx (k' + 1)).toAdditive = 0 := AddMonoidHom.ext fun x => by
          change φ (Additive.ofMul (kanHofibRDelta f hfx k' (kanPiMonoidHom f hfx (k' + 1) (Additive.toMul x)))) = 0
          rw [(kanHofibR_exact_at_target f hfx k' _).mpr ⟨_, rfl⟩]; exact map_zero φ
        let eY := hurewicz_modP_equiv p y₀ (k' + 1) (fun _ hj => kanPi_simplicialEM_ne ℤ (by omega))
        have hu0 : eY.symm φY = 0 := hf_bij.1 <| by
          rw [map_zero]; apply (hurewicz_modP_equiv p x₀ (k' + 1) hXconn).injective
          rw [hurewicz_modP_natural p f hfx (k' + 1) hXconn (fun _ hj => kanPi_simplicialEM_ne ℤ (by omega)),
            eY.apply_symm_apply, map_zero]; exact hcomp0
        have hφY0 : φY = 0 := by have h1 := congrArg eY hu0; rwa [eY.apply_symm_apply, map_zero] at h1
        apply AddMonoidHom.ext; intro a; obtain ⟨y, hy⟩ := hδ_surj (Additive.toMul a)
        have h1 := congrArg (fun g : _ →+ ZMod p => g (Additive.ofMul y)) hφY0
        simpa [φY, hy] using h1
      rw [hz φ₁, hz φ₂]⟩
    exact (hurewicz_modP_equiv p f₀ k' hFconn_low).toEquiv.subsingleton_congr.mpr hhom0
  have hF_k : Subsingleton (ModPCohomology p F (k' + 2)) := by
    obtain ⟨τ, _, hex_fib, hex_bas⟩ := kanHofibR_modP_serre_exact p f hfx (m := k' + 2) (n := k' + 1) (by omega) hXconn hL0
      (fun q hq0 hqm => (hL_eq q).toEquiv.subsingleton_congr.mp (em_modP_vanish_lt p ℤ hq0 hqm)) (k := k' + 1) (by omega) (by omega)
    have hτ_inj : Function.Injective τ := LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun v hv => by
      rw [← hex_fib] at hv; rcases hv with ⟨u, rfl⟩; rw [hF_km1.elim u 0, map_zero]; exact Submodule.zero_mem _)
    have eDom : ModPCohomology p (kanLoopSpaceR (simplicialEM ℤ (k' + 2)) y₀) (k' + 1) ≃ ZMod p :=
      (hL_eq (k' + 1)).symm.toEquiv.trans (kz_modP_Hm_equiv p (k' + 1) (by omega)).toEquiv
    have eCod : ModPCohomology p X (k' + 2) ≃ ZMod p :=
      (Equiv.ofBijective _ hf_bij).symm.trans (kz_modP_Hm_equiv p (k' + 2) (by omega)).toEquiv
    let _ : Fintype (ModPCohomology p (kanLoopSpaceR (simplicialEM ℤ (k' + 2)) y₀) (k' + 1)) := Fintype.ofEquiv (ZMod p) eDom.symm
    let _ : Fintype (ModPCohomology p X (k' + 2)) := Fintype.ofEquiv (ZMod p) eCod.symm
    have hτ_bij : Function.Bijective τ := (Fintype.bijective_iff_injective_and_card τ).mpr
      ⟨hτ_inj, Fintype.card_congr (eDom.trans eCod.symm)⟩
    have hp_zero : ∀ w : ModPCohomology p X (k' + 2), modPCohomologyMap p (kanHofibRProj f y₀) (k' + 2) w = 0 := fun w => by
      obtain ⟨v, hv⟩ := hτ_bij.2 w
      have hw : w ∈ LinearMap.range τ := ⟨v, hv⟩
      rw [← hex_bas, LinearMap.mem_ker] at hw; exact hw
    obtain ⟨_, hex_tot, _, _⟩ := kanHofibR_modP_serre_exact p f hfx (m := k' + 2) (n := k' + 1) (by omega) hXconn hL0
      (fun q hq0 hqm => (hL_eq q).toEquiv.subsingleton_congr.mp (em_modP_vanish_lt p ℤ hq0 hqm)) (k := k' + 2) (by omega) (by omega)
    have hLk0 : Subsingleton (ModPCohomology p (kanLoopSpaceR (simplicialEM ℤ (k' + 2)) y₀) (k' + 2)) :=
      (hL_eq (k' + 2)).toEquiv.subsingleton_congr.mp (kz_modP_vanish_ge_seven p hp2 (k' + 1) (by omega)).1
    exact ⟨fun a b => by
      have hz : ∀ u : ModPCohomology p F (k' + 2), u = 0 := fun u => by
        have hu : u ∈ LinearMap.ker (modPCohomologyMap p (kanHofibRFiberIncl f hfx) (k' + 2)) := by rw [LinearMap.mem_ker]; exact hLk0.elim _ 0
        rw [← hex_tot] at hu; rcases hu with ⟨w, rfl⟩; exact hp_zero w
      rw [hz a, hz b]⟩
  have hF_van_aux : ∀ q, (1 ≤ q ∧ q ≤ k') ∨ q = k' + 3 ∨ q = k' + 4 ∨ q = k' + 7 → Subsingleton (ModPCohomology p F q) := fun q hq => by
    have hqb : 1 ≤ q ∧ q < (k' + 2) + (k' + 1) := by rcases hq with ⟨_, _⟩ | rfl | rfl | rfl <;> omega
    obtain ⟨_, hex_tot, _, _⟩ := kanHofibR_modP_serre_exact p f hfx (m := k' + 2) (n := k' + 1) (by omega) hXconn hL0
      (fun r hr0 hrm => (hL_eq r).toEquiv.subsingleton_congr.mp (em_modP_vanish_lt p ℤ hr0 hrm)) (k := q) hqb.1 (by omega)
    have hXq : Subsingleton (ModPCohomology p X q) := by
      rcases hq with ⟨h1, h2⟩ | rfl | rfl | rfl
      · exact (modPCohomologyEquivSimp p X q).toEquiv.subsingleton_congr.mpr (hurewicz_cohomology_vanish (ZMod p) x₀ (by omega) (by omega) hXconn)
      · exact hX1
      · exact hX2
      · exact hX5
    have hLq : Subsingleton (ModPCohomology p (kanLoopSpaceR (simplicialEM ℤ (k' + 2)) y₀) q) :=
      (hL_eq q).toEquiv.subsingleton_congr.mp <| by
        rcases hq with ⟨h1, h2⟩ | rfl | rfl | rfl
        · exact em_modP_vanish_lt p ℤ (by omega) (by omega)
        · exact (kz_modP_vanish_ge_seven p hp2 (k' + 1) (by omega)).2.1
        · exact (kz_modP_vanish_ge_seven p hp2 (k' + 1) (by omega)).2.2.1
        · exact (kz_modP_vanish_ge_seven p hp2 (k' + 1) (by omega)).2.2.2
    exact ⟨fun a b => by
      have hz : ∀ u : ModPCohomology p F q, u = 0 := fun u => by
        have hu : u ∈ LinearMap.ker (modPCohomologyMap p (kanHofibRFiberIncl f hfx) q) := by rw [LinearMap.mem_ker]; exact hLq.elim _ 0
        rw [← hex_tot] at hu; rcases hu with ⟨w, rfl⟩; rw [hXq.elim w 0, map_zero]
      rw [hz a, hz b]⟩
  have hF_low : ∀ q, 1 ≤ q → q ≤ k' + 4 → Subsingleton (ModPCohomology p F q) := fun q h1 h2 => by
    have : (1 ≤ q ∧ q ≤ k') ∨ q = k' + 1 ∨ q = k' + 2 ∨ q = k' + 3 ∨ q = k' + 4 := by omega
    rcases this with h | rfl | rfl | rfl | rfl
    · exact hF_van_aux q (Or.inl h)
    · exact hF_km1
    · exact hF_k
    · exact hF_van_aux (k' + 3) (Or.inr (Or.inl rfl))
    · exact hF_van_aux (k' + 4) (Or.inr (Or.inr (Or.inl rfl)))
  have hF5 : Subsingleton (ModPCohomology p F (k' + 7)) := hF_van_aux (k' + 7) (Or.inr (Or.inr (Or.inr rfl)))
  have hF_fg : ∀ m, m + 2 ≤ k' + 7 → AddGroup.FG (Additive (kanPi F f₀ (m + 2))) := fun m hm => by
    have : AddGroup.FG (Additive (kanPi X x₀ (m + 2))) := hfg m hm
    have : AddGroup.FG (Additive (kanPi (simplicialEM ℤ (k' + 2)) y₀ (m + 3))) := by
      by_cases heq : m + 1 = k'
      · subst heq; exact Module.Finite.iff_addGroup_fg.mp (Module.Finite.equiv (kanPi_simplicialEM_self_succ ℤ (m + 2)).symm.toIntLinearEquiv)
      · have : Subsingleton (Additive (kanPi (simplicialEM ℤ (k' + 2)) y₀ (m + 3))) :=
          Additive.ofMul.subsingleton_congr.mp (kanPi_simplicialEM_ne ℤ (by omega))
        exact AddGroup.fg_of_finite
    exact addGroup_fg_of_exact (kanHofibRDelta f hfx (m + 1)).toAdditive
      (kanPiMonoidHom (kanHofibRProj f y₀) (x₀ := f₀) (y₀ := x₀) rfl (m + 1)).toAdditive
      (fun b => kanHofibR_exact_at_hofib f hfx (m + 1) (Additive.toMul b))
  have hFpi_hi : ∀ j, k' + 2 < j → Function.Bijective (kanPiMap (kanHofibRProj f y₀) (x₀ := f₀) (y₀ := x₀) rfl j) := fun j hj => by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine ⟨(injective_iff_map_eq_one (kanPiMonoidHom (kanHofibRProj f y₀) (x₀ := f₀) (y₀ := x₀) rfl j')).mpr fun a ha => ?_, fun x => ?_⟩
    · obtain ⟨y, rfl⟩ := (kanHofibR_exact_at_hofib f hfx j' a).mp ha
      rw [(kanPi_simplicialEM_ne ℤ (by omega)).elim y 1, map_one]
    · exact (kanHofibR_exact_at_source f hfx j' x).mp ((kanPi_simplicialEM_ne ℤ (by omega)).elim _ 1)
  -- Kill π_{≤ k' + 4}(F) via mod-p acyclic P_{k' + 4} F
  have hFsc : ∀ j < 2, Subsingleton (kanPi F f₀ j) := fun j hj => hFconn_low j (by omega)
  have hFcop := p_coprime_kanPi_of_modP_vanish p f₀ hFsc (fun m hm => hF_fg m (by omega)) hF_low
  let P2 := postnikovStage F (k' + 4); let p2 := postnikovProj F (k' + 4); let p2₀ := postnikovBase F (k' + 4) f₀
  let F3 := kanHofibR p2 p2₀; let f3₀ : F3 _⦋0⦌ := kanHofibRBase p2 (y₀ := p2₀) rfl
  have _ : KanComplex F3 := kanHofibR_kanComplex p2 p2₀
  have hP2sc : ∀ j < 2, Subsingleton (kanPi P2 p2₀ j) := fun j hj =>
    (Equiv.ofBijective _ (postnikovProj_kanPi_bijective f₀ (by omega))).subsingleton_congr.mp (hFsc j hj)
  have hP2acyc := postnikovStage_modP_acyclic p f₀ hFsc (k' + 4) fun j hj => let h := hFcop j hj; ⟨h.1, h.2.1⟩
  have hL20 := kanLoopSpaceR_connected p2₀ (hP2sc 1 (by omega))
  have hL2acyc := kanLoopSpaceR_modP_cohomology_vanish_of_acyclic p p2₀ hP2sc hP2acyc
  obtain ⟨hF3conn', hF3pi⟩ := postnikovHofib_pi f₀ (k' + 4) (by omega) (hFsc 0 (by omega)) (hFsc 1 (by omega))
  have hF3conn : ∀ j < k' + 5, Subsingleton (kanPi F3 f3₀ j) := fun j hj => hF3conn' j (by omega)
  have hF3_5 : Subsingleton (ModPCohomology p F3 (k' + 7)) := by
    let iso := kanLoopRIsoHofibRFiber p2 (rfl : p2.app (op ⦋0⦌) f₀ = p2₀)
    let f₀H : (kanFiber (kanHofibRProj p2 p2₀) f₀ : SSet.{0}) _⦋0⦌ := iso.hom.app (op ⦋0⦌) (kanLoopRBase P2 p2₀)
    have hFH0 := kanPi_subsingleton_of_iso iso.symm (ConcreteCategory.congr_hom (NatTrans.congr_app iso.hom_inv_id (op ⦋0⦌)) _) hL20
    have hFH : ∀ q > 0, Subsingleton (ModPCohomology p (kanFiber (kanHofibRProj p2 p2₀) f₀ : SSet.{0}) q) :=
      fun q hq => (modPCohomologyEquivOfIso p iso q).toEquiv.subsingleton_congr.mpr (hL2acyc q hq)
    have hbij := modPCohomology_iso_of_fiber_acyclic p (kanHofibRProj p2 p2₀) f₀ hFsc f₀H hFH0 hFH (k := k' + 7) (by omega)
    exact ⟨fun a b => by obtain ⟨u, rfl⟩ := hbij.2 a; obtain ⟨v, rfl⟩ := hbij.2 b; rw [hF5.elim u v]⟩
  -- Kill π_{k'+5}(F3) and π_{k'+6}(F4) using unconditional K(B, m) vanishing
  have hfg3 : AddGroup.FG (Additive (kanPi F3 f3₀ (k' + 5))) := by
    have : Module.Finite ℤ (Additive (kanPi F f₀ (k' + 5))) := Module.Finite.iff_addGroup_fg.mpr (hF_fg (k' + 3) (by omega))
    exact Module.Finite.iff_addGroup_fg.mp (Module.Finite.equiv (MulEquiv.toAdditive (MulEquiv.ofBijective (kanPiMonoidHom (kanHofibRProj p2 p2₀) (x₀ := f3₀) (y₀ := f₀) rfl (k' + 4)) (hF3pi (k' + 5) (by omega)))).symm.toIntLinearEquiv)
  obtain ⟨hF4conn, hF4pi, hF4_5⟩ := kill_single_pi_modP p hp2 f3₀ (m' := k' + 3) (d := 2) (by omega) (Or.inr rfl) hF3conn hfg3 hF3_5
  let F4 := kanHofibR (postnikovProj F3 (k' + 5)) (postnikovBase F3 (k' + 5) f3₀)
  let f4₀ : F4 _⦋0⦌ := kanHofibRBase (postnikovProj F3 (k' + 5)) (y₀ := postnikovBase F3 (k' + 5) f3₀) rfl
  have _ : KanComplex F4 := kanHofibR_kanComplex _ _
  have hfg4 : AddGroup.FG (Additive (kanPi F4 f4₀ (k' + 6))) := by
    have : Module.Finite ℤ (Additive (kanPi F f₀ (k' + 6))) := Module.Finite.iff_addGroup_fg.mpr (hF_fg (k' + 4) (by omega))
    have : Module.Finite ℤ (Additive (kanPi F3 f3₀ (k' + 6))) :=
      Module.Finite.equiv (MulEquiv.toAdditive (MulEquiv.ofBijective (kanPiMonoidHom (kanHofibRProj p2 p2₀) (x₀ := f3₀) (y₀ := f₀) rfl (k' + 5)) (hF3pi (k' + 6) (by omega)))).symm.toIntLinearEquiv
    exact Module.Finite.iff_addGroup_fg.mp (Module.Finite.equiv (MulEquiv.toAdditive (MulEquiv.ofBijective (kanPiMonoidHom (kanHofibRProj _ _) (x₀ := f4₀) (y₀ := f3₀) rfl (k' + 5)) (hF4pi (k' + 6) (by omega)))).symm.toIntLinearEquiv)
  obtain ⟨hF5conn, hF5pi, hF5_5⟩ := kill_single_pi_modP p hp2 f4₀ (m' := k' + 4) (d := 1) (by omega) (Or.inl rfl)
    (fun j hj => hF4conn j (by omega)) hfg4 hF4_5
  let F5 := kanHofibR (postnikovProj F4 (k' + 6)) (postnikovBase F4 (k' + 6) f4₀)
  let f5₀ : F5 _⦋0⦌ := kanHofibRBase (postnikovProj F4 (k' + 6)) (y₀ := postnikovBase F4 (k' + 6) f4₀) rfl
  have _ : KanComplex F5 := kanHofibR_kanComplex _ _
  -- Apply mod-p Hurewicz to (k' + 6)-connected F5
  have hhom5 := (hurewicz_modP_equiv p f5₀ (k' + 6) (fun j hj => hF5conn j (by omega))).toEquiv.subsingleton_congr.mp hF5_5
  let e5 : Additive (kanPi F5 f5₀ (k' + 7)) ≃+ Additive (kanPi X x₀ (k' + 7)) :=
    ((MulEquiv.toAdditive (MulEquiv.ofBijective (kanPiMonoidHom (kanHofibRProj _ _) (x₀ := f5₀) (y₀ := f4₀) rfl (k' + 6)) (hF5pi (k' + 7) (by omega)))).trans
      (MulEquiv.toAdditive (MulEquiv.ofBijective (kanPiMonoidHom (kanHofibRProj _ _) (x₀ := f4₀) (y₀ := f3₀) rfl (k' + 6)) (hF4pi (k' + 7) (by omega))))).trans
      ((MulEquiv.toAdditive (MulEquiv.ofBijective (kanPiMonoidHom (kanHofibRProj p2 p2₀) (x₀ := f3₀) (y₀ := f₀) rfl (k' + 6)) (hF3pi (k' + 7) (by omega)))).trans
        (MulEquiv.toAdditive (MulEquiv.ofBijective (kanPiMonoidHom (kanHofibRProj f y₀) (x₀ := f₀) (y₀ := x₀) rfl (k' + 6)) (hFpi_hi (k' + 7) (by omega)))))
  have hhomX : Subsingleton (Additive (kanPi X x₀ (k' + 7)) →+ ZMod p) := ⟨fun φ ψ => by
    have h := hhom5.elim (φ.comp e5.toAddMonoidHom) (ψ.comp e5.toAddMonoidHom)
    exact AddMonoidHom.ext fun x => by simpa using congrArg (fun g : _ →+ ZMod p => g (e5.symm x)) h⟩
  have : AddGroup.FG (Additive (kanPi X x₀ (k' + 7))) := hfg (k' + 5) le_rfl
  exact p_coprime_of_fg_and_hom_zmodP_zero p hhomX

/-- Concrete non-vacuous sanity check at `p = 3`: `H^9` and `H^{10}` of `K(ℤ × ℤ/9, 7)` vanish
mod `3`. -/
theorem modPWhitehead_sanity :
    Subsingleton (ModPCohomology 3 (simplicialEM (ℤ × ZMod 9) 7) 9) ∧
    Subsingleton (ModPCohomology 3 (simplicialEM (ℤ × ZMod 9) 7) 10) :=
  fg_em_modP_vanish_two_three 3 (by decide) (m := 7) le_rfl (ℤ × ZMod 9)

end WhiteheadKilling

end SymmetryPhysics.Topology.GeometricBordism.ModPWhitehead
