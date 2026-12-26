/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.GroupTheory.FiniteAbelian.Basic
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPKZCohomology
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialPostnikov
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.Mod2WhiteheadTwoTorsion

/-!
# Odd-Primary Whitehead Core: Algebraic Detection, Hurewicz Naturality, and Coprime-Order EM

Establishes the core odd-primary homotopy-detection primitives for simply connected Kan complexes:

1. **Algebraic mod-`p` detection (`p_coprime_of_fg_and_hom_zmodP_zero`,
   `no_odd_torsion_of_all_odd_primes`):** vanishing of `Hom(A, 𝔽_p)` on a finitely generated
   abelian group `A` forces `A` to be finite of order coprime to `p`; vanishing for every odd
   prime `p` forces `A` to be finite with zero odd torsion.
2. **Mod-`p` Hurewicz naturality and single-group equivalences (`hurewicz_modP_equiv`,
   `hurewicz_modP_natural`, `singleGroupKanEquiv_modP_of_addEquiv`,
   `postnikovFiberSucc_modP_equiv`).**
3. **Coprime-order Eilenberg–MacLane acyclicity and Postnikov detection
   (`em_one_modP_cohomology_vanish_of_coprime_card`, `em_modP_cohomology_vanish_of_coprime_card`,
   `kanLoopSpaceR_modP_cohomology_vanish_of_acyclic`, `postnikovStage_modP_acyclic`,
   `p_coprime_kanPi_of_modP_vanish`).**
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism
open KanHomotopy SimplicialHurewicz SimplicialEM SimplicialEMLoop KanLoop KanLoopPi
open SingleGroupKan SimplicialPostnikov KanSpectrumHofib Mod2Whitehead
open SimplicialSerre ModPTopology ModPSerre ModPKZ

namespace SymmetryPhysics.Topology.GeometricBordism.ModPWhitehead

/-! ### 1. Algebraic Mod-`p` Detection, Hurewicz Naturality, and Single-Group Equivs -/

section AlgebraAndHurewicz

/-- Any finitely generated abelian group `A` with `Hom(A, 𝔽_p) = 0` (`p` prime) is finite of
order coprime to `p`, with `Nat.card A • x = 0` for all `x : A`. -/
theorem p_coprime_of_fg_and_hom_zmodP_zero (p : ℕ) [Fact (Nat.Prime p)] {A : Type*}
    [AddCommGroup A] [AddGroup.FG A] (hhom : Subsingleton (A →+ ZMod p)) :
    Finite A ∧ ¬ p ∣ Nat.card A ∧ ∀ x : A, Nat.card A • x = 0 := by
  have hp : Nat.Prime p := Fact.out
  obtain ⟨n, ι, _, q, hq, e, ⟨eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  have hn0 : n = 0 := by
    by_contra hn
    let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let φ : A →+ ZMod p := (Int.castAddHom (ZMod p)).comp ((Finsupp.applyAddHom i0).comp
      ((AddMonoidHom.fst (Fin n →₀ ℤ) (DirectSum ι fun i => ZMod (q i ^ e i))).comp eqv.toAddMonoidHom))
    have h0 : φ (eqv.symm (Finsupp.single i0 1, 0)) = 0 :=
      congrArg (fun f : A →+ ZMod p => f _) (hhom.elim φ 0)
    simp [φ] at h0
  have hcop_i : ∀ i : ι, ¬ p ∣ q i ^ e i := fun i hdvd => by
    let castP : ZMod (q i ^ e i) →+ ZMod p := (ZMod.castHom hdvd (ZMod p)).toAddMonoidHom
    let proj : (DirectSum ι fun j => ZMod (q j ^ e j)) →+ ZMod (q i ^ e i) :=
      DirectSum.component ℕ ι (fun j => ZMod (q j ^ e j)) i
    let φ : A →+ ZMod p := castP.comp
      (proj.comp ((AddMonoidHom.snd (Fin n →₀ ℤ) (DirectSum ι fun j => ZMod (q j ^ e j))).comp eqv.toAddMonoidHom))
    have h0 : φ (eqv.symm (0, DirectSum.of (fun j => ZMod (q j ^ e j)) i 1)) = 0 :=
      congrArg (fun f : A →+ ZMod p => f _) (hhom.elim φ 0)
    simp only [φ, proj, castP, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply] at h0
    change ZMod.castHom hdvd (ZMod p) ((DirectSum.of (fun j => ZMod (q j ^ e j)) i 1) i) = 0 at h0
    rw [DirectSum.of_eq_same (β := fun j => ZMod (q j ^ e j)) i (1 : ZMod (q i ^ e i)), map_one] at h0
    exact one_ne_zero h0
  have : ∀ i : ι, NeZero (q i ^ e i) := fun i => ⟨pow_ne_zero _ (hq i).ne_zero⟩
  let dEquiv : (DirectSum ι fun i => ZMod (q i ^ e i)) ≃ (∀ i : ι, ZMod (q i ^ e i)) :=
    { toFun := fun x i => x i
      invFun := fun f => ∑ i : ι, DirectSum.of (fun j => ZMod (q j ^ e j)) i (f i)
      left_inv := fun x => by
        ext j; dsimp only; rw [DirectSum.sum_apply, Finset.sum_eq_single j]
        · exact DirectSum.of_eq_same (β := fun k => ZMod (q k ^ e k)) j (x j)
        · intro i _ hij; exact DirectSum.of_eq_of_ne (β := fun k => ZMod (q k ^ e k)) i j (x i) hij.symm
        · intro hj; exact absurd (Finset.mem_univ j) hj
      right_inv := fun f => funext fun j => by
        dsimp only; rw [DirectSum.sum_apply, Finset.sum_eq_single j]
        · exact DirectSum.of_eq_same (β := fun k => ZMod (q k ^ e k)) j (f j)
        · intro i _ hij; exact DirectSum.of_eq_of_ne (β := fun k => ZMod (q k ^ e k)) i j (f i) hij.symm
        · intro hj; exact absurd (Finset.mem_univ j) hj }
  have hfin_free : Finite (Fin n →₀ ℤ) := by
    subst hn0; have : Subsingleton (Fin 0 →₀ ℤ) := ⟨fun _ _ => Finsupp.ext fun i => Fin.elim0 i⟩; infer_instance
  have hfin_tor : Finite (DirectSum ι fun i => ZMod (q i ^ e i)) := Finite.of_equiv _ dEquiv.symm
  have hfinA : Finite A := Finite.of_equiv _ eqv.symm.toEquiv
  have hcard_free : Nat.card (Fin n →₀ ℤ) = 1 := by
    subst hn0; have : Unique (Fin 0 →₀ ℤ) := ⟨⟨0⟩, fun _ => Finsupp.ext fun i => Fin.elim0 i⟩; exact Nat.card_unique
  have hcard_tor : Nat.card (DirectSum ι fun i => ZMod (q i ^ e i)) = ∏ i : ι, q i ^ e i := by
    rw [Nat.card_congr dEquiv, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ => Nat.card_eq_fintype_card.trans (ZMod.card _)
  have hcardA : Nat.card A = ∏ i : ι, q i ^ e i := by
    rw [Nat.card_congr eqv.toEquiv, Nat.card_prod, hcard_free, one_mul, hcard_tor]
  have hndvd : ¬ p ∣ ∏ i : ι, q i ^ e i := fun hdvd => by
    obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff (fun j => q j ^ e j)).mp hdvd
    exact hcop_i i hi
  refine ⟨hfinA, hcardA ▸ hndvd, fun x => eqv.injective ?_⟩
  rw [map_nsmul, map_zero, hcardA]; apply Prod.ext
  · subst hn0; exact Finsupp.ext fun i => Fin.elim0 i
  · ext i; change ((∏ j : ι, q j ^ e j) • (eqv x).2) i = 0
    have hsm : ((∏ j : ι, q j ^ e j) • (eqv x).2) i = (∏ j : ι, q j ^ e j) • ((eqv x).2 i) :=
      map_nsmul (DirectSum.component ℕ ι (fun j => ZMod (q j ^ e j)) i) _ _
    rw [hsm]
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j => q j ^ e j) (Finset.mem_univ i)
    rw [hk, mul_comm, mul_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- If an abelian group `A` is finite of order coprime to every odd prime `p` (with
`Nat.card A • x = 0`), then `A` has zero odd torsion. -/
theorem no_odd_torsion_of_all_odd_primes {A : Type*} [AddCommGroup A]
    (hodd : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 2 → Finite A ∧ ¬ p ∣ Nat.card A ∧ ∀ x : A, Nat.card A • x = 0) :
    Finite A ∧ ∀ (x : A) (r : ℕ), Odd r → r • x = 0 → x = 0 := by
  have h3 := hodd 3 (by decide)
  refine ⟨h3.1, fun x r hr hrx => ?_⟩
  have hcop : Nat.Coprime r (Nat.card A) := by
    refine Nat.coprime_of_dvd fun p hp hpr hpa => ?_
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hp2 : p ≠ 2 := fun h2 => by
      subst h2; obtain ⟨k, hk⟩ := hr; obtain ⟨m, hm⟩ := hpr; omega
    exact (hodd p hp2).2.1 hpa
  have hbez : (Nat.gcdA r (Nat.card A) : ℤ) * (r : ℤ) + (Nat.gcdB r (Nat.card A) : ℤ) * (Nat.card A : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab r (Nat.card A); rw [hcop.gcd_eq_one] at h
    push_cast at h; linarith
  have h1 : (1 : ℤ) • x = 0 := by
    rw [← hbez, add_zsmul, mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul, hrx, h3.2.2 x, smul_zero, smul_zero, add_zero]
  simpa using h1

/-- Mod-`p` Cohomological Simplicial Hurewicz isomorphism. -/
def hurewicz_modP_equiv (p : ℕ) {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌) (n : ℕ)
    (hconn : ∀ k < n + 1, Subsingleton (kanPi F f₀ k)) :
    ModPCohomology p F (n + 1) ≃+ (Additive (kanPi F f₀ (n + 1)) →+ ZMod p) :=
  (modPCohomologyEquivSimp p F (n + 1)).trans (hurewicz_cohomology_equiv (ZMod p) f₀ n hconn)

/-- Naturality of `hurewicz_modP_equiv` with respect to pointed maps `f : X ⟶ Y` between
`n`-connected Kan complexes. -/
theorem hurewicz_modP_natural (p : ℕ) {X Y : SSet.{0}} [KanComplex X] [KanComplex Y]
    (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hfx : f.app (op ⦋0⦌) x₀ = y₀) (n : ℕ)
    (hX : ∀ k < n + 1, Subsingleton (kanPi X x₀ k)) (hY : ∀ k < n + 1, Subsingleton (kanPi Y y₀ k))
    (u : ModPCohomology p Y (n + 1)) :
    hurewicz_modP_equiv p x₀ n hX (modPCohomologyMap p f (n + 1) u) =
      (hurewicz_modP_equiv p y₀ n hY u).comp (kanPiMonoidHom f hfx n).toAdditive := by
  let EX := eilenbergSub X x₀ (n + 1); let EY := eilenbergSub Y y₀ (n + 1)
  let eX := eilenbergSubBase X x₀ (n + 1); let eY := eilenbergSubBase Y y₀ (n + 1)
  let fE : (EX : SSet.{0}) ⟶ (EY : SSet.{0}) :=
    { app := fun q => TypeCat.ofHom fun σ => ⟨f.app q σ.1, fun k hk φ => by
        have h1 := congrArg (f.app (op ⦋k⦌)) (σ.2 k hk φ)
        have hnat : Y.map φ.op (f.app q σ.1) = f.app (op ⦋k⦌) (X.map φ.op σ.1) :=
          (ConcreteCategory.congr_hom (f.naturality φ.op) σ.1).symm
        rw [hnat, h1]; exact (ConcreteCategory.congr_hom (f.naturality (⦋k⦌.const ⦋0⦌ 0).op) x₀).trans (congrArg (Y.map _) hfx)⟩
      naturality := fun _ _ ψ => by ext σ; apply Subtype.ext; exact ConcreteCategory.congr_hom (f.naturality ψ) σ.1 }
  have hfE_comp : fE ≫ EY.ι = EX.ι ≫ f := rfl
  have hfE0 : fE.app (op ⦋0⦌) eX = eY := Subtype.ext hfx
  have hpi_comm : ∀ a : kanPi EX eX (n + 1),
      kanPiMonoidHom EY.ι rfl n (kanPiMonoidHom fE hfE0 n a) = kanPiMonoidHom f hfx n (kanPiMonoidHom EX.ι rfl n a) := fun a =>
    Quot.inductionOn a fun s => congrArg kanPiMk (RelativeMorphism.ext (by
      change (s.map ≫ fE) ≫ EY.ι = (s.map ≫ EX.ι) ≫ f; rw [Category.assoc, Category.assoc, hfE_comp]))
  have hpi_symm : ∀ b : kanPi X x₀ (n + 1),
      (eilenbergSub_kanPiMulEquiv y₀ (n + 1) n hY).symm (kanPiMonoidHom f hfx n b) =
        kanPiMonoidHom fE hfE0 n ((eilenbergSub_kanPiMulEquiv x₀ (n + 1) n hX).symm b) := fun b =>
    (eilenbergSub_kanPiMulEquiv y₀ (n + 1) n hY).injective <| by
      rw [MulEquiv.apply_symm_apply]
      exact (congrArg (kanPiMonoidHom f hfx n) (MulEquiv.apply_symm_apply (eilenbergSub_kanPiMulEquiv x₀ (n + 1) n hX) b)).symm.trans (hpi_comm _).symm
  refine Quotient.inductionOn' u fun α => ?_
  apply AddMonoidHom.ext; intro x
  let b := Additive.toMul x
  obtain ⟨s, hs⟩ := Quot.exists_rep ((eilenbergSub_kanPiMulEquiv x₀ (n + 1) n hX).symm b)
  change hurewicz_modP_equiv p x₀ n hX (modPCohomologyMap p f (n + 1) (modPCohomologyMk p Y (n + 1) α)) x =
    ((hurewicz_modP_equiv p y₀ n hY (modPCohomologyMk p Y (n + 1) α)).comp (kanPiMonoidHom f hfx n).toAdditive) x
  have hL : hurewicz_modP_equiv p x₀ n hX (modPCohomologyMap p f (n + 1) (modPCohomologyMk p Y (n + 1) α)) x =
      α.1 (f.app (op ⦋n + 1⦌) (EX.ι.app (op ⦋n + 1⦌) (SSet.yonedaEquiv s.map))) -
      α.1 (f.app (op ⦋n + 1⦌) (EX.ι.app (op ⦋n + 1⦌) (constSimplex eX (n + 1)))) := by
    unfold hurewicz_modP_equiv hurewicz_cohomology_equiv
    simp only [AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk, AddMonoidHom.comp_apply]
    change Quot.lift _ _ ((eilenbergSub_kanPiMulEquiv x₀ (n + 1) n hX).symm b) = _
    rw [← hs]; rfl
  have hR : ((hurewicz_modP_equiv p y₀ n hY (modPCohomologyMk p Y (n + 1) α)).comp (kanPiMonoidHom f hfx n).toAdditive) x =
      α.1 (EY.ι.app (op ⦋n + 1⦌) (SSet.yonedaEquiv (ptSimplexMap fE hfE0 s).map)) -
      α.1 (EY.ι.app (op ⦋n + 1⦌) (constSimplex eY (n + 1))) := by
    unfold hurewicz_modP_equiv hurewicz_cohomology_equiv
    simp only [AddMonoidHom.comp_apply, AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk]
    change Quot.lift _ _ ((eilenbergSub_kanPiMulEquiv y₀ (n + 1) n hY).symm (kanPiMonoidHom f hfx n b)) = _
    rw [hpi_symm b, ← hs]; rfl
  rw [hL, hR]
  exact congrArg₂ (· - ·)
    (congrArg α.1 (congrArg (EY.ι.app (op ⦋n + 1⦌)) (SSet.yonedaEquiv_comp s.map fE)).symm)
    (congrArg α.1 ((ConcreteCategory.congr_hom (f.naturality (⦋n + 1⦌.const ⦋0⦌ 0).op) x₀).trans (congrArg (Y.map _) hfx)))

/-- Mod-`p` cohomology isomorphism for any single-group Kan complex `F` in degree `n + 1`. -/
def singleGroupKanEquiv_modP_of_addEquiv (p : ℕ) (G : Type) [AddCommGroup G]
    {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌) (n : ℕ)
    (hsingle : ∀ k ≠ n + 1, Subsingleton (kanPi F f₀ k))
    (φ_F : Additive (kanPi F f₀ (n + 1)) ≃+ G) (k : ℕ) :
    ModPCohomology p (simplicialEM G (n + 1)) k ≃+ ModPCohomology p F k :=
  ((modPCohomologyEquivSimp p _ k).trans
    (singleGroupKanEquiv_cohomology_of_addEquiv (ZMod p) G f₀ n hsingle φ_F k)).trans
    (modPCohomologyEquivSimp p F k).symm

/-- Mod-`p` cohomology equivalence between the `(n + 1)`-st Postnikov fiber and `K(π_{n+2}(X), n + 2)`. -/
def postnikovFiberSucc_modP_equiv (p : ℕ) {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌) (n k : ℕ) :
    ModPCohomology p (simplicialEM (Additive (kanPi X x₀ (n + 2))) (n + 2)) k ≃+
      ModPCohomology p (postnikovFiber X (n + 1) x₀) k :=
  singleGroupKanEquiv_modP_of_addEquiv p (Additive (kanPi X x₀ (n + 2))) (postnikovFiberBase X (n + 1) x₀) (n + 1)
    (fun m hm => postnikovFiber_kanPi_subsingleton x₀ (n + 1) m hm)
    (MulEquiv.toAdditive (postnikovFiber_kanPiMulEquiv x₀ (n + 1))) k

end AlgebraAndHurewicz

/-! ### 2. Coprime-Order `K(G, n)` Acyclicity and Mod-`p` Postnikov Detection -/

section CoprimeOrderEM

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- For any finite abelian group `G` with `¬ p ∣ Nat.card G`, `H^q(K(G, 1); 𝔽_p) = 0` for all `q > 0`. -/
theorem em_one_modP_cohomology_vanish_of_coprime_card (G : Type) [AddCommGroup G] [Finite G]
    (hcop : ¬ p ∣ Nat.card G) {q : ℕ} (hq : 0 < q) :
    Subsingleton (ModPCohomology p (simplicialEM G 1) q) := by
  let _ : Fintype G := Fintype.ofFinite G
  have hcard : (Fintype.card G : ZMod p) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card]; intro h; exact hcop ((ZMod.natCast_eq_zero_iff _ p).mp h)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  suffices h0 : ∀ u : ModPCohomology p (simplicialEM G 1) (m + 1), u = 0 from ⟨fun a b => (h0 a).trans (h0 b).symm⟩
  intro u; refine Quotient.inductionOn' u fun c => (Submodule.Quotient.mk_eq_zero _).mpr ?_
  refine ⟨fun β => (Fintype.card G : ZMod p)⁻¹ * ∑ g : G, c.1 (em1Cone g β), Subtype.ext (funext fun α => ?_)⟩
  have hsum0 : (∑ g : G, modPCoboundary p (simplicialEM G 1) (m + 1) c.1 (em1Cone g α)) = 0 :=
    Finset.sum_eq_zero fun g _ => congrFun c.2 (em1Cone g α)
  have hsplit : ∀ g : G, modPCoboundary p (simplicialEM G 1) (m + 1) c.1 (em1Cone g α) =
      c.1 α - ∑ s : Fin (m + 2), (-1 : ZMod p) ^ s.val * c.1 ((simplicialEM G 1).δ s.succ (em1Cone g α)) := fun g => by
    rw [modPCoboundary_apply, Fin.sum_univ_succ, em1Cone_δ0, Fin.val_zero, pow_zero, one_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun s _ => by rw [Fin.val_succ, pow_succ]; ring
  simp_rw [hsplit] at hsum0
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum0
  have htail : (∑ g : G, ∑ s : Fin (m + 2), (-1 : ZMod p) ^ s.val * c.1 ((simplicialEM G 1).δ s.succ (em1Cone g α))) =
      modPCoboundary p (simplicialEM G 1) m (fun β => ∑ g : G, c.1 (em1Cone g β)) α := by
    rw [Finset.sum_comm, modPCoboundary_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]; by_cases hs : s = 0
    · subst hs
      have h1 : ∀ g : G, (simplicialEM G 1).δ (Fin.succ (0 : Fin (m + 2))) (em1Cone g α) =
          em1Cone (g + α.1 (em1PairSimp (m + 1) 0 1 (Fin.zero_le _))) ((simplicialEM G 1).δ 0 α) := fun g => em1Cone_δ1 g α
      simp_rw [h1]
      exact Equiv.sum_comp (Equiv.addRight (α.1 (em1PairSimp (m + 1) 0 1 (Fin.zero_le _))))
        (fun g => (-1 : ZMod p) ^ (0 : Fin (m + 2)).val * c.1 (em1Cone g ((simplicialEM G 1).δ 0 α)))
    · exact Finset.sum_congr rfl fun g _ => congrArg (fun x => (-1 : ZMod p) ^ s.val * c.1 x) (em1Cone_δ_succ g α s hs)
  rw [htail] at hsum0
  have hcob : modPCoboundary p (simplicialEM G 1) m (fun β => (Fintype.card G : ZMod p)⁻¹ * ∑ g : G, c.1 (em1Cone g β)) α =
      (Fintype.card G : ZMod p)⁻¹ * modPCoboundary p (simplicialEM G 1) m (fun β => ∑ g : G, c.1 (em1Cone g β)) α := by
    simp only [modPCoboundary_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  change modPCoboundary p (simplicialEM G 1) m (fun β => (Fintype.card G : ZMod p)⁻¹ * ∑ g : G, c.1 (em1Cone g β)) α = c.1 α
  rw [hcob, ← sub_eq_zero.mp hsum0, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- For any finite abelian group `G` with `¬ p ∣ Nat.card G` and every `n ≥ 1`,
`H^q(K(G, n); 𝔽_p) = 0` for all `q > 0`. -/
theorem em_modP_cohomology_vanish_of_coprime_card (G : Type) [AddCommGroup G] [Finite G]
    (hcop : ¬ p ∣ Nat.card G) :
    ∀ n ≥ 1, ∀ q > 0, Subsingleton (ModPCohomology p (simplicialEM G n) q) := by
  intro n; induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ q hq; cases n with
    | zero => exact em_one_modP_cohomology_vanish_of_coprime_card p G hcop hq
    | succ n' =>
      let B := simplicialEM G (n' + 2); let b₀ := simplicialEMBase G (n' + 2)
      have hB : ∀ j < 2, Subsingleton (kanPi B b₀ j) := fun _ hj => kanPi_simplicialEM_ne G (by omega)
      have hL0 := kanLoopSpaceR_connected b₀ (hB 1 (by omega))
      have hLne : ∀ k ≠ n' + 1, Subsingleton (kanPi (kanLoopSpaceR B b₀) (kanLoopRBase B b₀) k) := fun k hk => by
        cases k with
        | zero => exact hL0
        | succ k' => exact (kanLoopRPiMulEquiv B b₀ k').toEquiv.subsingleton_congr.mpr (kanPi_simplicialEM_ne G (by omega))
      let eG : Additive (kanPi (kanLoopSpaceR B b₀) (kanLoopRBase B b₀) (n' + 1)) ≃+ G :=
        (MulEquiv.toAdditive (kanLoopRPiMulEquiv B b₀ n')).trans (kanPi_simplicialEM_self_succ G (n' + 1))
      have hLcoh : ∀ r > 0, Subsingleton (ModPCohomology p (kanLoopSpaceR B b₀) r) := fun r hr =>
        (singleGroupKanEquiv_modP_of_addEquiv p G (kanLoopRBase B b₀) n' hLne eG r).toEquiv.subsingleton_congr.mp (ih (by omega) r hr)
      have hbij := modPCohomology_iso_of_fiber_acyclic p (kanPathProjR B b₀) b₀ hB (kanLoopRBase B b₀) hL0 hLcoh hq
      have hP0 : Subsingleton (ModPCohomology p (kanPathSpaceR B b₀) q) :=
        (modPCohomologyEquivSimp p _ q).toEquiv.subsingleton_congr.mpr
          (hurewicz_cohomology_vanish (ZMod p) (kanPathRBase B b₀) hq (Nat.lt_succ_self q) (fun j _ => kanPathSpaceR_pi_subsingleton B b₀ j))
      exact ⟨fun a b => hbij.1 (hP0.elim _ _)⟩

/-- If `B` is simply connected and mod-`p` acyclic, then `Ω_R(B, b₀)` is mod-`p` acyclic. -/
theorem kanLoopSpaceR_modP_cohomology_vanish_of_acyclic {B : SSet.{0}} [KanComplex B] (b₀ : B _⦋0⦌)
    (hB : ∀ j < 2, Subsingleton (kanPi B b₀ j))
    (hBcoh : ∀ q > 0, Subsingleton (ModPCohomology p B q)) :
    ∀ q > 0, Subsingleton (ModPCohomology p (kanLoopSpaceR B b₀) q) := by
  have hL0 := kanLoopSpaceR_connected b₀ (hB 1 (by omega))
  intro q; induction q using Nat.strongRecOn with
  | ind q ih =>
    intro hq
    have hP0 : Subsingleton (ModPCohomology p (kanPathSpaceR B b₀) q) :=
      (modPCohomologyEquivSimp p _ q).toEquiv.subsingleton_congr.mpr
        (hurewicz_cohomology_vanish (ZMod p) (kanPathRBase B b₀) hq (Nat.lt_succ_self q) (fun j _ => kanPathSpaceR_pi_subsingleton B b₀ j))
    let τ := modPSerreTransgression p (kanPathProjR B b₀) b₀ le_rfl hB (kanLoopRBase B b₀) hL0
      (fun r hr hrq => ih r hrq hr) hq (n := q) (by omega)
    have hex := modPSerre_exact_at_fiber p (kanPathProjR B b₀) b₀ le_rfl hB (kanLoopRBase B b₀) hL0
      (fun r hr hrq => ih r hrq hr) hq (n := q) (by omega)
    have h0 : ∀ u : ModPCohomology p (TransgressionSS.fiberSubcomplex (kanPathProjR B b₀) b₀ : SSet.{0}) q, u = 0 := fun u => by
      have hu : u ∈ LinearMap.ker τ := by rw [LinearMap.mem_ker]; exact (hBcoh (q + 1) (by omega)).elim _ 0
      rw [← hex] at hu; rcases hu with ⟨w, rfl⟩; rw [hP0.elim w 0, map_zero]
    exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

/-- If `X` is simply connected and `π_{j+2}(X)` is finite of order coprime to `p` for `j + 2 ≤ m`,
then `P_m X` is mod-`p` acyclic. -/
theorem postnikovStage_modP_acyclic {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌)
    (hX : ∀ j < 2, Subsingleton (kanPi X x₀ j)) (m : ℕ)
    (hcop : ∀ j, j + 2 ≤ m →
      Finite (Additive (kanPi X x₀ (j + 2))) ∧ ¬ p ∣ Nat.card (Additive (kanPi X x₀ (j + 2)))) :
    ∀ q > 0, Subsingleton (ModPCohomology p (postnikovStage X m) q) := by
  induction m with
  | zero =>
    intro q hq
    have hpi : ∀ j, Subsingleton (kanPi (postnikovStage X 0) (postnikovBase X 0 x₀) j) := fun j => by
      cases j with
      | zero => exact (Equiv.ofBijective _ (postnikovProj_kanPi_bijective x₀ (le_refl 0))).subsingleton_congr.mp (hX 0 (by omega))
      | succ _ => exact postnikovStage_kanPi_subsingleton x₀ (Nat.zero_lt_succ _)
    exact (modPCohomologyEquivSimp p _ q).toEquiv.subsingleton_congr.mpr
      (hurewicz_cohomology_vanish (ZMod p) _ hq (Nat.lt_succ_self q) (fun j _ => hpi j))
  | succ m ih =>
    cases m with
    | zero =>
      intro q hq
      have hpi : ∀ j, Subsingleton (kanPi (postnikovStage X 1) (postnikovBase X 1 x₀) j) := fun j => by
        by_cases hj : j ≤ 1
        · exact (Equiv.ofBijective _ (postnikovProj_kanPi_bijective x₀ hj)).subsingleton_congr.mp (hX j (by omega))
        · exact postnikovStage_kanPi_subsingleton x₀ (by omega)
      exact (modPCohomologyEquivSimp p _ q).toEquiv.subsingleton_congr.mpr
        (hurewicz_cohomology_vanish (ZMod p) _ hq (Nat.lt_succ_self q) (fun j _ => hpi j))
    | succ m' =>
      intro q hq
      have hB : ∀ j < 2, Subsingleton (kanPi (postnikovStage X (m' + 1)) (postnikovBase X (m' + 1) x₀) j) :=
        fun j hj => (Equiv.ofBijective _ (postnikovProj_kanPi_bijective x₀ (by omega))).subsingleton_congr.mp (hX j hj)
      have hF0 := postnikovFiber_kanPi_subsingleton x₀ (m' + 1) 0 (by omega)
      obtain ⟨_, hc⟩ := hcop m' le_rfl
      have hFcoh : ∀ r > 0, Subsingleton (ModPCohomology p (postnikovFiber X (m' + 1) x₀ : SSet.{0}) r) :=
        fun r hr => (postnikovFiberSucc_modP_equiv p x₀ m' r).toEquiv.subsingleton_congr.mp
          (em_modP_cohomology_vanish_of_coprime_card p (Additive (kanPi X x₀ (m' + 2))) hc (m' + 2) (by omega) r hr)
      have hbij := modPCohomology_iso_of_fiber_acyclic p (postnikovStep X (m' + 1)) (postnikovBase X (m' + 1) x₀)
        hB (postnikovFiberBase X (m' + 1) x₀) hF0 hFcoh hq
      have hIH := ih (fun j hj => hcop j (Nat.le_succ_of_le hj)) q hq
      exact ⟨fun a b => by obtain ⟨u, rfl⟩ := hbij.2 a; obtain ⟨v, rfl⟩ := hbij.2 b; rw [hIH.elim u v]⟩

/-- **Mod-`p` Postnikov detection:** if `X` is simply connected with finitely generated `π_{m+2}(X)`
(`m + 2 ≤ N`) and `H^q(X; 𝔽_p) = 0` for `1 ≤ q ≤ N`, then every `π_{m+2}(X)` (`m + 2 ≤ N`) is
finite of order coprime to `p`. -/
theorem p_coprime_kanPi_of_modP_vanish {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌)
    (hX : ∀ j < 2, Subsingleton (kanPi X x₀ j)) {N : ℕ}
    (hfg : ∀ m, m + 2 ≤ N → AddGroup.FG (Additive (kanPi X x₀ (m + 2))))
    (hcoh : ∀ q, 1 ≤ q → q ≤ N → Subsingleton (ModPCohomology p X q)) :
    ∀ m, m + 2 ≤ N →
      Finite (Additive (kanPi X x₀ (m + 2))) ∧ ¬ p ∣ Nat.card (Additive (kanPi X x₀ (m + 2))) ∧
        ∀ x : Additive (kanPi X x₀ (m + 2)), Nat.card (Additive (kanPi X x₀ (m + 2))) • x = 0 := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hmN
    let P := postnikovStage X (m + 1); let pMap := postnikovProj X (m + 1); let p₀ := postnikovBase X (m + 1) x₀
    let F := kanHofibR pMap p₀; let f₀ : F _⦋0⦌ := kanHofibRBase pMap (y₀ := p₀) rfl
    have _ : KanComplex F := kanHofibR_kanComplex pMap p₀
    have hPsc : ∀ j < 2, Subsingleton (kanPi P p₀ j) := fun j hj =>
      (Equiv.ofBijective _ (postnikovProj_kanPi_bijective x₀ (by omega))).subsingleton_congr.mp (hX j hj)
    have hPacyc := postnikovStage_modP_acyclic p x₀ hX (m + 1) fun j hj => let h := ih j (by omega) (by omega); ⟨h.1, h.2.1⟩
    have hL0 := kanLoopSpaceR_connected p₀ (hPsc 1 (by omega))
    have hLacyc := kanLoopSpaceR_modP_cohomology_vanish_of_acyclic p p₀ hPsc hPacyc
    have hFconn : ∀ j < m + 2, Subsingleton (kanPi F f₀ j) := fun j hj => by
      cases j with
      | zero => exact kanHofibR_connected pMap rfl (hX 0 (by omega)) hL0
      | succ j' =>
        have hconst : ∀ a : kanPi F f₀ (j' + 1), a = 1 := fun a => by
          have hp_a : kanPiMap pMap (y₀ := p₀) rfl (j' + 1) (kanPiMonoidHom (kanHofibRProj pMap p₀) rfl j' a) =
              kanPiMap pMap (y₀ := p₀) rfl (j' + 1) 1 :=
            ((kanHofibR_exact_at_source pMap rfl j' _).mpr ⟨a, rfl⟩).trans (kanPiMonoidHom pMap (y₀ := p₀) rfl j').map_one.symm
          have hproj_a : kanPiMonoidHom (kanHofibRProj pMap p₀) rfl j' a = 1 :=
            (postnikovProj_kanPi_bijective x₀ (n := m + 1) (k := j' + 1) (by omega)).1 hp_a
          obtain ⟨y, rfl⟩ := (kanHofibR_exact_at_hofib pMap rfl j' a).mp hproj_a
          by_cases hlt : j' + 2 ≤ m + 1
          · obtain ⟨u, hu⟩ := (postnikovProj_kanPi_bijective x₀ (n := m + 1) (k := j' + 2) hlt).2 y
            exact (kanHofibR_exact_at_target pMap rfl j' y).mpr ⟨u, hu⟩
          · rw [(postnikovStage_kanPi_subsingleton x₀ (by omega)).elim y 1]; exact (kanHofibRDelta pMap rfl j').map_one
        exact ⟨fun a b => (hconst a).trans (hconst b).symm⟩
    have hFpi_bij : Function.Bijective (kanPiMonoidHom (kanHofibRProj pMap p₀) (x₀ := f₀) (y₀ := x₀) rfl (m + 1)) := by
      refine ⟨(injective_iff_map_eq_one _).mpr fun a ha => ?_, fun x => ?_⟩
      · obtain ⟨y, rfl⟩ := (kanHofibR_exact_at_hofib pMap rfl (m + 1) a).mp ha
        rw [(postnikovStage_kanPi_subsingleton x₀ (by omega)).elim y 1]; exact (kanHofibRDelta pMap rfl (m + 1)).map_one
      · exact (kanHofibR_exact_at_source pMap rfl (m + 1) x).mp ((postnikovStage_kanPi_subsingleton x₀ (by omega)).elim _ 1)
    let iso := kanLoopRIsoHofibRFiber pMap (rfl : pMap.app (op ⦋0⦌) x₀ = p₀)
    let f₀H : (kanFiber (kanHofibRProj pMap p₀) x₀ : SSet.{0}) _⦋0⦌ := iso.hom.app (op ⦋0⦌) (kanLoopRBase P p₀)
    have hFH0 := kanPi_subsingleton_of_iso iso.symm (ConcreteCategory.congr_hom (NatTrans.congr_app iso.hom_inv_id (op ⦋0⦌)) _) hL0
    have hFH : ∀ q > 0, Subsingleton (ModPCohomology p (kanFiber (kanHofibRProj pMap p₀) x₀ : SSet.{0}) q) :=
      fun q hq => (modPCohomologyEquivOfIso p iso q).toEquiv.subsingleton_congr.mpr (hLacyc q hq)
    have hFcoh_bij := modPCohomology_iso_of_fiber_acyclic p (kanHofibRProj pMap p₀) x₀ hX f₀H hFH0 hFH (k := m + 2) (by omega)
    have hFcoh0 : Subsingleton (ModPCohomology p F (m + 2)) := ⟨fun a b => by
      obtain ⟨u, rfl⟩ := hFcoh_bij.2 a; obtain ⟨v, rfl⟩ := hFcoh_bij.2 b; rw [(hcoh (m + 2) (by omega) hmN).elim u v]⟩
    have hhomF := (hurewicz_modP_equiv p f₀ (m + 1) hFconn).toEquiv.subsingleton_congr.mp hFcoh0
    let ePi := MulEquiv.toAdditive (MulEquiv.ofBijective _ hFpi_bij)
    have hhomX : Subsingleton (Additive (kanPi X x₀ (m + 2)) →+ ZMod p) := ⟨fun φ ψ => by
      have h := hhomF.elim (φ.comp ePi.toAddMonoidHom) (ψ.comp ePi.toAddMonoidHom)
      exact AddMonoidHom.ext fun x => by simpa using congrArg (fun g : _ →+ ZMod p => g (ePi.symm x)) h⟩
    have : AddGroup.FG (Additive (kanPi X x₀ (m + 2))) := hfg m hmN
    exact p_coprime_of_fg_and_hom_zmodP_zero p hhomX

/-- Concrete non-vacuous sanity check at `p = 3`: `K(ℤ/2, 8)` is mod-3 acyclic in all positive
degrees and `p_coprime_kanPi_of_modP_vanish` certifies `3 ∤ |π_8(K(ℤ/2, 8))|`. -/
theorem modPWhiteheadCore_sanity :
    ¬ 3 ∣ Nat.card (Additive (kanPi (simplicialEM (ZMod 2) 8) (simplicialEMBase (ZMod 2) 8) 8)) := by
  have hcop2 : ¬ 3 ∣ Nat.card (ZMod 2) := by rw [Nat.card_eq_fintype_card, ZMod.card]; decide
  have hdet := p_coprime_kanPi_of_modP_vanish 3 (simplicialEMBase (ZMod 2) 8)
    (fun _ hj => kanPi_simplicialEM_ne (ZMod 2) (by omega)) (N := 8)
    (fun m _ => by
      by_cases hm : m = 6
      · subst hm; have : Finite (Additive (kanPi (simplicialEM (ZMod 2) 8) (simplicialEMBase (ZMod 2) 8) 8)) :=
          Finite.of_equiv (ZMod 2) (kanPi_simplicialEM_self_succ (ZMod 2) 7).symm.toEquiv
        exact AddGroup.fg_of_finite
      · have : Subsingleton (Additive (kanPi (simplicialEM (ZMod 2) 8) (simplicialEMBase (ZMod 2) 8) (m + 2))) :=
          Additive.ofMul.subsingleton_congr.mp (kanPi_simplicialEM_ne (ZMod 2) (by omega))
        exact AddGroup.fg_of_finite)
    (fun q hq _ => em_modP_cohomology_vanish_of_coprime_card 3 (ZMod 2) hcop2 8 (by omega) q hq) 6 le_rfl
  exact hdet.2.1

end CoprimeOrderEM

end SymmetryPhysics.Topology.GeometricBordism.ModPWhitehead
