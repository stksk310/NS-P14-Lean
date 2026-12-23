module

public import NSP14.Main
public import TangentConeBetti.Statement

@[expose] public section

/-!
# Solution

This file identifies the definitions of the statement with those used in the development. It then
applies `NSP14.NumericalSemigroup.p14_totalBetti_le_intervalCompletion`, which is the main theorem of
the development.
-/
open CategoryTheory
namespace TangentConeBetti

variable (S : AddSubmonoid ℕ) (k : Type) [Field k]

/-! ### Identification with the definitions of the development -/

section Bridge

variable (T : NSP14.NumericalSemigroup)

theorem minimalGenerators_eq : minimalGenerators T.carrier = {a | T.IsAtom a.val} := by
  ext a
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨a.2, Nat.pos_of_ne_zero fun h' => h0 (Subtype.ext h'), fun u hu v hv e => ?_⟩
    exact (h ⟨u, hu⟩ ⟨v, hv⟩ (Subtype.ext e)).imp (congrArg Subtype.val) (congrArg Subtype.val)
  · rintro ⟨-, h0, h⟩
    refine ⟨fun h' => h0.ne' (congrArg Subtype.val h'), fun u v e => ?_⟩
    exact (h u u.2 v v.2 (congrArg Subtype.val e)).imp Subtype.ext Subtype.ext

/-- The class in the Rees quotient of an element of `𝔪ⁿ`, placed in degree `n`. -/
noncomputable def pieceMap (n : ℕ) : T.FormalGradedPiece k n →ₗ[k] TangentCone T.carrier k :=
  Submodule.liftQ _
    { toFun := fun f => Ideal.Quotient.mk _
        ⟨Polynomial.monomial n f.val, reesAlgebra.monomial_mem.mpr f.property⟩
      map_add' := fun f g => by
        rw [← map_add]
        exact congrArg _ (Subtype.ext (map_add (Polynomial.monomial n) f.val g.val))
      map_smul' := fun c f => by
        refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
        exact (Polynomial.smul_monomial c n f.val).symm } <| by
    intro f hf
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_map_algebraMap_reesAlgebra_iff _).mpr ?_)
    intro p
    change (Polynomial.monomial n f.val).coeff p ∈ _
    obtain rfl | h := eq_or_ne p n
    · rw [Polynomial.coeff_monomial_same]; exact hf
    · rw [Polynomial.coeff_monomial_of_ne _ h]; exact zero_mem _

/-- The comparison map from the direct sum of the `𝔪ⁿ / 𝔪ⁿ⁺¹` to the Rees quotient. -/
noncomputable def coneHom : T.FormalTangentAlgebra k →ₐ[k] TangentCone T.carrier k :=
  DirectSum.toAlgebra k (T.FormalGradedPiece k) (pieceMap k T) rfl <| by
    intro n p a b
    induction a using Submodule.Quotient.induction_on with
    | _ f =>
      induction b using Submodule.Quotient.induction_on with
      | _ g =>
        refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
        exact (Polynomial.monomial_mul_monomial n p f.val g.val).symm

theorem coneHom_of (n : ℕ) (f : T.formalPowerModule k n) :
    coneHom k T (DirectSum.of (T.FormalGradedPiece k) n (Submodule.Quotient.mk f)) =
      Ideal.Quotient.mk _ ⟨Polynomial.monomial n f.val, reesAlgebra.monomial_mem.mpr f.property⟩ :=
  DirectSum.toAddMonoid_of _ _ _

theorem coneHom_surjective : Function.Surjective (coneHom k T) := by
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [reesAlgebra.as_sum_support f, map_sum]
  exact ⟨∑ n ∈ f.val.support, DirectSum.of (T.FormalGradedPiece k) n
    (Submodule.Quotient.mk ⟨f.val.coeff n, f.property n⟩), by
      rw [map_sum]; exact Finset.sum_congr rfl fun n _ => coneHom_of k T n _⟩

theorem coneHom_injective : Function.Injective (coneHom k T) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  choose r hr using fun n => Submodule.Quotient.mk_surjective (T.formalNextPower k n) (x n)
  let F : reesAlgebra (maximalIdeal T.carrier k) := ∑ n ∈ DFinsupp.support x,
    ⟨Polynomial.monomial n (r n).val, reesAlgebra.monomial_mem.mpr (r n).property⟩
  have hF : Ideal.Quotient.mk _ F = coneHom k T x := by
    conv_rhs => rw [← DirectSum.sum_support_of x]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [← hr n, coneHom_of]
  rw [hx, Ideal.Quotient.eq_zero_iff_mem, mem_map_algebraMap_reesAlgebra_iff] at hF
  refine DFinsupp.ext fun n => ?_
  by_cases hn : n ∈ DFinsupp.support x
  · have h := hF n
    have hc : F.val.coeff n = (r n).val := by
      let c : reesAlgebra (maximalIdeal T.carrier k) →+ semigroupRing T.carrier k :=
        (Polynomial.lcoeff (semigroupRing T.carrier k) n).toAddMonoidHom.comp
          (reesAlgebra (maximalIdeal T.carrier k)).val.toRingHom.toAddMonoidHom
      change c F = _
      rw [map_sum, Finset.sum_eq_single n]
      · exact Polynomial.coeff_monomial_same n _
      · exact fun p _ hp => Polynomial.coeff_monomial_of_ne _ hp.symm
      · exact fun h => (h hn).elim
    rw [hc] at h
    rw [← hr n]
    exact (Submodule.Quotient.mk_eq_zero _).mpr h
  · exact DFinsupp.notMem_support_iff.mp hn

theorem coneHom_atom (a : T.AtomExponent) (h : a.val ≠ 0) :
    coneHom k T (T.fullPolynomialToFormalG k (MvPolynomial.X a)) =
      degreeOneClass T.carrier k a.val h := by
  change coneHom k T (T.completedGradedAlgEquiv k (T.fullPolynomialToG k (MvPolynomial.X a))) = _
  rw [T.fullPolynomialToG_X, T.completedGradedAlgEquiv_initial]
  have key : ∀ n (hn : n = 1) (hx : n ≤ T.order a.val.val),
      coneHom k T (DirectSum.of (T.FormalGradedPiece k) n (T.formalMonomialClass k n a.val hx)) =
        degreeOneClass T.carrier k a.val h := by
    rintro n rfl hx
    exact coneHom_of k T 1 _
  exact key _ (T.atom_order a.property) le_rfl

/-- `bettiNumber`, with the set of minimal generators replaced by an arbitrary set `G`. -/
noncomputable def bettiAux (S : AddSubmonoid ℕ) (G : Set S) (hG : ∀ a ∈ G, a ≠ 0) (i : ℕ) :
    Cardinal :=
  Module.rank k ((ModuleCat.restrictScalars (algebraMap k (MvPolynomial G k))).obj
    (((Tor (ModuleCat (MvPolynomial G k)) i).obj
      ((ModuleCat.restrictScalars
        (MvPolynomial.aeval (R := k) fun a : G =>
          degreeOneClass S k a.1 (hG a.1 a.2)).toRingHom).obj
            (ModuleCat.of _ (TangentCone S k)))).obj
      ((ModuleCat.restrictScalars (MvPolynomial.aeval (R := k) fun _ : G => (0 : k)).toRingHom).obj
        (ModuleCat.of k k))))

theorem bettiAux_congr (S : AddSubmonoid ℕ) {G H : Set S} (h : G = H) (hG : ∀ a ∈ G, a ≠ 0)
    (hH : ∀ a ∈ H, a ≠ 0) (i : ℕ) : bettiAux k S G hG i = bettiAux k S H hH i := by
  subst h; rfl

/-- The Betti numbers of the statement are those of the development. -/
theorem bettiNumber_eq (i : ℕ) :
    bettiNumber T.carrier k i = (NSP14.Homological.totalBetti k T.AtomExponent
      (ModuleCat.of (T.FullPolynomialRing k) (T.FormalTangentAlgebra k)) i : Cardinal) := by
  have hG : ∀ a ∈ {a : T.carrier | T.IsAtom a.val}, a ≠ 0 := fun a ha h =>
    ha.2.1.ne' (congrArg Subtype.val h)
  change bettiAux k T.carrier (minimalGenerators T.carrier) (fun a ha => ha.1) i = _
  rw [bettiAux_congr k T.carrier (minimalGenerators_eq T) _ hG]
  let φ : T.FullPolynomialRing k →ₐ[k] TangentCone T.carrier k :=
    MvPolynomial.aeval fun a : T.AtomExponent => degreeOneClass T.carrier k a.val (hG a.1 a.2)
  have hφ : (coneHom k T).comp (T.fullPolynomialToFormalG k) = φ := by
    refine MvPolynomial.algHom_ext fun a => ?_
    rw [AlgHom.comp_apply, coneHom_atom k T a (hG a.1 a.2)]
    exact (MvPolynomial.aeval_X (R := k)
      (fun a : T.AtomExponent => degreeOneClass T.carrier k a.val (hG a.1 a.2)) a).symm
  let M := (ModuleCat.restrictScalars φ.toRingHom).obj (ModuleCat.of _ (TangentCone T.carrier k))
  let f : T.FormalTangentAlgebra k →ₗ[T.FullPolynomialRing k] M :=
    { toFun := fun x => coneHom k T x
      map_add' := fun x y => map_add (coneHom k T) x y
      map_smul' := fun p x => by
        change coneHom k T (T.fullPolynomialToFormalG k p * x) = φ p * coneHom k T x
        rw [map_mul, ← hφ]; rfl }
  let e : ModuleCat.of (T.FullPolynomialRing k) (T.FormalTangentAlgebra k) ≅ M :=
    LinearEquiv.toModuleIso (X₂ := M) (LinearEquiv.ofBijective f
      ⟨coneHom_injective k T, coneHom_surjective k T⟩)
  let c := (ModuleCat.restrictScalars (algebraMap k (T.FullPolynomialRing k))).mapIso
    (((Tor (ModuleCat (T.FullPolynomialRing k)) i).mapIso e).app
      (NSP14.Homological.residueField k T.AtomExponent))
  have hfin := NSP14.Homological.koszul_homology_finite k T.AtomExponent
    (ModuleCat.of (T.FullPolynomialRing k) (T.FormalTangentAlgebra k)) i
  refine (c.symm ≪≫ NSP14.Homological.torCoefficientIso k T.AtomExponent _ i
    ).toLinearEquiv.rank_eq.trans ?_
  exact (Module.finrank_eq_rank k _).symm

theorem intervalCompletion_eq : intervalCompletion T.carrier = T.intervalCompletionAll.carrier := by
  have hmem (n : ℕ) (hn : T.IsAtom n) : (⟨n, hn.1⟩ : T.carrier) ∈ minimalGenerators T.carrier := by
    rw [minimalGenerators_eq]; exact hn
  rw [T.intervalCompletionAll_carrier, intervalCompletion]
  congr 1
  ext n
  constructor
  · rintro ⟨a, ha, b, hb, h1, h2⟩
    rw [minimalGenerators_eq] at ha hb
    exact ⟨(T.multiplicity_le a.2 ha.2.1).trans h1,
      h2.trans (T.atom_le_maxAtom ((T.mem_atoms_iff _).mpr hb))⟩
  · rintro ⟨h1, h2⟩
    have hM : T.IsAtom T.maxAtom := (T.mem_atoms_iff _).mp (Finset.max'_mem T.atoms _)
    exact ⟨_, hmem _ T.multiplicity_atom, _, hmem _ hM, h1, h2⟩

end Bridge

/-- **Main theorem.** For every numerical semigroup `S` (a submonoid of `ℕ` with finite
complement), every field `k` and every `i`, the `i`-th total Betti number of the tangent cone of
`k⟦S⟧` is at most that of the tangent cone of its interval completion. -/
theorem bettiNumber_le_intervalCompletion (hS : (S : Set ℕ)ᶜ.Finite) (i : ℕ) :
    bettiNumber S k i ≤ bettiNumber (intervalCompletion S) k i := by
  obtain ⟨c, hc⟩ := hS.bddAbove
  let T : NSP14.NumericalSemigroup := ⟨S, c + 1, fun n hn => by
    by_contra h
    exact absurd (hc h) (by omega)⟩
  change bettiNumber T.carrier k i ≤ bettiNumber (intervalCompletion T.carrier) k i
  rw [intervalCompletion_eq, bettiNumber_eq, bettiNumber_eq]
  exact_mod_cast T.p14_totalBetti_le_intervalCompletion k i

end TangentConeBetti
