module

import FloorAdelic
import all FloorAdelic.GeneralFloors
import all FloorAdelic.RationalFrame
import all FloorAdelic.RationalProjection
import all FloorAdelic.CutSize
import all FloorAdelic.Subtuple
import all FloorAdelic.CutField
import all FloorAdelic.CutSequence
import all FloorAdelic.CutSelection
import all FloorAdelic.PowerBounds
import all FloorAdelic.PowerEstimates
import all FloorAdelic.PowerGraph
import all FloorAdelic.PowerGrowth
import all FloorAdelic.PowerRows
import all FloorAdelic.PowerWindows

open FloorAdelic

#print GeneralPosition
#check product_lower
#check rate_nonneg
#print axioms product_lower
#print axioms rate_nonneg

#print window
#check window_ne
#check window_independent
#print axioms window_ne
#print axioms window_independent

#check degree_bound
#print axioms degree_bound

#check primitive_degree_bound
#print axioms primitive_degree_bound

#check exchange
#print axioms exchange

#check independent_weight
#print axioms independent_weight

#check atPower_growth
#print axioms atPower_growth

#check pair_exclusion
#print axioms pair_exclusion

#check Approx.normal
#print axioms Approx.normal

#check Approx.integral_exclusion
#print axioms Approx.integral_exclusion

#check separated_fixed
#print axioms separated_fixed

#check separation
#print axioms separation

#check separation_rat
#print axioms separation_rat

#check exponent_eq
#print axioms exponent_eq

#check Projection.short
#print axioms Projection.short

#check Projection.descend
#print axioms Projection.descend

#check Projection.fixed_after_gap
#print axioms Projection.fixed_after_gap

#check Projection.forward_basis
#print axioms Projection.forward_basis

#check Projection.gain_bound
#print axioms Projection.gain_bound

#check Homogeneous.window_test
#print axioms Homogeneous.window_test

#check Homogeneous.basis_at_test
#print axioms Homogeneous.basis_at_test

#check Homogeneous.exclude_paths
#print axioms Homogeneous.exclude_paths

#check Homogeneous.prefix_bound
#print axioms Homogeneous.prefix_bound

#check prefix_estimate
#print axioms prefix_estimate

#check prefix_estimate_rat
#print axioms prefix_estimate_rat

#check algebraic_independence
#print axioms algebraic_independence

#print PowerSeparation
#print Approx.powerBlock
#check power_separation_rat
#print axioms power_separation_rat
#check rational_combination
#print axioms rational_combination
#check detects_of_independent
#print axioms detects_of_independent
#check algebraic_independence_iff
#print axioms algebraic_independence_iff

#print Covered
#print ThinZeros
#print deletions
#print residueRows
#check growth_finite_iff
#print axioms growth_finite_iff
#check exponent_band
#print axioms exponent_band
#check growth_residue
#print axioms growth_residue
#check growth_sparse_blocks
#print axioms growth_sparse_blocks
#check deletion_exponent
#print axioms deletion_exponent
#check residue_independent
#print axioms residue_independent
#check residue_exponent
#print axioms residue_exponent
#check residue_sum_exponent
#print axioms residue_sum_exponent

#print shift3
#print omitAt
#print template
#check shift3_eq_cantorStep
#print axioms shift3_eq_cantorStep
#check orbit_necessary
#print axioms orbit_necessary
#check Follows.growth_eq
#print axioms Follows.growth_eq
#check template_exponent
#print axioms template_exponent
#check spectrum_iff
#print axioms spectrum_iff

#check finiteSpectrum_eq
#check cantorSet_critical_le
#check orbitMin_null
#check finiteSpectrum_null
#check finiteSpectrum_dim
#print axioms finiteSpectrum_eq
#print axioms cantorSet_critical_le
#print axioms orbitMin_null
#print axioms finiteSpectrum_null
#print axioms finiteSpectrum_dim

#check sparse_independence_iff
#print axioms sparse_independence_iff
#check thin_exponent
#print axioms thin_exponent

#check rational_independence_iff
#print axioms rational_independence_iff

#check spectrumGap_iff
#print axioms spectrumGap_iff

#check finiteSpectrum_gaps
#print axioms finiteSpectrum_gaps

#check gap_thirteen_halves
#print axioms gap_thirteen_halves

#check band_root
#print axioms band_root

#check spectrumBand_zero
#print axioms spectrumBand_zero

#check spectrumBand_dim
#print axioms spectrumBand_dim

#check spectrumBand_dim_one
#print axioms spectrumBand_dim_one

#check spectrumBand_null
#print axioms spectrumBand_null

#check sharp_prefix_estimate
#print axioms sharp_prefix_estimate

#check DelayLower.cubic_gap
#print axioms DelayLower.cubic_gap

#check delay_lower
#print axioms delay_lower

#check optimal_delay
#print axioms optimal_delay

#check seventh_degree
#print axioms seventh_degree

#check periodic_decomposition
#print axioms periodic_decomposition

-- Auxiliary results used in the manuscript.
#check Approx.advance
#print axioms Approx.advance
#check Approx.Frame.exact_degree
#print axioms Approx.Frame.exact_degree
#check Approx.Frame.second_ne
#print axioms Approx.Frame.second_ne
#check Projection.project
#print axioms Projection.project
#check Projection.descend_relation
#print axioms Projection.descend_relation
#check Homogeneous.choose_cut
#print axioms Homogeneous.choose_cut
#check Homogeneous.sharp_order
#print axioms Homogeneous.sharp_order
#check Homogeneous.sharp_order_scalar
#print axioms Homogeneous.sharp_order_scalar

-- GeneralFloors.lean
#check powers_ne
#print powers_ne
#print axioms powers_ne

#check powers_eval
#print powers_eval
#print axioms powers_eval

#check powers_independent
#print powers_independent
#print axioms powers_independent

-- RationalFrame.lean
#print Approx.Rational.Coeff

#print Approx.Rational.split

#print Approx.Rational.up

#check Approx.Rational.split_up
#print Approx.Rational.split_up
#print axioms Approx.Rational.split_up

#check Approx.Rational.up_X
#print Approx.Rational.up_X
#print axioms Approx.Rational.up_X

#print Approx.Rational.extn

#print Approx.Rational.den

#print Approx.Rational.num

#print Approx.Rational.factor

#check Approx.Rational.factor_zero
#print Approx.Rational.factor_zero
#print axioms Approx.Rational.factor_zero

#check Approx.Rational.factor_succ
#print Approx.Rational.factor_succ
#print axioms Approx.Rational.factor_succ

#check Approx.Rational.den_eq
#print Approx.Rational.den_eq
#print axioms Approx.Rational.den_eq

#check Approx.Rational.up_C
#print Approx.Rational.up_C
#print axioms Approx.Rational.up_C

#check Approx.Rational.num_eq
#print Approx.Rational.num_eq
#print axioms Approx.Rational.num_eq

#check Approx.Rational.den_info
#print Approx.Rational.den_info
#print axioms Approx.Rational.den_info

#check Approx.Rational.num_low
#print Approx.Rational.num_low
#print axioms Approx.Rational.num_low

#check Approx.Rational.normal
#print Approx.Rational.normal
#print axioms Approx.Rational.normal

#check Approx.Rational.rows
#print Approx.Rational.rows
#print axioms Approx.Rational.rows

-- RationalProjection.lean
#print Projection.Rational.Poly

#print Projection.Rational.shiftQ

#print Projection.Rational.cast

#check Projection.Rational.cast_inj
#print Projection.Rational.cast_inj
#print axioms Projection.Rational.cast_inj

#check Projection.Rational.clear_one
#print Projection.Rational.clear_one
#print axioms Projection.Rational.clear_one

#check Projection.Rational.clear_all
#print Projection.Rational.clear_all
#print axioms Projection.Rational.clear_all

#check Projection.Rational.cast_shift
#print Projection.Rational.cast_shift
#print axioms Projection.Rational.cast_shift

#check Projection.Rational.degree_le
#print Projection.Rational.degree_le
#print axioms Projection.Rational.degree_le

#check Projection.Rational.short_pair
#print Projection.Rational.short_pair
#print axioms Projection.Rational.short_pair

#check Projection.Rational.short
#print Projection.Rational.short
#print axioms Projection.Rational.short

#check Projection.Rational.power_polynomial
#print Projection.Rational.power_polynomial
#print axioms Projection.Rational.power_polynomial

#print Projection.Rational.StepsQ

#check Projection.Rational.transfer_steps
#print Projection.Rational.transfer_steps
#print axioms Projection.Rational.transfer_steps

#check Projection.Rational.clear_steps
#print Projection.Rational.clear_steps
#print axioms Projection.Rational.clear_steps

#check Projection.Rational.scaled_relation
#print Projection.Rational.scaled_relation
#print axioms Projection.Rational.scaled_relation

#check Projection.Rational.scalar_of_degree_zero
#print Projection.Rational.scalar_of_degree_zero
#print axioms Projection.Rational.scalar_of_degree_zero

#check Projection.Rational.descend
#print Projection.Rational.descend
#print axioms Projection.Rational.descend

-- CutSize.lean
#check Homogeneous.denominator_le
#print Homogeneous.denominator_le
#print axioms Homogeneous.denominator_le

#check Homogeneous.uniform_partial
#print Homogeneous.uniform_partial
#print axioms Homogeneous.uniform_partial

#check Homogeneous.half_growth
#print Homogeneous.half_growth
#print axioms Homogeneous.half_growth

-- Subtuple.lean
#print Homogeneous.dot

#check Homogeneous.relation_of_basis
#print Homogeneous.relation_of_basis
#print axioms Homogeneous.relation_of_basis

#print Homogeneous.coordinates

#print Homogeneous.cutWord

#check Homogeneous.cut_earlier
#print Homogeneous.cut_earlier
#print axioms Homogeneous.cut_earlier

#check Homogeneous.cut_later
#print Homogeneous.cut_later
#print axioms Homogeneous.cut_later

#check Homogeneous.cut_bounded
#print Homogeneous.cut_bounded
#print axioms Homogeneous.cut_bounded

#check Homogeneous.select_subtuples
#print Homogeneous.select_subtuples
#print axioms Homogeneous.select_subtuples

-- CutField.lean
#check Homogeneous.fraction_of_closure
#print Homogeneous.fraction_of_closure
#print axioms Homogeneous.fraction_of_closure

#check Homogeneous.independent_closure
#print Homogeneous.independent_closure
#print axioms Homogeneous.independent_closure

#print Homogeneous.columns

#print Homogeneous.Decided

#check Homogeneous.finite_row
#print Homogeneous.finite_row
#print axioms Homogeneous.finite_row

#check Homogeneous.subtuple_on_selected
#print Homogeneous.subtuple_on_selected
#print axioms Homogeneous.subtuple_on_selected

#print Homogeneous.cutField

#print Homogeneous.cutEval

#check Homogeneous.cut_generator
#print Homogeneous.cut_generator
#print axioms Homogeneous.cut_generator

#check Homogeneous.subtuple_independent
#print Homogeneous.subtuple_independent
#print axioms Homogeneous.subtuple_independent

-- CutSequence.lean
#check Homogeneous.raw_denominator
#print Homogeneous.raw_denominator
#print axioms Homogeneous.raw_denominator

#check Homogeneous.coordinates_eq
#print Homogeneous.coordinates_eq
#print axioms Homogeneous.coordinates_eq

#print Homogeneous.Tail

#print Homogeneous.Diagonal

#check Homogeneous.Diagonal.nonempty_tail
#print Homogeneous.Diagonal.nonempty_tail
#print axioms Homogeneous.Diagonal.nonempty_tail

#print Homogeneous.Diagonal.refineMap

#print Homogeneous.Diagonal.restrict

#check Homogeneous.Diagonal.injective
#print Homogeneous.Diagonal.injective
#print axioms Homogeneous.Diagonal.injective

#check Homogeneous.Diagonal.domain
#print Homogeneous.Diagonal.domain
#print axioms Homogeneous.Diagonal.domain

#check Homogeneous.Diagonal.decisions
#print Homogeneous.Diagonal.decisions
#print axioms Homogeneous.Diagonal.decisions

#check Homogeneous.independent_pullback
#print Homogeneous.independent_pullback
#print axioms Homogeneous.independent_pullback

#print Homogeneous.inField

#print Homogeneous.generators

#check Homogeneous.cut_on_subsequence
#print Homogeneous.cut_on_subsequence
#print axioms Homogeneous.cut_on_subsequence

-- CutSelection.lean
#print Homogeneous.polynomialGerm

#check Homogeneous.generator_mem
#print Homogeneous.generator_mem
#print axioms Homogeneous.generator_mem

#check Homogeneous.select_diagonal
#print Homogeneous.select_diagonal
#print axioms Homogeneous.select_diagonal

#print Homogeneous.CutIndex

#print Homogeneous.cutData

#print Homogeneous.cutRing

#check Homogeneous.select_cuts
#print Homogeneous.select_cuts
#print axioms Homogeneous.select_cuts

#check Homogeneous.window_mem
#print Homogeneous.window_mem
#print axioms Homogeneous.window_mem

#check Homogeneous.subtuple_mem
#print Homogeneous.subtuple_mem
#print axioms Homogeneous.subtuple_mem

#check Homogeneous.cut_independence
#print Homogeneous.cut_independence
#print axioms Homogeneous.cut_independence

-- PowerBounds.lean
#print GeneralWeights.localWeight

#print GeneralWeights.localPoint

#check GeneralWeights.localPoint_le
#print GeneralWeights.localPoint_le
#print axioms GeneralWeights.localPoint_le

#check GeneralWeights.local_col
#print GeneralWeights.local_col
#print axioms GeneralWeights.local_col

#check GeneralWeights.local_col_le
#print GeneralWeights.local_col_le
#print axioms GeneralWeights.local_col_le

#check GeneralWeights.controlled_floor
#print GeneralWeights.controlled_floor
#print axioms GeneralWeights.controlled_floor

#print GeneralWeights.term

#check GeneralWeights.term_add
#print GeneralWeights.term_add
#print axioms GeneralWeights.term_add

#print GeneralWeights.Leading

#check GeneralWeights.exists_leading
#print GeneralWeights.exists_leading
#print axioms GeneralWeights.exists_leading

#check GeneralWeights.data_control
#print GeneralWeights.data_control
#print axioms GeneralWeights.data_control

#check GeneralWeights.unit_weight
#print GeneralWeights.unit_weight
#print axioms GeneralWeights.unit_weight

#print GeneralWeights.rowDegree

#check GeneralWeights.degree_witness
#print GeneralWeights.degree_witness
#print axioms GeneralWeights.degree_witness

#print GeneralWeights.errDegree

#print GeneralWeights.price

#check GeneralWeights.pivot_price
#print GeneralWeights.pivot_price
#print axioms GeneralWeights.pivot_price

#print GeneralWeights.localCost

#check GeneralWeights.data_slope
#print GeneralWeights.data_slope
#print axioms GeneralWeights.data_slope

#check GeneralWeights.cost_bases
#print GeneralWeights.cost_bases
#print axioms GeneralWeights.cost_bases

#check GeneralWeights.sum_cost
#print GeneralWeights.sum_cost
#print axioms GeneralWeights.sum_cost

#check GeneralWeights.exchange
#print GeneralWeights.exchange
#print axioms GeneralWeights.exchange

#check GeneralWeights.degree_bound
#print GeneralWeights.degree_bound
#print axioms GeneralWeights.degree_bound

-- PowerEstimates.lean
#print GeneralWeights.GrowthOn

#check GeneralWeights.GrowthOn.slope
#print GeneralWeights.GrowthOn.slope
#print axioms GeneralWeights.GrowthOn.slope

#check GeneralWeights.select_rows
#print GeneralWeights.select_rows
#print axioms GeneralWeights.select_rows

#check GeneralWeights.principal_degree
#print GeneralWeights.principal_degree
#print axioms GeneralWeights.principal_degree

#check GeneralWeights.graph_degree
#print GeneralWeights.graph_degree
#print axioms GeneralWeights.graph_degree

-- PowerGraph.lean
#print GeneralWeights.value

#check GeneralWeights.clears_poly
#print GeneralWeights.clears_poly
#print axioms GeneralWeights.clears_poly

#print GeneralWeights.factor

#check GeneralWeights.clears_value
#print GeneralWeights.clears_value
#print axioms GeneralWeights.clears_value

#check GeneralWeights.factor_ne
#print GeneralWeights.factor_ne
#print axioms GeneralWeights.factor_ne

#check GeneralWeights.factor_slope
#print GeneralWeights.factor_slope
#print axioms GeneralWeights.factor_slope

#print GeneralWeights.graph

#print GeneralWeights.equation

#check GeneralWeights.graph_relation
#print GeneralWeights.graph_relation
#print axioms GeneralWeights.graph_relation

#check GeneralWeights.graph_bounds
#print GeneralWeights.graph_bounds
#print axioms GeneralWeights.graph_bounds

#print GeneralWeights.graphPivot

#check GeneralWeights.graph_pivots
#print GeneralWeights.graph_pivots
#print axioms GeneralWeights.graph_pivots

#check GeneralWeights.independent_weight
#print GeneralWeights.independent_weight
#print axioms GeneralWeights.independent_weight

-- PowerGrowth.lean
#check GeneralWeights.polynomial_growth
#print GeneralWeights.polynomial_growth
#print axioms GeneralWeights.polynomial_growth

-- PowerRows.lean
#print GeneralWeights.powerColumns

#print GeneralWeights.entries

#print GeneralWeights.evaluate

#check GeneralWeights.eval_eq
#print GeneralWeights.eval_eq
#print axioms GeneralWeights.eval_eq

#check GeneralWeights.eval_mem
#print GeneralWeights.eval_mem
#print axioms GeneralWeights.eval_mem

#print GeneralWeights.rowSequence

#check GeneralWeights.row_eval
#print GeneralWeights.row_eval
#print axioms GeneralWeights.row_eval

#check GeneralWeights.recurring
#print GeneralWeights.recurring
#print axioms GeneralWeights.recurring

#check GeneralWeights.finite_zeros
#print GeneralWeights.finite_zeros
#print axioms GeneralWeights.finite_zeros

-- PowerWindows.lean
#print GeneralWeights.Powers

#print GeneralWeights.orders

#check GeneralWeights.orders_pos
#print GeneralWeights.orders_pos
#print axioms GeneralWeights.orders_pos

#print GeneralWeights.Poly

#print GeneralWeights.floorAtPower

#print GeneralWeights.sample

#print GeneralWeights.combine

#print GeneralWeights.substituteErrors

#print GeneralWeights.relationDegree

#print GeneralWeights.PrincipalOn

#print GeneralWeights.Nonvanishing

#print GeneralWeights.Vars

#print GeneralWeights.Exp

#print GeneralWeights.Key

#print GeneralWeights.key

#check GeneralWeights.key_injective
#print GeneralWeights.key_injective
#print axioms GeneralWeights.key_injective

#check GeneralWeights.key_add
#print GeneralWeights.key_add
#print axioms GeneralWeights.key_add

#print GeneralWeights.Leads

#check GeneralWeights.exists_leads
#print GeneralWeights.exists_leads
#print axioms GeneralWeights.exists_leads

#check GeneralWeights.Leads.max
#print GeneralWeights.Leads.max
#print axioms GeneralWeights.Leads.max

#check GeneralWeights.Leads.strict
#print GeneralWeights.Leads.strict
#print axioms GeneralWeights.Leads.strict

#check GeneralWeights.Leads.add_mem
#print GeneralWeights.Leads.add_mem
#print axioms GeneralWeights.Leads.add_mem

#print GeneralWeights.wt

#check GeneralWeights.wt_add
#print GeneralWeights.wt_add
#print axioms GeneralWeights.wt_add

#print GeneralWeights.window

#check GeneralWeights.window_card
#print GeneralWeights.window_card
#print axioms GeneralWeights.window_card

#check GeneralWeights.mem_window
#print GeneralWeights.mem_window
#print axioms GeneralWeights.mem_window

#print GeneralWeights.Fits

#check GeneralWeights.fits_relationDegree
#print GeneralWeights.fits_relationDegree
#print axioms GeneralWeights.fits_relationDegree

#check GeneralWeights.multiplier_fits
#print GeneralWeights.multiplier_fits
#print axioms GeneralWeights.multiplier_fits

#print GeneralWeights.shift

#check GeneralWeights.shift_X
#print GeneralWeights.shift_X
#print axioms GeneralWeights.shift_X

#check GeneralWeights.shift_C
#print GeneralWeights.shift_C
#print axioms GeneralWeights.shift_C

#check GeneralWeights.shift_zero
#print GeneralWeights.shift_zero
#print axioms GeneralWeights.shift_zero

#check GeneralWeights.shift_one
#print GeneralWeights.shift_one
#print axioms GeneralWeights.shift_one

#check GeneralWeights.shift_add
#print GeneralWeights.shift_add
#print axioms GeneralWeights.shift_add

#check GeneralWeights.shift_cancel
#print GeneralWeights.shift_cancel
#print axioms GeneralWeights.shift_cancel

#check GeneralWeights.shift_injective
#print GeneralWeights.shift_injective
#print axioms GeneralWeights.shift_injective

#check GeneralWeights.Fits.mono
#print GeneralWeights.Fits.mono
#print axioms GeneralWeights.Fits.mono

#check GeneralWeights.Fits.add
#print GeneralWeights.Fits.add
#print axioms GeneralWeights.Fits.add

#check GeneralWeights.Fits.mul
#print GeneralWeights.Fits.mul
#print axioms GeneralWeights.Fits.mul

#check GeneralWeights.fits_monomial
#print GeneralWeights.fits_monomial
#print axioms GeneralWeights.fits_monomial

#check GeneralWeights.fits_C
#print GeneralWeights.fits_C
#print axioms GeneralWeights.fits_C

#check GeneralWeights.fits_one
#print GeneralWeights.fits_one
#print axioms GeneralWeights.fits_one

#check GeneralWeights.Fits.pow
#print GeneralWeights.Fits.pow
#print axioms GeneralWeights.Fits.pow

#check GeneralWeights.fits_prod
#print GeneralWeights.fits_prod
#print axioms GeneralWeights.fits_prod

#check GeneralWeights.fits_sum
#print GeneralWeights.fits_sum
#print axioms GeneralWeights.fits_sum

#print GeneralWeights.varWeight

#check GeneralWeights.fits_X
#print GeneralWeights.fits_X
#print axioms GeneralWeights.fits_X

#check GeneralWeights.fits_shift_X
#print GeneralWeights.fits_shift_X
#print axioms GeneralWeights.fits_shift_X

#check GeneralWeights.fits_shift_monomial
#print GeneralWeights.fits_shift_monomial
#print axioms GeneralWeights.fits_shift_monomial

#check GeneralWeights.Fits.shifted
#print GeneralWeights.Fits.shifted
#print axioms GeneralWeights.Fits.shifted

#check GeneralWeights.as_window_sum
#print GeneralWeights.as_window_sum
#print axioms GeneralWeights.as_window_sum

#print GeneralWeights.Label

#print GeneralWeights.rows

#check GeneralWeights.mem_rows
#print GeneralWeights.mem_rows
#print axioms GeneralWeights.mem_rows

#print GeneralWeights.col

#print GeneralWeights.data

#check GeneralWeights.data_eq
#print GeneralWeights.data_eq
#print axioms GeneralWeights.data_eq

#check GeneralWeights.columns_data_eq
#print GeneralWeights.columns_data_eq
#print axioms GeneralWeights.columns_data_eq

#check GeneralWeights.columns_data_zero
#print GeneralWeights.columns_data_zero
#print axioms GeneralWeights.columns_data_zero

#print GeneralWeights.row

#check GeneralWeights.row_eq
#print GeneralWeights.row_eq
#print axioms GeneralWeights.row_eq

#check GeneralWeights.rows_eq
#print GeneralWeights.rows_eq
#print axioms GeneralWeights.rows_eq

#check GeneralWeights.span_data_le
#print GeneralWeights.span_data_le
#print axioms GeneralWeights.span_data_le

#check GeneralWeights.span_data_eq
#print GeneralWeights.span_data_eq
#print axioms GeneralWeights.span_data_eq

#print GeneralWeights.ofCoeffs

#check GeneralWeights.coeff_ofCoeffs
#print GeneralWeights.coeff_ofCoeffs
#print axioms GeneralWeights.coeff_ofCoeffs

#check GeneralWeights.fits_ofCoeffs
#print GeneralWeights.fits_ofCoeffs
#print axioms GeneralWeights.fits_ofCoeffs

#check GeneralWeights.independent_of_zeros
#print GeneralWeights.independent_of_zeros
#print axioms GeneralWeights.independent_of_zeros

#print GeneralWeights.pivot

#print GeneralWeights.deleted

#print GeneralWeights.kept

#check GeneralWeights.deleted_subset
#print GeneralWeights.deleted_subset
#print axioms GeneralWeights.deleted_subset

#check GeneralWeights.independent_kept
#print GeneralWeights.independent_kept
#print axioms GeneralWeights.independent_kept

#check GeneralWeights.shifted_relation_zero
#print GeneralWeights.shifted_relation_zero
#print axioms GeneralWeights.shifted_relation_zero

#check GeneralWeights.spans_kept
#print GeneralWeights.spans_kept
#print axioms GeneralWeights.spans_kept

#check GeneralWeights.extracted_kept
#print GeneralWeights.extracted_kept
#print axioms GeneralWeights.extracted_kept
