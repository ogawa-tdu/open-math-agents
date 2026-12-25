import HRXAudit
import HSPMain

open OMA.HodgeKodaira OMA.HodgeKodaira.Pairing
#check precise_atlas
#check inverse_cut
#check capture_threshold
#check lift_test
#check embed_change
#check db_change
#check smooth_pairing
#check comparison_atlas
#check smooth_pairing_all
#check rhs_localization
#check kodaira_global_generation
#print OMA.HodgeKodaira.Generated
#print OMA.HodgeKodaira.Section
#print OMA.HodgeKodaira.HolLine
#print OMA.HodgeKodaira.LocalEnergy.Coefficients.SmoothPairing
#print axioms OMA.HodgeKodaira.Pairing.Chart
#print axioms OMA.HodgeKodaira.Pairing.domain
#print axioms OMA.HodgeKodaira.Pairing.coord
#print axioms OMA.HodgeKodaira.Pairing.jac
#print axioms OMA.HodgeKodaira.Pairing.back
#print axioms OMA.HodgeKodaira.Pairing.ratio
#print axioms OMA.HodgeKodaira.Pairing.gram
#print axioms OMA.HodgeKodaira.Pairing.vol
#print axioms OMA.HodgeKodaira.Pairing.embed_change
#print axioms OMA.HodgeKodaira.Pairing.db_change
#print axioms OMA.HodgeKodaira.Pairing.open_overlap
#print axioms OMA.HodgeKodaira.Pairing.transport_mem
#print axioms OMA.HodgeKodaira.Pairing.coord_differentiable
#print axioms OMA.HodgeKodaira.Pairing.transport_inj
#print axioms OMA.HodgeKodaira.Pairing.active_in_W
#print axioms OMA.HodgeKodaira.Pairing.back_tangent
#print axioms OMA.HodgeKodaira.Pairing.scalarTerm
#print axioms OMA.HodgeKodaira.Pairing.dbTerm
#print axioms OMA.HodgeKodaira.Pairing.transDb
#print axioms OMA.HodgeKodaira.Pairing.pullDb
#print axioms OMA.HodgeKodaira.Pairing.frame_cancel
#print axioms OMA.HodgeKodaira.Pairing.scalar_transfer
#print axioms OMA.HodgeKodaira.Pairing.db_transfer
#print axioms OMA.HodgeKodaira.Pairing.scalar_cont
#print axioms OMA.HodgeKodaira.Pairing.db_cont
#print axioms OMA.HodgeKodaira.Pairing.sum_gram
#print axioms OMA.HodgeKodaira.Pairing.change_component
#print axioms OMA.HodgeKodaira.Pairing.supported_cont
#print axioms OMA.HodgeKodaira.Pairing.sourceRow
#print axioms OMA.HodgeKodaira.Pairing.raisedMatrix
#print axioms OMA.HodgeKodaira.Pairing.source_props
#print axioms OMA.HodgeKodaira.Pairing.raised_props
#print axioms OMA.HodgeKodaira.Pairing.lower_action
#print axioms OMA.HodgeKodaira.Pairing.realize
#print axioms OMA.HodgeKodaira.Pairing.compare_cost
#print axioms OMA.HodgeKodaira.Pairing.area_capture
#print axioms OMA.HodgeKodaira.Pairing.capture_threshold
#print axioms OMA.HodgeKodaira.Pairing.areaCost
#print axioms OMA.HodgeKodaira.Pairing.area_nn
#print axioms OMA.HodgeKodaira.Pairing.moved_cost
#print axioms OMA.HodgeKodaira.Pairing.compact_cover
#print axioms OMA.HodgeKodaira.Pairing.choose_cutoffs
#print axioms OMA.HodgeKodaira.Pairing.region
#print axioms OMA.HodgeKodaira.Pairing.moved
#print axioms OMA.HodgeKodaira.Pairing.region_domain
#print axioms OMA.HodgeKodaira.Pairing.region_compact
#print axioms OMA.HodgeKodaira.Pairing.moved_sub
#print axioms OMA.HodgeKodaira.Pairing.moved_compact
#print axioms OMA.HodgeKodaira.Pairing.weighted_union
#print axioms OMA.HodgeKodaira.Pairing.rowCost
#print axioms OMA.HodgeKodaira.Pairing.row_bdd
#print axioms OMA.HodgeKodaira.Pairing.weightedCost
#print axioms OMA.HodgeKodaira.Pairing.weighted_int
#print axioms OMA.HodgeKodaira.Pairing.cost_nn
#print axioms OMA.HodgeKodaira.Pairing.db_real
#print axioms OMA.HodgeKodaira.Pairing.cost_shift
#print axioms OMA.HodgeKodaira.Pairing.matrix_det_smooth
#print axioms OMA.HodgeKodaira.Pairing.matrix_inverse_smooth
#print axioms OMA.HodgeKodaira.Pairing.inverse_smooth
#print axioms OMA.HodgeKodaira.Pairing.inverse_cut
#print axioms OMA.HodgeKodaira.Pairing.inverse_small
#print axioms OMA.HodgeKodaira.Pairing.probeFn
#print axioms OMA.HodgeKodaira.Pairing.probe_test
#print axioms OMA.HodgeKodaira.Pairing.probe_cancel
#print axioms OMA.HodgeKodaira.Pairing.probe_grad
#print axioms OMA.HodgeKodaira.Pairing.comparison_atlas
#print axioms OMA.HodgeKodaira.Pairing.smooth_pairing_all
#print axioms OMA.HodgeKodaira.Pairing.rhs_localization
#print axioms OMA.HodgeKodaira.kodaira_global_generation
#print axioms OMA.HodgeKodaira.Pairing.action
#print axioms OMA.HodgeKodaira.Pairing.Realizes
#print axioms OMA.HodgeKodaira.Pairing.row_formula
#print axioms OMA.HodgeKodaira.Pairing.forcing_formula
#print axioms OMA.HodgeKodaira.Pairing.action_cont
#print axioms OMA.HodgeKodaira.Pairing.term₀
#print axioms OMA.HodgeKodaira.Pairing.term₁
#print axioms OMA.HodgeKodaira.Pairing.term₀_int
#print axioms OMA.HodgeKodaira.Pairing.term₁_int
#print axioms OMA.HodgeKodaira.Pairing.Centered
#print axioms OMA.HodgeKodaira.Pairing.centered_at
#print axioms OMA.HodgeKodaira.Pairing.Chart.chart_decoded
#print axioms OMA.HodgeKodaira.Pairing.Chart.chart_buffered
#print axioms OMA.HodgeKodaira.Pairing.normal_atlas
#print axioms OMA.HodgeKodaira.Pairing.NearUnitary
#print axioms OMA.HodgeKodaira.Pairing.near_unitary_congruence
#print axioms OMA.HodgeKodaira.Pairing.Chart.linear
#print axioms OMA.HodgeKodaira.Pairing.Chart.left_deriv
#print axioms OMA.HodgeKodaira.Pairing.inverseRow
#print axioms OMA.HodgeKodaira.Pairing.inverseRow_frame
#print axioms OMA.HodgeKodaira.Pairing.Fine
#print axioms OMA.HodgeKodaira.Pairing.near_frame
#print axioms OMA.HodgeKodaira.Pairing.fine_at
#print axioms OMA.HodgeKodaira.Pairing.fine_atlas
#print axioms OMA.HodgeKodaira.Pairing.frameWeight
#print axioms OMA.HodgeKodaira.Pairing.jac_columns
#print axioms OMA.HodgeKodaira.Pairing.jac_frame
#print axioms OMA.HodgeKodaira.Pairing.overlap_estimate
#print axioms OMA.HodgeKodaira.Pairing.chart_estimate
#print axioms OMA.HodgeKodaira.Pairing.precise_atlas
#print axioms OMA.HodgeKodaira.Pairing.columns
#print axioms OMA.HodgeKodaira.Pairing.columns_axes
#print axioms OMA.HodgeKodaira.Pairing.Chart.apply_sum
#print axioms OMA.HodgeKodaira.Pairing.inverse_transition
#print axioms OMA.HodgeKodaira.Pairing.back_unitary
#print axioms OMA.HodgeKodaira.Pairing.valAt
#print axioms OMA.HodgeKodaira.Pairing.dbAt
#print axioms OMA.HodgeKodaira.Pairing.row
#print axioms OMA.HodgeKodaira.Pairing.forcing
#print axioms OMA.HodgeKodaira.Pairing.row_continuous
#print axioms OMA.HodgeKodaira.Pairing.forcing_continuous
#print axioms OMA.HodgeKodaira.Pairing.unpack
#print axioms OMA.HodgeKodaira.Pairing.raw_db
#print axioms OMA.HodgeKodaira.Pairing.raw_val
#print axioms OMA.HodgeKodaira.Pairing.row_eq
#print axioms OMA.HodgeKodaira.Pairing.forcing_eq
#print axioms OMA.HodgeKodaira.Pairing.row_test
#print axioms OMA.HodgeKodaira.Pairing.forcing_test
#print axioms OMA.HodgeKodaira.Pairing.coord_contDiff
#print axioms OMA.HodgeKodaira.Pairing.back_cont
#print axioms OMA.HodgeKodaira.Pairing.ratio_zero_near
#print axioms OMA.HodgeKodaira.Pairing.ratio_cont
#print axioms OMA.HodgeKodaira.Pairing.vol_cont
#print axioms OMA.HodgeKodaira.Pairing.gram_cont
#print axioms OMA.HodgeKodaira.Pairing.gramMass
#print axioms OMA.HodgeKodaira.Pairing.gram_squares
#print axioms OMA.HodgeKodaira.Pairing.gram_lower
#print axioms OMA.HodgeKodaira.Pairing.gram_pos
#print axioms OMA.HodgeKodaira.Pairing.gramMatrix
#print axioms OMA.HodgeKodaira.Pairing.gram_unit
#print axioms OMA.HodgeKodaira.Pairing.gram_det_ne
#print axioms OMA.HodgeKodaira.Pairing.coord_self_eq
#print axioms OMA.HodgeKodaira.Pairing.back_self
#print axioms OMA.HodgeKodaira.Pairing.ratio_self
#print axioms OMA.HodgeKodaira.Pairing.ratio_nn
#print axioms OMA.HodgeKodaira.Pairing.vol_pos
#print axioms OMA.HodgeKodaira.Pairing.coord_nonsing
#print axioms OMA.HodgeKodaira.Pairing.jac_smooth
#print axioms OMA.HodgeKodaira.Pairing.ratio_smooth
#print axioms OMA.HodgeKodaira.Pairing.back_smooth
#print axioms OMA.HodgeKodaira.Pairing.vol_smooth
#print axioms OMA.HodgeKodaira.Pairing.gram_smooth
#print axioms OMA.HodgeKodaira.Pairing.weak_test
#print axioms OMA.HodgeKodaira.Pairing.divTerm
#print axioms OMA.HodgeKodaira.Pairing.divTerm_int
#print axioms OMA.HodgeKodaira.Pairing.divTerm_test
#print axioms OMA.HodgeKodaira.Pairing.residual_test
#print axioms OMA.HodgeKodaira.Pairing.combine
#print axioms OMA.HodgeKodaira.Pairing.smooth_pairing
#print axioms OMA.HodgeKodaira.Pairing.smooth_pairing_twist
#print axioms OMA.HodgeKodaira.Pairing.lift_test
