import BrepBench.boolean.boss_on_a_lobe_of_the_same_radius
import BrepBench.boolean.box_minus_through_cylinder
import BrepBench.boolean.boxes_common
import BrepBench.boolean.boxes_cut
import BrepBench.boolean.boxes_sharing_a_face
import BrepBench.boolean.boxes_sharing_part_of_a_face
import BrepBench.boolean.boxes_union
import BrepBench.boolean.chain_of_three_balls
import BrepBench.boolean.chain_of_three_balls_halved
import BrepBench.boolean.countersink_undercutting_a_counterbore
import BrepBench.boolean.cross_drilled_cube
import BrepBench.boolean.diamond_plug_square_bore
import BrepBench.boolean.drilled_plate
import BrepBench.boolean.elbow_tighter_than_its_tube
import BrepBench.boolean.golf_ball
import BrepBench.boolean.half_cylinder_boss_tangent
import BrepBench.boolean.half_torus
import BrepBench.boolean.hemisphere
import BrepBench.boolean.indexed_pattern
import BrepBench.boolean.lever_bored_again_flush
import BrepBench.boolean.linked_tori
import BrepBench.boolean.napkin_ring
import BrepBench.boolean.nested_shells
import BrepBench.boolean.offset_hole_sphere
import BrepBench.boolean.pin_fin_heat_sink
import BrepBench.boolean.plate_cross_drilled_through_its_holes
import BrepBench.boolean.reuleaux_tetrahedron
import BrepBench.boolean.ring_of_balls
import BrepBench.boolean.skew_cylinders_united
import BrepBench.boolean.slotted_panel
import BrepBench.boolean.sphere_lens
import BrepBench.boolean.sphere_pocket
import BrepBench.boolean.spheres_union
import BrepBench.boolean.steinmetz_common
import BrepBench.boolean.steinmetz_union
import BrepBench.boolean.stepped_shaft
import BrepBench.boolean.tori_common
import BrepBench.boolean.tube
import BrepBench.boolean.tube_flush_ends
import BrepBench.boolean.unequal_lens_aslant
import BrepBench.chamfer.ball_in_conical_seat_distance_1_angle_45
import BrepBench.chamfer.ball_in_conical_seat_distance_2_angle_30
import BrepBench.chamfer.ball_in_conical_seat_distance_3_angle_15
import BrepBench.chamfer.ball_on_plate_rim_distance_1_angle_50
import BrepBench.chamfer.ball_on_plate_rim_distance_2_angle_40
import BrepBench.chamfer.ball_on_plate_rim_distance_2_angle_45
import BrepBench.chamfer.ball_on_post_two_distances
import BrepBench.chamfer.ball_segment_rim_chamfered_to_its_center
import BrepBench.chamfer.ball_segment_rim_two_distances
import BrepBench.chamfer.block_ridge
import BrepBench.chamfer.bored_ball_rim_chamfered_through_its_bore
import BrepBench.chamfer.bored_ball_rim_two_distances
import BrepBench.chamfer.box_top_asymmetric
import BrepBench.chamfer.capped_frustum_rim_distance_1_angle_45
import BrepBench.chamfer.capped_frustum_rim_distance_1_angle_60
import BrepBench.chamfer.capped_frustum_rim_distance_2_angle_45
import BrepBench.chamfer.cube_all_edges
import BrepBench.chamfer.cube_all_edges_mitered
import BrepBench.chamfer.cylinder_rim_to_point
import BrepBench.chamfer.edge_chamfer_across_a_bore
import BrepBench.chamfer.elliptic_cylinder_rim
import BrepBench.chamfer.elliptic_hole_rim
import BrepBench.chamfer.half_round_groove_knife_edges
import BrepBench.chamfer.hemisphere_rim_chamfered_to_its_center
import BrepBench.chamfer.hemisphere_rim_distance_1_angle_45
import BrepBench.chamfer.hemisphere_rim_distance_2_angle_45
import BrepBench.chamfer.hemisphere_rim_two_distances
import BrepBench.chamfer.hole_through_post_at_plate_edge
import BrepBench.chamfer.l_block_inside_consumed
import BrepBench.chamfer.lens_rim_two_distances
import BrepBench.chamfer.narrow_sector_rim_distance_2_angle_45
import BrepBench.chamfer.octahedron_all_edges
import BrepBench.chamfer.octahedron_all_edges_mitered
import BrepBench.chamfer.rounded_l_plate_top_rim
import BrepBench.chamfer.sector_rim_distance_angle
import BrepBench.chamfer.spherical_sector_rim_distance_1_angle_45
import BrepBench.chamfer.spherical_sector_rim_distance_2_angle_60
import BrepBench.chamfer.spherical_sector_rim_distance_3_angle_30
import BrepBench.chamfer.spherical_sector_rim_two_distances
import BrepBench.chamfer.variable_distance_edge
import BrepBench.chamfer.wide_sector_rim_distance_1_angle_45
import BrepBench.chamfer.wide_sector_rim_distance_2_angle_30
import BrepBench.chamfer.wide_sector_rim_distance_3_angle_20
import BrepBench.cnc.bull_nose_profile
import BrepBench.cnc.flat_end_mill_profile
import BrepBench.cnc.pocket_with_an_island
import BrepBench.draft.boss_on_plate
import BrepBench.draft.box_about_its_middle
import BrepBench.draft.box_cross_drilled
import BrepBench.draft.box_four_sides
import BrepBench.draft.box_one_side
import BrepBench.draft.box_outward
import BrepBench.draft.box_top_drafted_away
import BrepBench.draft.cylinder_parted_both_ways
import BrepBench.draft.hole_tapered
import BrepBench.draft.l_block_sides
import BrepBench.draft.l_block_sides_drafted_until_its_arms_close
import BrepBench.draft.pocket_walls
import BrepBench.draft.rounded_box_sides
import BrepBench.draft.rounded_pocket_walls
import BrepBench.draft.t_block_sides_drafted_until_its_bar_and_stem_close
import BrepBench.edit.ball_flat_deleted
import BrepBench.edit.ball_on_plate_root_bevel_deleted
import BrepBench.edit.ball_on_plate_root_round_deleted
import BrepBench.edit.blind_bore_floor_bevel_deleted
import BrepBench.edit.blind_bore_floor_round_deleted
import BrepBench.edit.block_bevel_deleted
import BrepBench.edit.block_edge_round_deleted
import BrepBench.edit.block_end_moved_into_its_hole
import BrepBench.edit.block_top_moved_up
import BrepBench.edit.block_two_rounds_deleted
import BrepBench.edit.boss_deleted
import BrepBench.edit.boss_root_round_deleted
import BrepBench.edit.box_every_round_deleted
import BrepBench.edit.countersink_deleted
import BrepBench.edit.cube_corner_rounds_deleted
import BrepBench.edit.cylinder_both_rims_rounds_deleted
import BrepBench.edit.cylinder_rim_bevel_deleted
import BrepBench.edit.cylinder_rim_round_deleted
import BrepBench.edit.domed_post_cap_turned_rounds_deleted
import BrepBench.edit.domed_post_round_deleted
import BrepBench.edit.double_frustum_ridge_round_deleted
import BrepBench.edit.double_frustum_turned_rounds_deleted
import BrepBench.edit.flat_cone_foot_round_deleted
import BrepBench.edit.frustum_flat_deleted
import BrepBench.edit.frustum_rim_bevel_deleted
import BrepBench.edit.frustum_rim_round_deleted
import BrepBench.edit.frustum_ring_groove_deleted
import BrepBench.edit.half_torus_both_rims_rounds_deleted
import BrepBench.edit.half_torus_flat_moved_down
import BrepBench.edit.half_torus_outer_rim_round_deleted
import BrepBench.edit.hemisphere_rim_round_deleted
import BrepBench.edit.hole_both_rim_rounds_deleted
import BrepBench.edit.hole_deleted
import BrepBench.edit.hole_rim_round_deleted
import BrepBench.edit.hole_widened
import BrepBench.edit.holes_widened_until_merged
import BrepBench.edit.hub_keyway_deleted
import BrepBench.edit.l_block_inside_round_deleted
import BrepBench.edit.l_block_riser_moved
import BrepBench.edit.l_block_step_deleted
import BrepBench.edit.open_slot_deleted
import BrepBench.edit.rounded_block_top_moved_up
import BrepBench.edit.rounded_box_top_rim_chain_deleted
import BrepBench.edit.rounded_frustum_rounds_deleted
import BrepBench.edit.rounded_frustum_top_round_deleted
import BrepBench.edit.shaft_flat_deleted
import BrepBench.edit.shaft_open_keyway_deleted
import BrepBench.edit.shaft_ring_groove_deleted
import BrepBench.edit.shaft_round_groove_deleted
import BrepBench.edit.shaft_two_flats_deleted
import BrepBench.edit.shaft_v_groove_deleted
import BrepBench.edit.side_notch_deleted
import BrepBench.edit.tube_bore_ring_groove_deleted
import BrepBench.edit.turned_post_cone_turned_rounds_deleted
import BrepBench.edit.turned_post_round_deleted
import BrepBench.feature.hole_through_the_upper_arm
import BrepBench.feature.pad_down_to_cylinder
import BrepBench.feature.post_up_to_dome
import BrepBench.feature.rib_revolved_to_a_stop
import BrepBench.fill.coons_patch_of_four_lines
import BrepBench.fillet.ball_and_post
import BrepBench.fillet.boss_s_curve
import BrepBench.fillet.box_all_edges
import BrepBench.fillet.box_one_edge
import BrepBench.fillet.conic_edge
import BrepBench.fillet.cylinder_rim
import BrepBench.fillet.cylinder_rim_to_dome
import BrepBench.fillet.edge_round_across_a_square_hole
import BrepBench.fillet.elliptic_boss_root
import BrepBench.fillet.elliptic_cylinder_rim
import BrepBench.fillet.elliptic_hole_rim
import BrepBench.fillet.elliptic_section_cylinder_rim
import BrepBench.fillet.eye_across_a_bar
import BrepBench.fillet.frame_rim_lobe_into_reverse_arc
import BrepBench.fillet.half_cylinder_every_edge_rounded
import BrepBench.fillet.half_round_groove_knife_edges
import BrepBench.fillet.hole_waist
import BrepBench.fillet.knife_edge
import BrepBench.fillet.l_block_end_mixed_corner
import BrepBench.fillet.l_block_inside_consumed
import BrepBench.fillet.l_pocket_floor_round_as_tight_as_its_corners
import BrepBench.fillet.l_prism_convex_edges
import BrepBench.fillet.lobed_plate_rims
import BrepBench.fillet.nearly_flat_ridge
import BrepBench.fillet.notched_cube_inside_corner
import BrepBench.fillet.nurbs_cylinder_rim
import BrepBench.fillet.octahedron_all_edges
import BrepBench.fillet.parabolic_cylinder_rim
import BrepBench.fillet.plate_full_round
import BrepBench.fillet.plate_rim_over_a_blended_lug
import BrepBench.fillet.pocket_floor_round_as_tight_as_its_corners
import BrepBench.fillet.rectangular_pyramid_all_edges
import BrepBench.fillet.rib_end_rounded_a_hair_under_half_its_width
import BrepBench.fillet.round_swallowing_a_tiny_face
import BrepBench.fillet.rounded_block_top_rim
import BrepBench.fillet.slab_half_round
import BrepBench.fillet.sliver_strip
import BrepBench.fillet.square_boss_root_mixed_corners
import BrepBench.fillet.variable_radius_concave_edge
import BrepBench.fillet.variable_radius_edge
import BrepBench.fillet.variable_radius_obtuse_edge
import BrepBench.fillet.variable_radius_to_a_point
import BrepBench.geometry.ellipsoid
import BrepBench.geometry.ellipsoid_half
import BrepBench.geometry.elliptic_cylinder
import BrepBench.geometry.elliptic_hole
import BrepBench.geometry.horn_torus
import BrepBench.geometry.hyperboloid
import BrepBench.geometry.hyperboloid_of_two_sheets
import BrepBench.geometry.hyperboloid_ruled
import BrepBench.geometry.lemon
import BrepBench.geometry.nurbs_cone
import BrepBench.geometry.nurbs_sphere
import BrepBench.geometry.oblate_spheroid
import BrepBench.geometry.paraboloid
import BrepBench.geometry.periodic_bspline_prism
import BrepBench.geometry.periodic_bspline_ring
import BrepBench.geometry.saddle_drum
import BrepBench.geometry.saddle_drum_bored
import BrepBench.geometry.spindle_torus
import BrepBench.geometry.torus_nearly_horn
import BrepBench.loft.square_spire_on_four_guides
import BrepBench.loft.square_to_octagon
import BrepBench.loft.square_to_round
import BrepBench.loft.square_to_round_three_times_larger
import BrepBench.nurbs.drum_in_a_nurbs_sleeve
import BrepBench.nurbs.flat_bspline_slabs_united
import BrepBench.nurbs.folded_patch_notched_at_its_rim
import BrepBench.nurbs.groin_vault
import BrepBench.nurbs.lens_of_two_nurbs_balls
import BrepBench.nurbs.vault_tangent_plane
import BrepBench.offset.ball_tipped_cone_shrunk_past_its_tip
import BrepBench.offset.ball_tipped_cone_shrunk_twice_its_tip
import BrepBench.offset.barrel_shrunk
import BrepBench.offset.blind_bored_block_grown
import BrepBench.offset.blind_bored_block_grown_past_its_bore
import BrepBench.offset.box_grown
import BrepBench.offset.box_shrunk
import BrepBench.offset.box_with_a_spheroidal_cavity_grown
import BrepBench.offset.box_with_a_spheroidal_cavity_shrunk
import BrepBench.offset.cone_grown
import BrepBench.offset.cylinder_cut_at_thirty_degrees_grown
import BrepBench.offset.cylinder_grown
import BrepBench.offset.drilled_plate_grown
import BrepBench.offset.drilled_plate_grown_by_its_hole
import BrepBench.offset.drilled_plate_grown_past_its_hole
import BrepBench.offset.dumbbell_split
import BrepBench.offset.elliptic_cylinder_grown
import BrepBench.offset.elliptic_cylinder_shrunk
import BrepBench.offset.filleted_ball_on_plate_grown_past_its_fillet
import BrepBench.offset.filleted_ball_on_plate_grown_twice_its_fillet
import BrepBench.offset.filleted_blind_bore_grown_past_its_fillet
import BrepBench.offset.filleted_cone_boss_grown_by_its_fillet
import BrepBench.offset.filleted_cone_boss_grown_past_its_fillet
import BrepBench.offset.filleted_cone_boss_grown_twice_its_fillet
import BrepBench.offset.filleted_post_grown_past_its_fillet
import BrepBench.offset.flanged_drum_shrunk
import BrepBench.offset.flat_elliptic_cylinder_grown
import BrepBench.offset.frustum_top_rounded_shrunk_past_its_round
import BrepBench.offset.grooved_drum_grown
import BrepBench.offset.l_block_grown
import BrepBench.offset.l_block_grown_sharp
import BrepBench.offset.l_block_rounded_inside_grown_past_its_round
import BrepBench.offset.l_block_shrunk
import BrepBench.offset.napkin_ring_grown
import BrepBench.offset.nurbs_ball_grown
import BrepBench.offset.oblate_spheroid_grown
import BrepBench.offset.plate_with_a_square_hole_grown
import BrepBench.offset.plus_shaped_plate_grown
import BrepBench.offset.plus_shaped_plate_shrunk
import BrepBench.offset.pocketed_block_grown_past_its_corners
import BrepBench.offset.recessed_plate_grown_past_its_recess
import BrepBench.offset.rounded_frustum_shrunk_past_its_rounds
import BrepBench.offset.rounded_frustum_shrunk_to_a_stub
import BrepBench.offset.rounded_hemisphere_shrunk_past_its_round
import BrepBench.offset.rounded_puck_shrunk_by_its_rounds
import BrepBench.offset.rounded_puck_shrunk_past_its_rounds
import BrepBench.offset.slant_cut_cylinder_grown
import BrepBench.offset.slant_cut_cylinder_grown_by_a_half
import BrepBench.offset.slant_cut_cylinder_grown_by_four
import BrepBench.offset.slant_cut_cylinder_grown_by_one_and_a_half
import BrepBench.offset.slant_cut_cylinder_grown_by_two
import BrepBench.offset.slant_cut_cylinder_grown_past_its_ellipse_curvature
import BrepBench.offset.square_pocketed_block_grown
import BrepBench.offset.tetrahedron_grown
import BrepBench.offset.torus_grown_past_its_hole
import BrepBench.offset.torus_grown_to_its_hole
import BrepBench.offset.torus_shrunk
import BrepBench.offset.turned_post_shrunk_past_its_round
import BrepBench.offset.turned_post_shrunk_twice_past_its_round
import BrepBench.offset.u_shaped_plate_grown
import BrepBench.offset.wide_hole_plate_grown_by_its_hole
import BrepBench.offset.windowed_plate_grown_past_its_corners
import BrepBench.parts.clevis
import BrepBench.parts.enclosure_with_corner_posts
import BrepBench.parts.flange
import BrepBench.parts.pin_lug
import BrepBench.parts.pocketed_tray
import BrepBench.parts.shelf_bracket
import BrepBench.parts.star_handle
import BrepBench.parts.turned_shaft
import BrepBench.parts.v_belt_pulley
import BrepBench.primitives.box
import BrepBench.primitives.cone_frustum
import BrepBench.primitives.cylinder
import BrepBench.primitives.extruded_l
import BrepBench.primitives.revolved_sector
import BrepBench.primitives.revolved_washer
import BrepBench.primitives.sphere
import BrepBench.primitives.torus
import BrepBench.scale.balls_united_a_million_from_the_origin
import BrepBench.scale.balls_united_tens_of_metres_across
import BrepBench.scale.cylinders_crossed_a_million_from_the_origin
import BrepBench.scale.drilled_plate_grown_by_its_hole_ten_times_larger
import BrepBench.scale.micro_cylinder_rim_rounded_unequally
import BrepBench.scale.micron_balls_united
import BrepBench.scale.micron_cylinders_crossed
import BrepBench.scale.villarceau_half_torus_ten_thousand_times_larger
import BrepBench.scale.viviani_common_a_thousand_times_larger
import BrepBench.scale.viviani_cut_a_thousand_times_larger
import BrepBench.scale.viviani_union_a_thousand_times_larger
import BrepBench.shell.ball_tipped_cone_hollowed_past_its_tip
import BrepBench.shell.ball_tipped_cone_shelled_open_past_its_tip
import BrepBench.shell.bored_frustum_sealed_below_its_opening
import BrepBench.shell.bored_frustum_sealed_below_its_opening_at_three_point_one_times_the_size
import BrepBench.shell.box_five_faces_open
import BrepBench.shell.box_hairline_cavity
import BrepBench.shell.box_hollowed
import BrepBench.shell.box_open_top
import BrepBench.shell.box_open_top_and_bottom
import BrepBench.shell.box_open_top_and_front
import BrepBench.shell.box_open_top_outward
import BrepBench.shell.box_open_top_outward_sharp
import BrepBench.shell.box_paper_thin
import BrepBench.shell.box_walls_meeting
import BrepBench.shell.capsule_open_at_its_dome
import BrepBench.shell.capsule_open_base
import BrepBench.shell.cone_open_base
import BrepBench.shell.cylinder_open_top
import BrepBench.shell.cylinder_side_open
import BrepBench.shell.drilled_block_open_at_its_bore
import BrepBench.shell.drilled_block_open_top
import BrepBench.shell.dumbbell_neck_filled
import BrepBench.shell.frustum_bottom_rounded_shelled_open_past_its_round
import BrepBench.shell.frustum_open_at_both_ends_closing_below_its_top
import BrepBench.shell.frustum_sealed_below_its_opening
import BrepBench.shell.frustum_too_thick_to_hollow
import BrepBench.shell.half_torus_open_ends
import BrepBench.shell.hemisphere_open
import BrepBench.shell.hemisphere_shelled_outward_open_at_its_dome
import BrepBench.shell.hemisphere_shelled_outward_open_at_its_dome_by_a_half
import BrepBench.shell.hemisphere_shelled_outward_open_at_its_dome_by_two
import BrepBench.shell.hole_skin_merging_wall
import BrepBench.shell.hopper_open_at_both_ends
import BrepBench.shell.l_block_open_at_its_step_outward_sharp
import BrepBench.shell.l_block_open_at_its_step_sharp
import BrepBench.shell.l_block_open_top
import BrepBench.shell.l_block_open_top_sharp
import BrepBench.shell.l_tray_with_a_rounded_floor
import BrepBench.shell.oblate_spheroid_hollowed
import BrepBench.shell.prolate_spheroid_hollowed
import BrepBench.shell.puck_bottom_rounded_shelled_open_past_its_round
import BrepBench.shell.round_consumed
import BrepBench.shell.round_shrunk_to_an_edge
import BrepBench.shell.rounded_frustum_hollowed_past_its_rounds
import BrepBench.shell.rounded_hemisphere_hollowed_past_its_round
import BrepBench.shell.rounded_puck_hollowed_past_its_rounds
import BrepBench.shell.rounded_tray
import BrepBench.shell.sphere_hollowed
import BrepBench.shell.sphere_open_at_a_cap
import BrepBench.shell.sphere_opening_sealed
import BrepBench.shell.sphere_pinhole_opening
import BrepBench.shell.tall_frustum_sealed_below_its_opening
import BrepBench.shell.torus_hollowed
import BrepBench.singular.ball_cut_aslant_through_a_pole
import BrepBench.singular.ball_dimpled_a_hair_from_its_cutters_pole
import BrepBench.singular.ball_halved_through_its_poles
import BrepBench.singular.balls_meeting_through_a_pole
import BrepBench.singular.cone_cut_aslant_through_its_apex
import BrepBench.singular.cone_halved_through_its_apex
import BrepBench.singular.cylinder_hoof
import BrepBench.singular.napkin_ring_poles_near_its_rims
import BrepBench.singular.napkin_ring_poles_on_its_rims
import BrepBench.singular.saddle_drum_cut_level_through_its_saddle
import BrepBench.singular.sectors_sharing_an_apex
import BrepBench.singular.sectors_sharing_an_apex_ten_times_larger
import BrepBench.spline.rational_cap
import BrepBench.spline.rational_spheroid
import BrepBench.spline.revolved_cubic_dome
import BrepBench.sweep.circle_along_a_nearly_full_arc
import BrepBench.sweep.circle_along_arc
import BrepBench.sweep.duct_elbow
import BrepBench.sweep.hollow_reducer
import BrepBench.sweep.mitered_elbow
import BrepBench.sweep.mitered_picture_frame
import BrepBench.sweep.mitered_pipe_on_cube_edges
import BrepBench.sweep.round_cornered_pipe
import BrepBench.sweep.square_along_a_nearly_full_arc
import BrepBench.swept.ball_swung_groove
import BrepBench.swept.bar_plunged_aslant_into_plate
import BrepBench.swept.bar_swung_partway_into_ring_sector
import BrepBench.swept.bar_turned_facing_the_axis
import BrepBench.swept.box_slid_along_its_face
import BrepBench.swept.box_slid_aslant
import BrepBench.swept.bull_nose_along_line_arc_line
import BrepBench.swept.bull_nose_swung_partway_into_ring_sector
import BrepBench.swept.core_drill_pushed_aslant_through_plate
import BrepBench.swept.cube_spun_on_its_diagonal_inside_a_block
import BrepBench.swept.domed_mill_swung_partway_into_ring_sector
import BrepBench.swept.drill_pushed_through_plate
import BrepBench.swept.drill_swung_partway_into_ring_sector
import BrepBench.swept.drum_pushed_through_plate
import BrepBench.swept.drum_swung_partway_into_ring_sector
import BrepBench.swept.ellipsoid_pushed_aslant_through_plate
import BrepBench.swept.end_mill_slid_across_block
import BrepBench.swept.end_mill_turned_about_a_line_through_its_end
import BrepBench.swept.half_drum_swung_partway_into_ring_sector
import BrepBench.swept.pin_swung_through_ring_sector
import BrepBench.swept.ring_lying_flat_turned_whole
import BrepBench.swept.ring_slid_flat_past_its_hole
import BrepBench.swept.rounded_block_slid_aslant
import BrepBench.swept.square_bar_on_its_edge_swung
import BrepBench.swept.tilted_box_pushed_aslant_through_plate
import BrepBench.swept.torus_slid_through_rod
import BrepBench.swept.two_beads_slid_through_rod
import BrepBench.swept.v_bit_engraving_stopped
import BrepBench.swept.v_wheel_slid_across_block
import BrepBench.tangent.ball_in_a_paraboloid_cup
import BrepBench.tangent.ball_in_band
import BrepBench.tangent.bore_a_micron_from_the_wall
import BrepBench.tangent.boxes_a_hair_apart_united
import BrepBench.tangent.coaxial_overlap
import BrepBench.tangent.cone_hollowed_to_a_thousandth_wall
import BrepBench.tangent.cone_tip_on_a_ball_aslant
import BrepBench.tangent.cone_tip_on_face
import BrepBench.tangent.crossed_cylinders_a_hair_deep_united
import BrepBench.tangent.cube_turned_a_hair
import BrepBench.tangent.cylinder_bored_to_a_ten_thousandth_wall
import BrepBench.tangent.cylinder_bored_to_a_thirty_thousandth_wall
import BrepBench.tangent.cylinder_bored_to_a_thousandth_wall
import BrepBench.tangent.cylinder_inscribed_through_a_cube
import BrepBench.tangent.equal_cylinders_crossing_a_hair_apart
import BrepBench.tangent.grazing_cylinders
import BrepBench.tangent.hairline_slot
import BrepBench.tangent.half_balls_overlapping
import BrepBench.tangent.half_tori_overlapping
import BrepBench.tangent.ice_cream_cone
import BrepBench.tangent.inscribed_ball_common
import BrepBench.tangent.inscribed_ball_union
import BrepBench.tangent.knife_edge_dish
import BrepBench.tangent.midsphere_common
import BrepBench.tangent.paraboloid_tip_a_ten_thousandth_high
import BrepBench.tangent.paraboloid_tip_on_face
import BrepBench.tangent.pole_cap_a_ten_thousandth_high
import BrepBench.tangent.small_box_widened_a_hundredth_cut
import BrepBench.tangent.small_cone_widened_a_hundredth_cut
import BrepBench.tangent.small_cube_raised_a_hundredth_common
import BrepBench.tangent.small_cube_raised_a_hundredth_cut
import BrepBench.tangent.small_cube_raised_a_hundredth_united
import BrepBench.tangent.small_cube_turned_about_its_edge_common
import BrepBench.tangent.small_cylinder_raised_a_hundredth_common
import BrepBench.tangent.small_cylinder_raised_a_hundredth_cut
import BrepBench.tangent.small_cylinder_raised_a_hundredth_united
import BrepBench.tangent.small_cylinder_slid_a_fiftieth_common
import BrepBench.tangent.small_cylinder_slid_a_fiftieth_cut
import BrepBench.tangent.small_cylinder_slid_a_fiftieth_united
import BrepBench.tangent.small_cylinder_widened_a_hundredth_cut
import BrepBench.tangent.tangent_tee_common
import BrepBench.tangent.tangent_tee_union
import BrepBench.tangent.thin_lens
import BrepBench.tangent.torus_in_drum
import BrepBench.tangent.torus_through_a_square_slab
import BrepBench.tangent.villarceau_half_torus
import BrepBench.tangent.viviani_common
import BrepBench.tangent.viviani_cut
import BrepBench.tangent.viviani_union
import BrepBench.tangent.wedge_a_millionth_steep
import BrepBench.tangent.wide_cone_tip_on_a_block_aslant
import BrepBench.thicken.angle_bracket_inward
import BrepBench.thicken.angle_bracket_rounded
import BrepBench.thicken.angle_bracket_sharp
import BrepBench.thicken.bent_flange
import BrepBench.thicken.bent_flange_past_its_bend
import BrepBench.thicken.cone_frustum
import BrepBench.thicken.cup_past_its_bend
import BrepBench.thicken.half_pipe_inward
import BrepBench.thicken.half_pipe_outward
import BrepBench.thicken.hemisphere_both_sides
import BrepBench.thicken.hemisphere_to_its_center
import BrepBench.thicken.narrow_cup_thickened_twice_its_bend
import BrepBench.thicken.open_box_inward
import BrepBench.thicken.open_box_outward_rounded
import BrepBench.thicken.open_box_outward_sharp
import BrepBench.thicken.pan_thickened_three_times_its_bend
import BrepBench.thicken.plate_with_holes
import BrepBench.thicken.rectangle
import BrepBench.thicken.sphere_skin
import BrepBench.thicken.spherical_cap
import BrepBench.thicken.torus_inner_half
import BrepBench.thicken.tube
import BrepBench.thicken.v_bracket_sharp

/-!
# The brep-bench cases

In this file we collect the brep-bench cases, each defined in its own file under `BrepBench/`, into the list
`BrepBench.all`. Each case gives its solid and its exact volume and area.

## Main definitions

* `BrepBench.Case`: a case, with its name, its solid and its exact volume and area.
* `BrepBench.all`: every case.

## Tags

benchmark, test case, B-rep, volume, area
-/

open LeanKernel

namespace BrepBench

structure Case where
  name : String
  solid : Unit → Res Solid
  volume : Unit → Val
  area : Unit → Val
  /-- How exact the numbers of the recipe are: `rounded` where it takes an angle in degrees that `degrees` rounds. -/
  input : Exactness := .exact

/-- The measures of `s`, the solid of the case `c`, marked no more exact than the numbers of its recipe
(`Case.input`). -/
def Case.reportOf (c : Case) (s : Solid) : Res Report := do
  let r ← s.report
  return { r with exactness := r.exactness.min c.input }

/-- The measures of the case `c`, marked no more exact than the numbers of its recipe (`Case.input`). -/
def Case.report (c : Case) : Res Report := do
  c.reportOf (← c.solid ())

/-- The cases whose recipes take an angle in degrees that `degrees` rounds. The test program checks this list against the
recipes themselves (`BrepBench.angles`). -/
def roundedCases : List String := [
  "chamfer/ball-on-plate-rim-distance-1-angle-50", "chamfer/ball-on-plate-rim-distance-2-angle-40",
  "chamfer/wide-sector-rim-distance-3-angle-20", "draft/boss-on-plate", "draft/box-about-its-middle",
  "draft/box-cross-drilled", "draft/box-four-sides", "draft/box-one-side", "draft/box-outward", "draft/pocket-walls",
  "draft/rounded-box-sides", "draft/rounded-pocket-walls", "fillet/knife-edge", "fillet/nearly-flat-ridge",
  "parts/star-handle", "sweep/circle-along-a-nearly-full-arc", "sweep/square-along-a-nearly-full-arc",
  "swept/bar-swung-partway-into-ring-sector", "swept/bar-turned-facing-the-axis",
  "swept/bull-nose-swung-partway-into-ring-sector", "swept/domed-mill-swung-partway-into-ring-sector",
  "swept/drill-pushed-through-plate", "swept/drill-swung-partway-into-ring-sector",
  "swept/drum-swung-partway-into-ring-sector", "tangent/cube-turned-a-hair",
  "tangent/small-cube-turned-about-its-edge-common"]

/-- `case_files f₁ f₂ …` is the list of the cases defined in the files `f₁`, `f₂`, …. The case in the file
`boolean.boxes_cut` is named `boolean/boxes-cut`. -/
local macro "case_files " files:ident* : term => do
  let cases ← files.mapM fun file => do
    let part := fun (s : String) => Lean.mkIdent (.str file.getId s)
    let name := Lean.Syntax.mkStrLit ((file.getId.toString.replace "." "/").replace "_" "-")
    `(Case.mk $name $(part "solid") $(part "volume") $(part "area")
      (if roundedCases.contains $name then .rounded else .exact))
  `([$cases,*])

def all : List Case := case_files
  boolean.boss_on_a_lobe_of_the_same_radius
  boolean.box_minus_through_cylinder
  boolean.boxes_common
  boolean.boxes_cut
  boolean.boxes_sharing_a_face
  boolean.boxes_sharing_part_of_a_face
  boolean.boxes_union
  boolean.chain_of_three_balls
  boolean.chain_of_three_balls_halved
  boolean.countersink_undercutting_a_counterbore
  boolean.cross_drilled_cube
  boolean.diamond_plug_square_bore
  boolean.drilled_plate
  boolean.elbow_tighter_than_its_tube
  boolean.golf_ball
  boolean.half_cylinder_boss_tangent
  boolean.half_torus
  boolean.hemisphere
  boolean.indexed_pattern
  boolean.lever_bored_again_flush
  boolean.linked_tori
  boolean.napkin_ring
  boolean.nested_shells
  boolean.offset_hole_sphere
  boolean.pin_fin_heat_sink
  boolean.plate_cross_drilled_through_its_holes
  boolean.reuleaux_tetrahedron
  boolean.ring_of_balls
  boolean.skew_cylinders_united
  boolean.slotted_panel
  boolean.sphere_lens
  boolean.sphere_pocket
  boolean.spheres_union
  boolean.steinmetz_common
  boolean.steinmetz_union
  boolean.stepped_shaft
  boolean.tori_common
  boolean.tube
  boolean.tube_flush_ends
  boolean.unequal_lens_aslant
  chamfer.ball_in_conical_seat_distance_1_angle_45
  chamfer.ball_in_conical_seat_distance_2_angle_30
  chamfer.ball_in_conical_seat_distance_3_angle_15
  chamfer.ball_on_plate_rim_distance_1_angle_50
  chamfer.ball_on_plate_rim_distance_2_angle_40
  chamfer.ball_on_plate_rim_distance_2_angle_45
  chamfer.ball_on_post_two_distances
  chamfer.ball_segment_rim_chamfered_to_its_center
  chamfer.ball_segment_rim_two_distances
  chamfer.block_ridge
  chamfer.bored_ball_rim_chamfered_through_its_bore
  chamfer.bored_ball_rim_two_distances
  chamfer.box_top_asymmetric
  chamfer.capped_frustum_rim_distance_1_angle_45
  chamfer.capped_frustum_rim_distance_1_angle_60
  chamfer.capped_frustum_rim_distance_2_angle_45
  chamfer.cube_all_edges
  chamfer.cube_all_edges_mitered
  chamfer.cylinder_rim_to_point
  chamfer.edge_chamfer_across_a_bore
  chamfer.elliptic_cylinder_rim
  chamfer.elliptic_hole_rim
  chamfer.half_round_groove_knife_edges
  chamfer.hemisphere_rim_chamfered_to_its_center
  chamfer.hemisphere_rim_distance_1_angle_45
  chamfer.hemisphere_rim_distance_2_angle_45
  chamfer.hemisphere_rim_two_distances
  chamfer.hole_through_post_at_plate_edge
  chamfer.l_block_inside_consumed
  chamfer.lens_rim_two_distances
  chamfer.narrow_sector_rim_distance_2_angle_45
  chamfer.octahedron_all_edges
  chamfer.octahedron_all_edges_mitered
  chamfer.rounded_l_plate_top_rim
  chamfer.sector_rim_distance_angle
  chamfer.spherical_sector_rim_distance_1_angle_45
  chamfer.spherical_sector_rim_distance_2_angle_60
  chamfer.spherical_sector_rim_distance_3_angle_30
  chamfer.spherical_sector_rim_two_distances
  chamfer.variable_distance_edge
  chamfer.wide_sector_rim_distance_1_angle_45
  chamfer.wide_sector_rim_distance_2_angle_30
  chamfer.wide_sector_rim_distance_3_angle_20
  cnc.bull_nose_profile
  cnc.flat_end_mill_profile
  cnc.pocket_with_an_island
  draft.boss_on_plate
  draft.box_about_its_middle
  draft.box_cross_drilled
  draft.box_four_sides
  draft.box_one_side
  draft.box_outward
  draft.box_top_drafted_away
  draft.cylinder_parted_both_ways
  draft.hole_tapered
  draft.l_block_sides
  draft.l_block_sides_drafted_until_its_arms_close
  draft.pocket_walls
  draft.rounded_box_sides
  draft.rounded_pocket_walls
  draft.t_block_sides_drafted_until_its_bar_and_stem_close
  edit.ball_flat_deleted
  edit.ball_on_plate_root_bevel_deleted
  edit.ball_on_plate_root_round_deleted
  edit.blind_bore_floor_bevel_deleted
  edit.blind_bore_floor_round_deleted
  edit.block_bevel_deleted
  edit.block_edge_round_deleted
  edit.block_end_moved_into_its_hole
  edit.block_top_moved_up
  edit.block_two_rounds_deleted
  edit.boss_deleted
  edit.boss_root_round_deleted
  edit.box_every_round_deleted
  edit.countersink_deleted
  edit.cube_corner_rounds_deleted
  edit.cylinder_both_rims_rounds_deleted
  edit.cylinder_rim_bevel_deleted
  edit.cylinder_rim_round_deleted
  edit.domed_post_cap_turned_rounds_deleted
  edit.domed_post_round_deleted
  edit.double_frustum_ridge_round_deleted
  edit.double_frustum_turned_rounds_deleted
  edit.flat_cone_foot_round_deleted
  edit.frustum_flat_deleted
  edit.frustum_rim_bevel_deleted
  edit.frustum_rim_round_deleted
  edit.frustum_ring_groove_deleted
  edit.half_torus_both_rims_rounds_deleted
  edit.half_torus_flat_moved_down
  edit.half_torus_outer_rim_round_deleted
  edit.hemisphere_rim_round_deleted
  edit.hole_both_rim_rounds_deleted
  edit.hole_deleted
  edit.hole_rim_round_deleted
  edit.hole_widened
  edit.holes_widened_until_merged
  edit.hub_keyway_deleted
  edit.l_block_inside_round_deleted
  edit.l_block_riser_moved
  edit.l_block_step_deleted
  edit.open_slot_deleted
  edit.rounded_block_top_moved_up
  edit.rounded_box_top_rim_chain_deleted
  edit.rounded_frustum_rounds_deleted
  edit.rounded_frustum_top_round_deleted
  edit.shaft_flat_deleted
  edit.shaft_open_keyway_deleted
  edit.shaft_ring_groove_deleted
  edit.shaft_round_groove_deleted
  edit.shaft_two_flats_deleted
  edit.shaft_v_groove_deleted
  edit.side_notch_deleted
  edit.tube_bore_ring_groove_deleted
  edit.turned_post_cone_turned_rounds_deleted
  edit.turned_post_round_deleted
  feature.hole_through_the_upper_arm
  feature.pad_down_to_cylinder
  feature.post_up_to_dome
  feature.rib_revolved_to_a_stop
  fill.coons_patch_of_four_lines
  fillet.ball_and_post
  fillet.boss_s_curve
  fillet.box_all_edges
  fillet.box_one_edge
  fillet.conic_edge
  fillet.cylinder_rim
  fillet.cylinder_rim_to_dome
  fillet.edge_round_across_a_square_hole
  fillet.elliptic_boss_root
  fillet.elliptic_cylinder_rim
  fillet.elliptic_hole_rim
  fillet.elliptic_section_cylinder_rim
  fillet.eye_across_a_bar
  fillet.frame_rim_lobe_into_reverse_arc
  fillet.half_cylinder_every_edge_rounded
  fillet.half_round_groove_knife_edges
  fillet.hole_waist
  fillet.knife_edge
  fillet.l_block_end_mixed_corner
  fillet.l_block_inside_consumed
  fillet.l_pocket_floor_round_as_tight_as_its_corners
  fillet.l_prism_convex_edges
  fillet.lobed_plate_rims
  fillet.nearly_flat_ridge
  fillet.notched_cube_inside_corner
  fillet.nurbs_cylinder_rim
  fillet.octahedron_all_edges
  fillet.parabolic_cylinder_rim
  fillet.plate_full_round
  fillet.plate_rim_over_a_blended_lug
  fillet.pocket_floor_round_as_tight_as_its_corners
  fillet.rectangular_pyramid_all_edges
  fillet.rib_end_rounded_a_hair_under_half_its_width
  fillet.round_swallowing_a_tiny_face
  fillet.rounded_block_top_rim
  fillet.slab_half_round
  fillet.sliver_strip
  fillet.square_boss_root_mixed_corners
  fillet.variable_radius_concave_edge
  fillet.variable_radius_edge
  fillet.variable_radius_obtuse_edge
  fillet.variable_radius_to_a_point
  geometry.ellipsoid
  geometry.ellipsoid_half
  geometry.elliptic_cylinder
  geometry.elliptic_hole
  geometry.horn_torus
  geometry.hyperboloid
  geometry.hyperboloid_of_two_sheets
  geometry.hyperboloid_ruled
  geometry.lemon
  geometry.nurbs_cone
  geometry.nurbs_sphere
  geometry.oblate_spheroid
  geometry.paraboloid
  geometry.periodic_bspline_prism
  geometry.periodic_bspline_ring
  geometry.saddle_drum
  geometry.saddle_drum_bored
  geometry.spindle_torus
  geometry.torus_nearly_horn
  loft.square_spire_on_four_guides
  loft.square_to_octagon
  loft.square_to_round
  loft.square_to_round_three_times_larger
  nurbs.drum_in_a_nurbs_sleeve
  nurbs.flat_bspline_slabs_united
  nurbs.folded_patch_notched_at_its_rim
  nurbs.groin_vault
  nurbs.lens_of_two_nurbs_balls
  nurbs.vault_tangent_plane
  offset.ball_tipped_cone_shrunk_past_its_tip
  offset.ball_tipped_cone_shrunk_twice_its_tip
  offset.barrel_shrunk
  offset.blind_bored_block_grown
  offset.blind_bored_block_grown_past_its_bore
  offset.box_grown
  offset.box_shrunk
  offset.box_with_a_spheroidal_cavity_grown
  offset.box_with_a_spheroidal_cavity_shrunk
  offset.cone_grown
  offset.cylinder_cut_at_thirty_degrees_grown
  offset.cylinder_grown
  offset.drilled_plate_grown
  offset.drilled_plate_grown_by_its_hole
  offset.drilled_plate_grown_past_its_hole
  offset.dumbbell_split
  offset.elliptic_cylinder_grown
  offset.elliptic_cylinder_shrunk
  offset.filleted_ball_on_plate_grown_past_its_fillet
  offset.filleted_ball_on_plate_grown_twice_its_fillet
  offset.filleted_blind_bore_grown_past_its_fillet
  offset.filleted_cone_boss_grown_by_its_fillet
  offset.filleted_cone_boss_grown_past_its_fillet
  offset.filleted_cone_boss_grown_twice_its_fillet
  offset.filleted_post_grown_past_its_fillet
  offset.flanged_drum_shrunk
  offset.flat_elliptic_cylinder_grown
  offset.frustum_top_rounded_shrunk_past_its_round
  offset.grooved_drum_grown
  offset.l_block_grown
  offset.l_block_grown_sharp
  offset.l_block_rounded_inside_grown_past_its_round
  offset.l_block_shrunk
  offset.napkin_ring_grown
  offset.nurbs_ball_grown
  offset.oblate_spheroid_grown
  offset.plate_with_a_square_hole_grown
  offset.plus_shaped_plate_grown
  offset.plus_shaped_plate_shrunk
  offset.pocketed_block_grown_past_its_corners
  offset.recessed_plate_grown_past_its_recess
  offset.rounded_frustum_shrunk_past_its_rounds
  offset.rounded_frustum_shrunk_to_a_stub
  offset.rounded_hemisphere_shrunk_past_its_round
  offset.rounded_puck_shrunk_by_its_rounds
  offset.rounded_puck_shrunk_past_its_rounds
  offset.slant_cut_cylinder_grown
  offset.slant_cut_cylinder_grown_by_a_half
  offset.slant_cut_cylinder_grown_by_four
  offset.slant_cut_cylinder_grown_by_one_and_a_half
  offset.slant_cut_cylinder_grown_by_two
  offset.slant_cut_cylinder_grown_past_its_ellipse_curvature
  offset.square_pocketed_block_grown
  offset.tetrahedron_grown
  offset.torus_grown_past_its_hole
  offset.torus_grown_to_its_hole
  offset.torus_shrunk
  offset.turned_post_shrunk_past_its_round
  offset.turned_post_shrunk_twice_past_its_round
  offset.u_shaped_plate_grown
  offset.wide_hole_plate_grown_by_its_hole
  offset.windowed_plate_grown_past_its_corners
  parts.clevis
  parts.enclosure_with_corner_posts
  parts.flange
  parts.pin_lug
  parts.pocketed_tray
  parts.shelf_bracket
  parts.star_handle
  parts.turned_shaft
  parts.v_belt_pulley
  primitives.box
  primitives.cone_frustum
  primitives.cylinder
  primitives.extruded_l
  primitives.revolved_sector
  primitives.revolved_washer
  primitives.sphere
  primitives.torus
  scale.balls_united_a_million_from_the_origin
  scale.balls_united_tens_of_metres_across
  scale.cylinders_crossed_a_million_from_the_origin
  scale.drilled_plate_grown_by_its_hole_ten_times_larger
  scale.micro_cylinder_rim_rounded_unequally
  scale.micron_balls_united
  scale.micron_cylinders_crossed
  scale.villarceau_half_torus_ten_thousand_times_larger
  scale.viviani_common_a_thousand_times_larger
  scale.viviani_cut_a_thousand_times_larger
  scale.viviani_union_a_thousand_times_larger
  shell.ball_tipped_cone_hollowed_past_its_tip
  shell.ball_tipped_cone_shelled_open_past_its_tip
  shell.bored_frustum_sealed_below_its_opening
  shell.bored_frustum_sealed_below_its_opening_at_three_point_one_times_the_size
  shell.box_five_faces_open
  shell.box_hairline_cavity
  shell.box_hollowed
  shell.box_open_top
  shell.box_open_top_and_bottom
  shell.box_open_top_and_front
  shell.box_open_top_outward
  shell.box_open_top_outward_sharp
  shell.box_paper_thin
  shell.box_walls_meeting
  shell.capsule_open_at_its_dome
  shell.capsule_open_base
  shell.cone_open_base
  shell.cylinder_open_top
  shell.cylinder_side_open
  shell.drilled_block_open_at_its_bore
  shell.drilled_block_open_top
  shell.dumbbell_neck_filled
  shell.frustum_bottom_rounded_shelled_open_past_its_round
  shell.frustum_open_at_both_ends_closing_below_its_top
  shell.frustum_sealed_below_its_opening
  shell.frustum_too_thick_to_hollow
  shell.half_torus_open_ends
  shell.hemisphere_open
  shell.hemisphere_shelled_outward_open_at_its_dome
  shell.hemisphere_shelled_outward_open_at_its_dome_by_a_half
  shell.hemisphere_shelled_outward_open_at_its_dome_by_two
  shell.hole_skin_merging_wall
  shell.hopper_open_at_both_ends
  shell.l_block_open_at_its_step_outward_sharp
  shell.l_block_open_at_its_step_sharp
  shell.l_block_open_top
  shell.l_block_open_top_sharp
  shell.l_tray_with_a_rounded_floor
  shell.oblate_spheroid_hollowed
  shell.prolate_spheroid_hollowed
  shell.puck_bottom_rounded_shelled_open_past_its_round
  shell.round_consumed
  shell.round_shrunk_to_an_edge
  shell.rounded_frustum_hollowed_past_its_rounds
  shell.rounded_hemisphere_hollowed_past_its_round
  shell.rounded_puck_hollowed_past_its_rounds
  shell.rounded_tray
  shell.sphere_hollowed
  shell.sphere_open_at_a_cap
  shell.sphere_opening_sealed
  shell.sphere_pinhole_opening
  shell.tall_frustum_sealed_below_its_opening
  shell.torus_hollowed
  singular.ball_cut_aslant_through_a_pole
  singular.ball_dimpled_a_hair_from_its_cutters_pole
  singular.ball_halved_through_its_poles
  singular.balls_meeting_through_a_pole
  singular.cone_cut_aslant_through_its_apex
  singular.cone_halved_through_its_apex
  singular.cylinder_hoof
  singular.napkin_ring_poles_near_its_rims
  singular.napkin_ring_poles_on_its_rims
  singular.saddle_drum_cut_level_through_its_saddle
  singular.sectors_sharing_an_apex
  singular.sectors_sharing_an_apex_ten_times_larger
  spline.rational_cap
  spline.rational_spheroid
  spline.revolved_cubic_dome
  sweep.circle_along_a_nearly_full_arc
  sweep.circle_along_arc
  sweep.duct_elbow
  sweep.hollow_reducer
  sweep.mitered_elbow
  sweep.mitered_picture_frame
  sweep.mitered_pipe_on_cube_edges
  sweep.round_cornered_pipe
  sweep.square_along_a_nearly_full_arc
  swept.ball_swung_groove
  swept.bar_plunged_aslant_into_plate
  swept.bar_swung_partway_into_ring_sector
  swept.bar_turned_facing_the_axis
  swept.box_slid_along_its_face
  swept.box_slid_aslant
  swept.bull_nose_along_line_arc_line
  swept.bull_nose_swung_partway_into_ring_sector
  swept.core_drill_pushed_aslant_through_plate
  swept.cube_spun_on_its_diagonal_inside_a_block
  swept.domed_mill_swung_partway_into_ring_sector
  swept.drill_pushed_through_plate
  swept.drill_swung_partway_into_ring_sector
  swept.drum_pushed_through_plate
  swept.drum_swung_partway_into_ring_sector
  swept.ellipsoid_pushed_aslant_through_plate
  swept.end_mill_slid_across_block
  swept.end_mill_turned_about_a_line_through_its_end
  swept.half_drum_swung_partway_into_ring_sector
  swept.pin_swung_through_ring_sector
  swept.ring_lying_flat_turned_whole
  swept.ring_slid_flat_past_its_hole
  swept.rounded_block_slid_aslant
  swept.square_bar_on_its_edge_swung
  swept.tilted_box_pushed_aslant_through_plate
  swept.torus_slid_through_rod
  swept.two_beads_slid_through_rod
  swept.v_bit_engraving_stopped
  swept.v_wheel_slid_across_block
  tangent.ball_in_a_paraboloid_cup
  tangent.ball_in_band
  tangent.bore_a_micron_from_the_wall
  tangent.boxes_a_hair_apart_united
  tangent.coaxial_overlap
  tangent.cone_hollowed_to_a_thousandth_wall
  tangent.cone_tip_on_a_ball_aslant
  tangent.cone_tip_on_face
  tangent.crossed_cylinders_a_hair_deep_united
  tangent.cube_turned_a_hair
  tangent.cylinder_bored_to_a_ten_thousandth_wall
  tangent.cylinder_bored_to_a_thirty_thousandth_wall
  tangent.cylinder_bored_to_a_thousandth_wall
  tangent.cylinder_inscribed_through_a_cube
  tangent.equal_cylinders_crossing_a_hair_apart
  tangent.grazing_cylinders
  tangent.hairline_slot
  tangent.half_balls_overlapping
  tangent.half_tori_overlapping
  tangent.ice_cream_cone
  tangent.inscribed_ball_common
  tangent.inscribed_ball_union
  tangent.knife_edge_dish
  tangent.midsphere_common
  tangent.paraboloid_tip_a_ten_thousandth_high
  tangent.paraboloid_tip_on_face
  tangent.pole_cap_a_ten_thousandth_high
  tangent.small_box_widened_a_hundredth_cut
  tangent.small_cone_widened_a_hundredth_cut
  tangent.small_cube_raised_a_hundredth_common
  tangent.small_cube_raised_a_hundredth_cut
  tangent.small_cube_raised_a_hundredth_united
  tangent.small_cube_turned_about_its_edge_common
  tangent.small_cylinder_raised_a_hundredth_common
  tangent.small_cylinder_raised_a_hundredth_cut
  tangent.small_cylinder_raised_a_hundredth_united
  tangent.small_cylinder_slid_a_fiftieth_common
  tangent.small_cylinder_slid_a_fiftieth_cut
  tangent.small_cylinder_slid_a_fiftieth_united
  tangent.small_cylinder_widened_a_hundredth_cut
  tangent.tangent_tee_common
  tangent.tangent_tee_union
  tangent.thin_lens
  tangent.torus_in_drum
  tangent.torus_through_a_square_slab
  tangent.villarceau_half_torus
  tangent.viviani_common
  tangent.viviani_cut
  tangent.viviani_union
  tangent.wedge_a_millionth_steep
  tangent.wide_cone_tip_on_a_block_aslant
  thicken.angle_bracket_inward
  thicken.angle_bracket_rounded
  thicken.angle_bracket_sharp
  thicken.bent_flange
  thicken.bent_flange_past_its_bend
  thicken.cone_frustum
  thicken.cup_past_its_bend
  thicken.half_pipe_inward
  thicken.half_pipe_outward
  thicken.hemisphere_both_sides
  thicken.hemisphere_to_its_center
  thicken.narrow_cup_thickened_twice_its_bend
  thicken.open_box_inward
  thicken.open_box_outward_rounded
  thicken.open_box_outward_sharp
  thicken.pan_thickened_three_times_its_bend
  thicken.plate_with_holes
  thicken.rectangle
  thicken.sphere_skin
  thicken.spherical_cap
  thicken.torus_inner_half
  thicken.tube
  thicken.v_bracket_sharp

end BrepBench
