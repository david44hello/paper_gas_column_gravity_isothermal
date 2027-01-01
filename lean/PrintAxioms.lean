-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column
#check @Column.Units.physical_uniqueness
#print axioms Column.Units.physical_uniqueness
#check @Column.WallDecay.wall_limit
#print axioms Column.WallDecay.wall_limit
#check @Column.WallDecay.physical_limit
#print axioms Column.WallDecay.physical_limit
#check @Column.Temperature.isothermal
#print axioms Column.Temperature.isothermal
#check @Column.WallDecay.measurable_limit
#print axioms Column.WallDecay.measurable_limit
#check @Column.ConeRate.moment_lower
#print axioms Column.ConeRate.moment_lower
#check @Column.ConeRate.mass_lower
#print axioms Column.ConeRate.mass_lower
#check @Column.Weights.power_rate
#print axioms Column.Weights.power_rate
#check @Column.Weights.normalized_rate
#print axioms Column.Weights.normalized_rate
#check @Column.Weights.fast_profile
#print axioms Column.Weights.fast_profile
#check @Column.Weights.fast_physical
#print axioms Column.Weights.fast_physical
#check @Column.Mirror.collision_approx
#print axioms Column.Mirror.collision_approx
#check @Column.Mirror.collision_count
#print axioms Column.Mirror.collision_count
#check @Column.Mirror.collision_terms
#print axioms Column.Mirror.collision_terms
#check @Column.Isolated.mirror_path
#print axioms Column.Isolated.mirror_path
#check @Column.Isolated.identify_window
#print axioms Column.Isolated.identify_window
#check @Column.Isolated.compact_tail
#print axioms Column.Isolated.compact_tail
#check @Column.Isolated.mirror_physical
#print axioms Column.Isolated.mirror_physical
#check @Column.Isolated.energy_formula
#print axioms Column.Isolated.energy_formula
#check @Column.Isolated.uniform_energy
#print axioms Column.Isolated.uniform_energy
#check @Column.Isolated.isolated_limit
#print axioms Column.Isolated.isolated_limit
#check @Column.Isolated.family_limit
#print axioms Column.Isolated.family_limit
#check @Column.Isolated.identified_limit
#print axioms Column.Isolated.identified_limit
#check @Column.HTheorem.thermal_energy
#print axioms Column.HTheorem.thermal_energy
#check @Column.HTheorem.physical_hot
#print axioms Column.HTheorem.physical_hot
#check @Column.HTheorem.physical_power
#print axioms Column.HTheorem.physical_power
#check @Column.HTheorem.local_hot
#print axioms Column.HTheorem.local_hot
#check @Column.HTheorem.local_power
#print axioms Column.HTheorem.local_power
#check @Column.HTheorem.physical_stretched
#print axioms Column.HTheorem.physical_stretched
#check @Column.HTheorem.local_moments
#print axioms Column.HTheorem.local_moments
#check @Column.HTheorem.physical_energy_lower
#print axioms Column.HTheorem.physical_energy_lower
#check @Column.HTheorem.entropy_initial
#print axioms Column.HTheorem.entropy_initial
#check @Column.HTheorem.local_light
#print axioms Column.HTheorem.local_light
#check @Column.HTheorem.local_cylinder
#print axioms Column.HTheorem.local_cylinder
#check @Column.HTheorem.local_peak
#print axioms Column.HTheorem.local_peak
#check @Column.HTheorem.physical_peak
#print axioms Column.HTheorem.physical_peak
#check @Column.Versions.slow_hot
#print axioms Column.Versions.slow_hot
#check @Column.Versions.slow_power
#print axioms Column.Versions.slow_power
#check @Column.Versions.peak_physical
#print axioms Column.Versions.peak_physical
#check @Column.Versions.energy_lower
#print axioms Column.Versions.energy_lower
#check @Column.Versions.stretched
#print axioms Column.Versions.stretched
#check @Column.Versions.unit_hot
#print axioms Column.Versions.unit_hot
#check @Column.Versions.unit_power
#print axioms Column.Versions.unit_power
#check @Column.Versions.peak
#print axioms Column.Versions.peak
#check @Column.Versions.moments
#print axioms Column.Versions.moments
#check @Column.Versions.light_lower
#print axioms Column.Versions.light_lower
#check @Column.Versions.cylinder
#print axioms Column.Versions.cylinder
#check @Column.Versions.unique_local
#print axioms Column.Versions.unique_local
#check @Column.Versions.equilibrium_global
#print axioms Column.Versions.equilibrium_global
#check @Column.Falling.classification
#print axioms Column.Falling.classification
#check @Column.Falling.stationary
#print axioms Column.Falling.stationary
#check @Column.Rates.sup_upper
#print axioms Column.Rates.sup_upper
#check @Column.Rates.all_moments
#print axioms Column.Rates.all_moments
#check @Column.Rates.energy_upper
#print axioms Column.Rates.energy_upper
#check @Column.Rates.moment_upper
#print axioms Column.Rates.moment_upper
#check @Column.Rates.mass_upper
#print axioms Column.Rates.mass_upper
#check @Column.Slab.slab_operator
#print axioms Column.Slab.slab_operator
#check @Column.Slab.radius_laws
#print axioms Column.Slab.radius_laws
#check @Column.Slab.critical_exponent
#print axioms Column.Slab.critical_exponent
#check @Column.Slab.critical_bounds
#print axioms Column.Slab.critical_bounds
#check @Column.Slab.critical_order
#print axioms Column.Slab.critical_order
#check @Column.Slab.critical_small
#print axioms Column.Slab.critical_small
#check @Column.Slab.critical_large
#print axioms Column.Slab.critical_large
#check @Column.Slab.critical_continuous
#print axioms Column.Slab.critical_continuous
#check @Column.Slab.critical_mass_exists
#print axioms Column.Slab.critical_mass_exists
#check @Column.Slab.positive_mode
#print axioms Column.Slab.positive_mode
#check @Column.Slab.actual_crossing
#print axioms Column.Slab.actual_crossing
#check @Column.Slab.slab_spectrum
#print axioms Column.Slab.slab_spectrum
#check @Column.Slab.critical_mass
#print axioms Column.Slab.critical_mass
#check @Column.Slab.critical_increase
#print axioms Column.Slab.critical_increase
#check @Column.Slab.critical_mass_order
#print axioms Column.Slab.critical_mass_order
#check @Column.Slab.critical_mass_bounds
#print axioms Column.Slab.critical_mass_bounds
#check @Column.Slab.exponent
#print axioms Column.Slab.exponent
#check @Column.Slab.order_exponent
#print axioms Column.Slab.order_exponent
#check @Column.Slab.lower_exponent
#print axioms Column.Slab.lower_exponent
#check @Column.Slab.small_limit
#print axioms Column.Slab.small_limit
#check @Column.Slab.large_limit
#print axioms Column.Slab.large_limit
#check @Column.Slab.continuous_power
#print axioms Column.Slab.continuous_power
#check @Column.Slab.threshold
#print axioms Column.Slab.threshold
#check @Column.Slab.heavy_increase
#print axioms Column.Slab.heavy_increase
#check @Column.Slab.order_mass
#print axioms Column.Slab.order_mass
#check @Column.Slab.mass_bounds
#print axioms Column.Slab.mass_bounds
#check @Column.Slab.column_upper
#print axioms Column.Slab.column_upper
#check @Column.Slab.column_lower
#print axioms Column.Slab.column_lower
#check @Column.Shape.light_shape
#print axioms Column.Shape.light_shape
#check @Column.Shape.heavy_shape
#print axioms Column.Shape.heavy_shape
#check @Column.Ancient.local_mass
#print axioms Column.Ancient.local_mass
#check @Column.Ancient.linear_mass
#print axioms Column.Ancient.linear_mass
#check @Column.Ancient.identify_limit
#print axioms Column.Ancient.identify_limit
#check @Column.Ancient.cascade_profile
#print axioms Column.Ancient.cascade_profile
#check @Column.Ancient.heavy_direction
#print axioms Column.Ancient.heavy_direction
#check @Column.Ancient.classify
#print axioms Column.Ancient.classify
#check @Column.Ancient.light
#print axioms Column.Ancient.light
#check @Column.Ancient.heavy
#print axioms Column.Ancient.heavy
#check @Column.ReturnUnits.light_physical
#print axioms Column.ReturnUnits.light_physical
#check @Column.ReturnUnits.heavy_physical
#print axioms Column.ReturnUnits.heavy_physical
