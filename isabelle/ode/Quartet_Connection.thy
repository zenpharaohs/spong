theory Quartet_Connection
  imports Quartet_Orbit Spong_Uphill.Quartet_Branch4
begin

theorem minimal_quartet_branch4_exists:
  "\<exists>a b. quartet.orbit_on UNIV a b \<and>
    ((\<lambda>t. (a t,b t)) \<longlongrightarrow> quartet_source) at_bot \<and>
    eventually (\<lambda>t. snd quartet_source < b t) at_bot \<and>
    ((\<lambda>t. (a t,b t)) \<longlongrightarrow> quartet_destination) at_top \<and>
    (\<exists>t T r. r \<in> {0..1} \<and> (a t,b t) = edge_point c2 c3 r \<and>
      t \<le> T \<and> 2573182866027703/70368744177664 < a T)"
proof -
  from quartet_oriented_orbit obtain a b where orb: "quartet.orbit_on UNIV a b"
    and source: "((\<lambda>t. (a t,b t)) \<longlongrightarrow> quartet_source) at_bot"
    and moving: "\<And>t. quartet.Fa (a t) (b t) \<noteq> 0 \<or> quartet.Fb (a t) (b t) \<noteq> 0"
    and oriented: "eventually (\<lambda>t. snd quartet_source < b t) at_bot" by blast
  note connected = minimal_quartet_branch4[OF orb source moving oriented]
  show ?thesis by (intro exI[of _ a] exI[of _ b] conjI orb source oriented connected)
qed

end
