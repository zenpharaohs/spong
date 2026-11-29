theory Directed067_Flow
  imports Spong_Residual.Directed067_Data Spong_Residual_Replay.Residual_Connection
begin

text \<open>Replay the frozen original launch rung with the generic
  residual connection checker. The field, rung, fence and patch are the
  archived exact data in Directed067_Data.\<close>

definition d067_packet :: residual_connection where
  "d067_packet =
    \<lparr>rc_A = d067_A, rc_B = d067_B, rc_C = d067_C,
     rc_left = d067_left, rc_right = d067_right, rc_first = d067_first,
     rc_b0 = d067_b0, rc_b1 = d067_b1, rc_p = d067_p,
     rc_entry = d067_entry_error, rc_exit = d067_exit_error,
     rc_slices = d067_slices, rc_scales = d067_scales,
     rc_inventory_lo = -20, rc_inventory = d067_inventory_cells,
     rc_min_lo = 1648/100, rc_min_hi = 1649/100,
     rc_al = -1/1000, rc_ah = 1/1000, rc_bl = 13, rc_bh = 1024,
     rc_level = 744/1000\<rparr>"

lemma d067_packet_ok: "residual_connection_ok d067_packet"
  by eval

interpretation checked: checked_residual_connection d067_packet
proof -
  have "rc_b0 d067_packet \<noteq> rc_b1 d067_packet"
    using d067_packet_ok by (simp add: residual_connection_ok_def)
  then show "checked_residual_connection d067_packet"
    by unfold_locales (use d067_packet_ok in auto)
qed

interpretation d067: b_residual d067_A d067_B d067_C d067_b0 "d067_b1-d067_b0" d067_p
  by unfold_locales eval

definition d067_rung :: "real \<Rightarrow> real \<times> real" where
  "d067_rung r =
    (fst d067_left + r*(fst d067_right-fst d067_left),
     snd d067_left + r*(snd d067_right-snd d067_left))"

abbreviation "d067_level \<equiv> (744/1000 :: real)"

abbreviation "d067_minimum z \<equiv>
  1648/100 < snd z \<and> snd z < 1649/100 \<and>
  d067.Fa (fst z) (snd z) = 0 \<and> d067.Fb (fst z) (snd z) = 0"

definition d067_destination :: "real \<times> real" where
  "d067_destination = (THE z. d067_minimum z)"

lemma d067_rung_packet: "rc_rung d067_packet = d067_rung"
  by (rule ext) (simp add: rc_rung_def d067_rung_def d067_packet_def)

lemma d067_destination_packet: "rc_destination d067_packet = d067_destination"
  by (simp add: rc_destination_def d067_destination_def d067_packet_def
    d067.gradient_flow_field_def zero_prod_def)

lemma d067_destination_positive_hessian:
  assumes "v \<noteq> 0 \<or> w \<noteq> 0"
  shows "0 < d067.hessian_form (fst d067_destination) (snd d067_destination) v w"
  using checked.destination_positive_hessian[OF assms, unfolded d067_destination_packet]
  by (simp add: d067_packet_def)

theorem d067_rung_captured:
  assumes orb: "d067.orbit_on {t0..} a b" and r: "0 \<le> r" "r \<le> 1"
    and start: "(a t0,b t0) = d067_rung r"
  shows "\<exists>T\<ge>t0. b T = d067_b1 \<and> \<bar>a T-pev d067_p 1\<bar> \<le> d067_exit_error
    \<and> d067.box_margin (-1/1000) (1/1000) 13 1024 (a T) (b T) < 0
    \<and> d067.L (a T) (b T) < d067_level
    \<and> ((\<lambda>t. (a t,b t)) \<longlongrightarrow> d067_destination) at_top"
proof -
  have run: "checked.orbit_on {t0..} a b"
    using orb by (simp add: d067_packet_def)
  have entry: "(a t0,b t0) = rc_rung d067_packet r"
    using start by (simp only: d067_rung_packet)
  from checked.rung_captured[OF run r entry, unfolded d067_destination_packet] show ?thesis
    by (simp add: d067_packet_def)
qed

abbreviation "d067_field \<equiv> model.gradient_flow_field d067_A d067_B"
abbreviation "d067_flow \<equiv> ll_on_open.flow UNIV (\<lambda>_. d067_field) UNIV"
abbreviation "d067_existence \<equiv> ll_on_open.existence_ivl UNIV (\<lambda>_. d067_field) UNIV"

theorem directed_067_original_rung_to_capture:
  assumes r: "0 \<le> r" "r \<le> 1"
  defines "z \<equiv> d067_rung r"
  defines "u \<equiv> d067_flow 0 z"
  shows "{0..} \<subseteq> d067_existence 0 z"
    and "\<exists>T\<ge>0. snd (u T) = d067_b1 \<and> \<bar>fst (u T)-pev d067_p 1\<bar> \<le> d067_exit_error
      \<and> d067.box_margin (-1/1000) (1/1000) 13 1024 (fst (u T)) (snd (u T)) < 0
      \<and> d067.L (fst (u T)) (snd (u T)) < d067_level
      \<and> (u \<longlongrightarrow> d067_destination) at_top"
  using checked.checked_rung_flow[OF r, unfolded d067_rung_packet d067_destination_packet]
  by (simp_all add: d067_packet_def z_def u_def)

thm_oracles directed_067_original_rung_to_capture

end
