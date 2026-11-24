(*  spong: a band that exists -- the hypotheses of fan_band met by a model.  *)

theory Level_Example
  imports Level
begin

text \<open>The hypotheses of \<open>fan_band\<close> can be met: $A = 1 + b^2$, $B = 0$, walls $b = \pm 1$.\<close>

interpretation ex: descent "\<lambda>z. 1 + z\<^sup>2" "\<lambda>z. 0" "\<lambda>z. 2 * z" "\<lambda>z. 0" 0
  by unfold_locales (auto intro!: derivative_eq_intros)

lemma ex_band:
  assumes orb: "ex.orbit_on {t0..T} a b"
    and start: "a t0 = 2" "b t0 = 1"
    and bottom: "5 \<le> ex.L (a T) (b T)"
    and t: "t0 \<le> t" "t \<le> T"
  shows "- 1 \<le> b t \<and> b t \<le> 1 \<and> 1 < a t \<and> a t < 3"
proof -
  have sq: "q\<^sup>2 \<le> 9 / 4" if "- (3 / 2) \<le> q" "q \<le> 3 / 2" for q :: real
  proof -
    have "\<bar>q\<bar> \<le> \<bar>3 / 2 :: real\<bar>" using that by simp
    then have "q\<^sup>2 \<le> (3 / 2)\<^sup>2" by (simp only: abs_le_square_iff)
    then show ?thesis by (simp add: power2_eq_square)
  qed
  have n: "(5 / 2 :: real)\<^sup>2 = 25 / 4" "(3 / 2 :: real)\<^sup>2 = 9 / 4"
    by (simp_all add: power2_eq_square)
  have "\<exists>sh sl. 0 \<le> sh \<and> sh \<le> 1 \<and> 0 \<le> sl \<and> sl \<le> 1
      \<and> ex.L (5 / 2 - sh) 1 = ex.L (a t) (b t) \<and> ex.L (5 / 2 - sl) (- 1) = ex.L (a t) (b t)
      \<and> ex.lat False (5 / 2 - sl) (- 1) \<le> ex.lat False (a t) (b t)
      \<and> ex.lat False (a t) (b t) \<le> ex.lat False (5 / 2 - sh) 1
      \<and> 1 < a t \<and> a t < 3 \<and> - (3 / 2) < b t \<and> b t < 3 / 2"
  proof (rule ex.fan_band[where la = False and sg = "- 1" and ?c0.0 = 8 and ?c1.0 = 5
        and uh = "\<lambda>s. 5 / 2 - s" and vh = "\<lambda>s. 1" and uh' = "\<lambda>s. - 1" and vh' = "\<lambda>s. 0"
        and ul = "\<lambda>s. 5 / 2 - s" and vl = "\<lambda>s. - 1" and ul' = "\<lambda>s. - 1" and vl' = "\<lambda>s. 0"
        and a_lo = 1 and a_hi = 3 and b_lo = "- (3 / 2)" and b_hi = "3 / 2"
        and ?sh0.0 = "1 / 2" and ?sl0.0 = "1 / 2", OF orb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bottom _ _ _ _ _ _ _ _ _ _ _ _ t])
    show "(- 1 :: real) = 1 \<or> (- 1 :: real) = - 1" by simp
  next
    fix p q :: real assume "1 \<le> p" "p \<le> 3" "- (3 / 2) \<le> q" "q \<le> 3 / 2"
    then have "0 < 2 * p * (1 + q\<^sup>2)" by (intro mult_pos_pos) (auto intro: add_pos_nonneg)
    then show "0 < - 1 * ex.Ftrv False p q" by (simp add: ex.Ftrv_def ex.Fa_def)
  next
    fix p q :: real assume b: "1 \<le> p" "p \<le> 3" "- (3 / 2) \<le> q" "q \<le> 3 / 2"
      and e: "if False then q = - (3 / 2) \<or> q = 3 / 2 else p = 1 \<or> p = 3"
    from e have "p = 1 \<or> p = 3" by simp
    then show "ex.L p q < 5 \<or> 8 < ex.L p q"
    proof
      assume "p = 1" then show ?thesis using sq[OF b(3,4)] by (simp add: ex.L_def)
    next
      assume "p = 3"
      moreover have "0 < 1 + 9 * q\<^sup>2" by (intro add_pos_nonneg) auto
      ultimately show ?thesis by (simp add: ex.L_def)
    qed
  qed (auto intro!: derivative_eq_intros continuous_intros
        simp: ex.Fa_def ex.Fb_def ex.L_def ex.lat_def start n)
  then obtain sh sl where "ex.lat False (5 / 2 - sl) (- 1) \<le> ex.lat False (a t) (b t)"
    "ex.lat False (a t) (b t) \<le> ex.lat False (5 / 2 - sh) 1" "1 < a t" "a t < 3" by blast
  then show ?thesis by (simp add: ex.lat_def)
qed

end
