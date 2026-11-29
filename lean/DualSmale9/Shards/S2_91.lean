import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leafQ3 3)))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.leafQ3 5)))) (.splitX3 .skip (.leafQ3 6))))))
private theorem c_0 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-983040) (-360448) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 4))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leafQ3 3)))))
private theorem c_1 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-1015808) (-360448) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 5)))
private theorem c_2 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-950272) (-376832) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leafQ3 6)) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_3 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-950272) (-344064) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-950272) (-360448) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX3 t_1 t_4
private theorem c_5 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-983040) (-360448) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitX2 t_0 t_5
private theorem c_6 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-983040) (-360448) (65536) (32768) t_6 = true := combine_splitX2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitX2 (.splitX3 .skip (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨128,6⟩ 4))) (.splitX3 .skip (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))))
private theorem c_7 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-1015808) (-376832) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,-42⟩ 6))))) (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 .skip (.leafQ3 5)))))
private theorem c_8 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-1015808) (-344064) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨128,-30⟩ 5) .skip) (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,8⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨114,-2⟩ 3))) .skip))) (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨126,-36⟩ 7) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨126,-36⟩ 5)) .skip))))
private theorem c_9 : checkTwoVarTree false (327680) (1015808) (65536) (32768) (-1015808) (-344064) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-1015808) (-344064) (32768) (16384) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY3 t_7 t_10
private theorem c_11 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-1015808) (-360448) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_7 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 6)) (.splitY3 (.leafQ3 4) (.leafQ3 8))) (.splitX3 (.leafQ3 5) (.leafQ3 5)))
private theorem c_12 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-950272) (-376832) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.splitY2 (.splitX2 (.leafQ3 6) (.leafQ3 4)) .skip)) (.splitY2 (.splitY3 (.leafQ3 5) (.splitX2 (.leafQ3 7) (.leafQ3 4))) .skip))
private theorem c_13 : checkTwoVarTree false (294912) (1015808) (32768) (32768) (-950272) (-376832) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.splitY2 (.leafQ3 4) .skip)) (.splitY2 (.splitY3 (.leafQ3 3) (.leafQ3 4)) .skip))
private theorem c_14 : checkTwoVarTree false (360448) (1015808) (32768) (32768) (-950272) (-376832) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree false (327680) (1015808) (65536) (32768) (-950272) (-376832) (32768) (16384) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_12 t_15
private theorem c_16 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-950272) (-376832) (32768) (16384) t_16 = true := combine_splitY2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 6) (.leafQ3 4))) (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨110,-32⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-32⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨110,-32⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-32⟩ 4)))))
private theorem c_17 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-966656) (-344064) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 8) (.leafQ3 4)))
private theorem c_18 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-933888) (-352256) (16384) (8192) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨110,-32⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-8⟩ 4)) (.leafQ3 4)) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨106,-34⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-10⟩ 5)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-28⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-6⟩ 4))))
private theorem c_19 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-933888) (-335872) (16384) (8192) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-933888) (-344064) (16384) (16384) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX3 t_17 t_20
private theorem c_21 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-950272) (-344064) (32768) (16384) t_21 = true := combine_splitX3 (by decide) c_17 c_20
private def t_22 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.splitY2 (.leafQ3 4) (.leafQ3 7))) (.splitY3 (.leafQ3 5) (.splitY2 (.leafQ3 4) (.leaf ⟨128,0⟩ ⟨-9,-128⟩ ⟨0,0⟩ 5))))
private theorem c_22 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-950272) (-344064) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-950272) (-344064) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨114,-6⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨116,-16⟩ 4)) (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-32⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-38⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-42⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-32⟩ 4))))
private theorem c_24 : checkTwoVarTree false (278528) (999424) (16384) (16384) (-966656) (-344064) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.leaf ⟨21,101⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,43⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨2,73⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_25 : checkTwoVarTree false (278528) (999424) (16384) (16384) (-933888) (-344064) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree false (278528) (999424) (16384) (16384) (-950272) (-344064) (32768) (16384) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨118,-32⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨114,-6⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-32⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-38⟩ 4))) (.splitY2 (.leaf ⟨26,63⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨24,69⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-5,44⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_27 : checkTwoVarTree false (311296) (999424) (16384) (16384) (-950272) (-344064) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-950272) (-344064) (32768) (16384) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree false (294912) (1032192) (32768) (16384) (-950272) (-344064) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree false (294912) (1015808) (32768) (32768) (-950272) (-344064) (32768) (16384) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-32⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-40⟩ 4))) (.leaf ⟨-1,74⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨-9,67⟩ ⟨112,6⟩ ⟨0,0⟩ 3) .skip)) .skip)
private theorem c_31 : checkTwoVarTree false (360448) (1015808) (32768) (32768) (-950272) (-344064) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree false (327680) (1015808) (65536) (32768) (-950272) (-344064) (32768) (16384) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY2 t_23 t_32
private theorem c_33 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-950272) (-344064) (32768) (16384) t_33 = true := combine_splitY2 (by decide) c_23 c_32
private def t_34 : TwoVarTree := .splitY3 t_16 t_33
private theorem c_34 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-950272) (-360448) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_16 c_33
private def t_35 : TwoVarTree := .splitX3 t_11 t_34
private theorem c_35 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-983040) (-360448) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_11 c_34
private def t_36 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) .skip) (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 6)) (.splitX3 .skip (.leafQ3 4))) .skip))
private theorem c_36 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-1015808) (-360448) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) .skip)
private theorem c_37 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-950272) (-376832) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 4))) (.splitX3 (.leafQ3 4) (.leafQ3 4))) .skip)
private theorem c_38 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-950272) (-344064) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-950272) (-360448) (32768) (32768) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX3 t_36 t_39
private theorem c_40 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-983040) (-360448) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitX2 t_35 t_40
private theorem c_41 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-983040) (-360448) (65536) (32768) t_41 = true := combine_splitX2 (by decide) c_35 c_40
private def t_42 : TwoVarTree := .splitY2 t_6 t_41
private theorem c_42 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-983040) (-360448) (65536) (32768) t_42 = true := combine_splitY2 (by decide) c_6 c_41

def s2_tree_91 : TwoVarTree := t_42
theorem s2_cert_91 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-983040) (-360448) (65536) (32768) s2_tree_91 = true := c_42

end DualSmale
