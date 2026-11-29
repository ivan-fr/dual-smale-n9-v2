import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 3) (.leafQ3 2))))) .skip)
private theorem c_0 : checkTwoVarTree true (65536) (851968) (65536) (65536) (851968) (425984) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨1,-15⟩ ⟨0,0⟩ 3) (.leaf ⟨77,48⟩ ⟨0,0⟩ ⟨124,0⟩ 2))))) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 3) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip)))))
private theorem c_1 : checkTwoVarTree true (196608) (851968) (65536) (65536) (851968) (425984) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (131072) (851968) (131072) (65536) (851968) (425984) (65536) (32768) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨-2,-13⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-1,-13⟩ ⟨0,0⟩ 3)))
private theorem c_3 : checkTwoVarTree true (65536) (983040) (65536) (65536) (819200) (409600) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leaf ⟨108,0⟩ ⟨-1,-14⟩ ⟨0,0⟩ 5) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leaf ⟨128,0⟩ ⟨-3,-27⟩ ⟨0,0⟩ 4) (.leafQ3 3))))
private theorem c_4 : checkTwoVarTree true (65536) (983040) (65536) (65536) (819200) (442368) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (65536) (983040) (65536) (65536) (819200) (425984) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_6 : checkTwoVarTree true (65536) (983040) (65536) (65536) (884736) (409600) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_7 : checkTwoVarTree true (65536) (983040) (65536) (65536) (884736) (442368) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (65536) (983040) (65536) (65536) (884736) (425984) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX3 t_5 t_8
private theorem c_9 : checkTwoVarTree true (65536) (983040) (65536) (65536) (851968) (425984) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_5 c_8
private def t_10 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨-1,-28⟩ ⟨0,0⟩ 2) (.leaf ⟨23,19⟩ ⟨0,0⟩ ⟨72,8⟩ 4)) (.leaf ⟨128,0⟩ ⟨2,-27⟩ ⟨0,0⟩ 3)))
private theorem c_10 : checkTwoVarTree true (196608) (983040) (65536) (65536) (819200) (409600) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,-7⟩ ⟨0,0⟩ 2) (.leafQ3 3)) (.splitX3 (.leaf ⟨66,0⟩ ⟨1,-14⟩ ⟨51,-39⟩ 4) (.leaf ⟨96,0⟩ ⟨2,-17⟩ ⟨133,-89⟩ 4)))
private theorem c_11 : checkTwoVarTree true (196608) (950272) (65536) (32768) (819200) (442368) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨44,32⟩ ⟨8,-13⟩ ⟨38,0⟩ 8) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 (.splitY2 (.leaf ⟨86,0⟩ ⟨2,-27⟩ ⟨0,0⟩ 3) (.leaf ⟨112,8⟩ ⟨3,-47⟩ ⟨0,0⟩ 2)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_12 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (819200) (442368) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (196608) (983040) (65536) (65536) (819200) (442368) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY3 t_10 t_13
private theorem c_14 : checkTwoVarTree true (196608) (983040) (65536) (65536) (819200) (425984) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_10 c_13
private def t_15 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leaf ⟨88,45⟩ ⟨9,-13⟩ ⟨136,-8⟩ 6) (.leafQ3 2)))
private theorem c_15 : checkTwoVarTree true (196608) (950272) (65536) (32768) (884736) (409600) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_16 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (884736) (409600) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (196608) (983040) (65536) (65536) (884736) (409600) (32768) (16384) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 2))))
private theorem c_18 : checkTwoVarTree true (196608) (983040) (65536) (65536) (884736) (442368) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (196608) (983040) (65536) (65536) (884736) (425984) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX3 t_14 t_19
private theorem c_20 : checkTwoVarTree true (196608) (983040) (65536) (65536) (851968) (425984) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_14 c_19
private def t_21 : TwoVarTree := .splitX2 t_9 t_20
private theorem c_21 : checkTwoVarTree true (131072) (983040) (131072) (65536) (851968) (425984) (65536) (32768) t_21 = true := combine_splitX2 (by decide) c_9 c_20
private def t_22 : TwoVarTree := .splitY2 t_2 t_21
private theorem c_22 : checkTwoVarTree true (131072) (917504) (131072) (131072) (851968) (425984) (65536) (32768) t_22 = true := combine_splitY2 (by decide) c_2 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip))) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 4) .skip) (.splitX3 (.leaf ⟨112,0⟩ ⟨2,-15⟩ ⟨132,-96⟩ 3) (.leafQ3 3)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.leaf ⟨11,9⟩ ⟨0,0⟩ ⟨32,2⟩ 3) .skip)))) .skip))
private theorem c_23 : checkTwoVarTree true (131072) (851968) (131072) (65536) (851968) (491520) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 2))))
private theorem c_24 : checkTwoVarTree true (65536) (983040) (65536) (65536) (819200) (475136) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_25 : checkTwoVarTree true (65536) (983040) (65536) (65536) (819200) (507904) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (65536) (983040) (65536) (65536) (819200) (491520) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_27 : checkTwoVarTree true (65536) (983040) (65536) (65536) (884736) (475136) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 1))))
private theorem c_28 : checkTwoVarTree true (65536) (983040) (65536) (65536) (884736) (507904) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (65536) (983040) (65536) (65536) (884736) (491520) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX3 t_26 t_29
private theorem c_30 : checkTwoVarTree true (65536) (983040) (65536) (65536) (851968) (491520) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨22,21⟩ ⟨0,0⟩ ⟨74,8⟩ 3) (.leafQ3 2)) (.splitX3 (.leaf ⟨22,17⟩ ⟨0,0⟩ ⟨60,0⟩ 4) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_31 : checkTwoVarTree true (196608) (950272) (65536) (32768) (819200) (475136) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leaf ⟨22,11⟩ ⟨5,-9⟩ ⟨48,-6⟩ 4) (.leafQ3 4)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_32 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (819200) (475136) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (196608) (983040) (65536) (65536) (819200) (475136) (32768) (16384) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_34 : checkTwoVarTree true (196608) (950272) (65536) (32768) (819200) (507904) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_35 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (819200) (507904) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (196608) (983040) (65536) (65536) (819200) (507904) (32768) (16384) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitY3 t_33 t_36
private theorem c_37 : checkTwoVarTree true (196608) (983040) (65536) (65536) (819200) (491520) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_33 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_38 : checkTwoVarTree true (196608) (983040) (65536) (65536) (884736) (475136) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_39 : checkTwoVarTree true (196608) (983040) (65536) (65536) (884736) (507904) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (196608) (983040) (65536) (65536) (884736) (491520) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX3 t_37 t_40
private theorem c_41 : checkTwoVarTree true (196608) (983040) (65536) (65536) (851968) (491520) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_37 c_40
private def t_42 : TwoVarTree := .splitX2 t_30 t_41
private theorem c_42 : checkTwoVarTree true (131072) (983040) (131072) (65536) (851968) (491520) (65536) (32768) t_42 = true := combine_splitX2 (by decide) c_30 c_41
private def t_43 : TwoVarTree := .splitY2 t_23 t_42
private theorem c_43 : checkTwoVarTree true (131072) (917504) (131072) (131072) (851968) (491520) (65536) (32768) t_43 = true := combine_splitY2 (by decide) c_23 c_42
private def t_44 : TwoVarTree := .splitY3 t_22 t_43
private theorem c_44 : checkTwoVarTree true (131072) (917504) (131072) (131072) (851968) (458752) (65536) (65536) t_44 = true := combine_splitY3 (by decide) c_22 c_43
private def t_45 : TwoVarTree := .skip
private theorem c_45 : checkTwoVarTree true (131072) (851968) (131072) (65536) (983040) (425984) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 5))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 3)))) .skip)
private theorem c_46 : checkTwoVarTree true (65536) (983040) (65536) (65536) (983040) (425984) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_47 : checkTwoVarTree true (196608) (983040) (65536) (65536) (950272) (409600) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 1))))
private theorem c_48 : checkTwoVarTree true (196608) (983040) (65536) (65536) (950272) (442368) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (196608) (983040) (65536) (65536) (950272) (425984) (32768) (32768) t_49 = true := combine_splitY3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .skip
private theorem c_50 : checkTwoVarTree true (196608) (983040) (65536) (65536) (1015808) (425984) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (196608) (983040) (65536) (65536) (983040) (425984) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_46 t_51
private theorem c_52 : checkTwoVarTree true (131072) (983040) (131072) (65536) (983040) (425984) (65536) (32768) t_52 = true := combine_splitX2 (by decide) c_46 c_51
private def t_53 : TwoVarTree := .splitY2 t_45 t_52
private theorem c_53 : checkTwoVarTree true (131072) (917504) (131072) (131072) (983040) (425984) (65536) (32768) t_53 = true := combine_splitY2 (by decide) c_45 c_52
private def t_54 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2)))) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) .skip))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 6)))) .skip)))
private theorem c_54 : checkTwoVarTree true (131072) (917504) (131072) (131072) (983040) (491520) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (131072) (917504) (131072) (131072) (983040) (458752) (65536) (65536) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX3 t_44 t_55
private theorem c_56 : checkTwoVarTree true (131072) (917504) (131072) (131072) (917504) (458752) (131072) (65536) t_56 = true := combine_splitX3 (by decide) c_44 c_55

def s3_tree_319 : TwoVarTree := t_56
theorem s3_cert_319 : checkTwoVarTree true (131072) (917504) (131072) (131072) (917504) (458752) (131072) (65536) s3_tree_319 = true := c_56

end DualSmale
