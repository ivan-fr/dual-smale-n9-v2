import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 4)) (.leafQ3 4)))
private theorem c_0 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (163840) (933888) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 6) (.leafQ3 4)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,-124⟩ 3) (.leafQ3 6)))
private theorem c_1 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (163840) (933888) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (163840) (933888) (32768) (16384) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leafQ3 4)) (.leafQ3 7)) (.splitX2 .skip (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-2,29⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-4,29⟩ 3) .skip)) (.leafQ3 3)) (.leafQ3 3))))
private theorem c_3 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (163840) (933888) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨188,16⟩ 5)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_4 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (163840) (933888) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (163840) (933888) (32768) (16384) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (163840) (933888) (32768) (16384) t_6 = true := combine_splitY2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 4)) (.splitX3 (.leafQ3 4) (.leafQ3 8)))
private theorem c_7 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (163840) (966656) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨154,-26⟩ 8) (.splitX2 .skip (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.leafQ3 4))) (.splitY3 (.leafQ3 4) (.leaf ⟨3,5⟩ ⟨1,-1⟩ ⟨214,-78⟩ 3))) (.splitX3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_8 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (163840) (966656) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (163840) (966656) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY3 t_6 t_9
private theorem c_10 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (163840) (950272) (32768) (32768) t_10 = true := combine_splitY3 (by decide) c_6 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨10,31⟩ ⟨0,0⟩ ⟨64,0⟩ 7) (.leafQ3 7)) (.splitY3 (.leaf ⟨0,3⟩ ⟨1,0⟩ ⟨138,6⟩ 4) (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.leafQ3 4))))
private theorem c_11 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (229376) (933888) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨160,2⟩ 5) (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨176,0⟩ 6) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨154,22⟩ 4))) (.splitY3 (.leaf ⟨0,3⟩ ⟨1,0⟩ ⟨152,30⟩ 4) (.leaf ⟨-1,6⟩ ⟨1,-1⟩ ⟨178,8⟩ 5)))
private theorem c_12 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (229376) (933888) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (229376) (933888) (32768) (16384) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 4)) (.leafQ3 4)))
private theorem c_14 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (229376) (933888) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,6⟩ ⟨1,-1⟩ ⟨184,-16⟩ 3) (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨180,0⟩ 3)) (.leaf ⟨-1,6⟩ ⟨1,-1⟩ ⟨174,16⟩ 4)) (.leaf ⟨-1,7⟩ ⟨1,0⟩ ⟨160,38⟩ 3)))
private theorem c_15 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (229376) (933888) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (229376) (933888) (32768) (16384) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY2 t_13 t_16
private theorem c_17 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (229376) (933888) (32768) (16384) t_17 = true := combine_splitY2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leaf ⟨2,3⟩ ⟨1,-2⟩ ⟨210,-44⟩ 5) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨106,6⟩ 5))) (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨140,10⟩ 5) (.leaf ⟨-2,7⟩ ⟨1,0⟩ ⟨192,58⟩ 3))))
private theorem c_18 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (229376) (966656) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.splitX3 (.leafQ3 4) (.leafQ3 6)))
private theorem c_19 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (229376) (966656) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (229376) (966656) (32768) (16384) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY3 t_17 t_20
private theorem c_21 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (229376) (950272) (32768) (32768) t_21 = true := combine_splitY3 (by decide) c_17 c_20
private def t_22 : TwoVarTree := .splitX3 t_10 t_21
private theorem c_22 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (196608) (950272) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_10 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨216,24⟩ 5) (.leafQ3 4)) (.leafQ3 4)) (.leafQ3 5)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,-124⟩ 2) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leafQ3 4)))) .skip)
private theorem c_23 : checkTwoVarTree true (-851968) (294912) (65536) (32768) (163840) (933888) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,-124⟩ 6) (.leafQ3 4))) (.splitX3 (.splitY3 (.leafQ3 7) .skip) (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip)))
private theorem c_24 : checkTwoVarTree true (-851968) (360448) (65536) (32768) (163840) (933888) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (163840) (933888) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 6) (.splitY3 (.leafQ3 5) .skip)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) .skip))
private theorem c_26 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (163840) (966656) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (163840) (950272) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨22,61⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip) (.splitX2 (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨138,18⟩ 4) (.leaf ⟨23,61⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.splitX2 (.leafQ3 3) .skip))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨160,16⟩ 4) .skip) (.splitX2 (.leaf ⟨-1,5⟩ ⟨1,-1⟩ ⟨182,16⟩ 3) .skip)) (.leaf ⟨-1,8⟩ ⟨1,0⟩ ⟨192,40⟩ 3))) .skip)
private theorem c_28 : checkTwoVarTree true (-851968) (294912) (65536) (32768) (229376) (933888) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨23,62⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 4)) (.leafQ3 6))
private theorem c_29 : checkTwoVarTree true (-884736) (360448) (32768) (32768) (212992) (933888) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨150,32⟩ 7) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨182,40⟩ 5)) (.splitX2 (.leaf ⟨1,3⟩ ⟨0,-1⟩ ⟨92,-40⟩ 3) (.leafQ3 3))) (.splitY2 (.leafQ3 6) (.leafQ3 3)))
private theorem c_30 : checkTwoVarTree true (-884736) (360448) (32768) (32768) (245760) (933888) (16384) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-884736) (360448) (32768) (32768) (229376) (933888) (32768) (16384) t_31 = true := combine_splitX3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)) .skip) .skip)
private theorem c_32 : checkTwoVarTree true (-819200) (360448) (32768) (32768) (229376) (933888) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-851968) (360448) (65536) (32768) (229376) (933888) (32768) (16384) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY2 t_28 t_33
private theorem c_34 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (229376) (933888) (32768) (16384) t_34 = true := combine_splitY2 (by decide) c_28 c_33
private def t_35 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 7) (.splitY3 (.leafQ3 4) (.leaf ⟨-1,4⟩ ⟨1,0⟩ ⟨188,56⟩ 3))) .skip))
private theorem c_35 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (229376) (966656) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (229376) (950272) (32768) (32768) t_36 = true := combine_splitY3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX3 t_27 t_36
private theorem c_37 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (196608) (950272) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_27 c_36
private def t_38 : TwoVarTree := .splitX2 t_22 t_37
private theorem c_38 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (196608) (950272) (65536) (32768) t_38 = true := combine_splitX2 (by decide) c_22 c_37
private def t_39 : TwoVarTree := .skip
private theorem c_39 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (163840) (933888) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨5,-13⟩ ⟨208,76⟩ 4)) (.splitX2 (.splitX3 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨6,-15⟩ ⟨32,0⟩ 3)) (.leafQ3 4))) (.splitY2 (.leaf ⟨2,5⟩ ⟨1,-1⟩ ⟨196,-40⟩ 8) (.splitX2 (.leaf ⟨2,3⟩ ⟨1,-2⟩ ⟨218,-42⟩ 3) (.leaf ⟨2,5⟩ ⟨1,-1⟩ ⟨196,-42⟩ 5))))
private theorem c_40 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (147456) (933888) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.leaf ⟨2,3⟩ ⟨0,-5⟩ ⟨218,-18⟩ 6) (.leafQ3 5))
private theorem c_41 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (180224) (933888) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (163840) (933888) (32768) (16384) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (163840) (933888) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (-1015808) (491520) (32768) (32768) (163840) (933888) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨0,-65⟩ ⟨128,0⟩ 3) (.leaf ⟨1,1⟩ ⟨-3,-7⟩ ⟨138,-32⟩ 3))) (.splitX2 .skip (.leaf ⟨-2,0⟩ ⟨42,-2⟩ ⟨3,94⟩ 5))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨-1,-8⟩ ⟨162,-28⟩ 4)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,-65⟩ ⟨142,8⟩ 4))))
private theorem c_45 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (147456) (933888) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨5,-67⟩ ⟨128,0⟩ 2)))) (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.leafQ3 4))))
private theorem c_46 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (180224) (933888) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (163840) (933888) (32768) (16384) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_44 t_47
private theorem c_48 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (163840) (933888) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitY2 t_43 t_48
private theorem c_49 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (163840) (933888) (32768) (16384) t_49 = true := combine_splitY2 (by decide) c_43 c_48
private def t_50 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.leafQ3 5)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_50 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (163840) (966656) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨-1,-8⟩ ⟨176,-22⟩ 5) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨1,-4⟩ ⟨180,4⟩ 4))) (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨78,26⟩ 6))) (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 .skip (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.splitX2 .skip (.leafQ3 3))))))
private theorem c_51 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (163840) (966656) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (163840) (966656) (32768) (16384) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY3 t_49 t_52
private theorem c_53 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (163840) (950272) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_49 c_52
private def t_54 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨168,0⟩ 4) (.leafQ3 3))))
private theorem c_54 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (229376) (933888) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 .skip (.leafQ3 3))) (.splitY2 (.leaf ⟨-1,4⟩ ⟨2,-4⟩ ⟨218,76⟩ 5) (.leaf ⟨-1,5⟩ ⟨2,-3⟩ ⟨218,64⟩ 4))) (.splitY3 (.leafQ3 7) (.leafQ3 4))))
private theorem c_55 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (229376) (933888) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (229376) (933888) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 4)) (.leafQ3 5))))
private theorem c_57 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (229376) (966656) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (229376) (950272) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX3 t_53 t_58
private theorem c_59 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (196608) (950272) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_53 c_58
private def t_60 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 6)) (.splitX3 (.leafQ3 5) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_60 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (163840) (933888) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-8⟩ ⟨176,12⟩ 4) (.leafQ3 3))) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-4⟩ ⟨200,14⟩ 4) (.splitX2 (.leafQ3 4) (.leafQ3 3))))
private theorem c_61 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (147456) (933888) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨98,60⟩ 5) (.leafQ3 5)) (.leafQ3 4))
private theorem c_62 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (180224) (933888) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (163840) (933888) (32768) (16384) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX3 (.leafQ3 4) (.leafQ3 4))
private theorem c_64 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (163840) (933888) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (163840) (933888) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY2 t_60 t_65
private theorem c_66 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (163840) (933888) (32768) (16384) t_66 = true := combine_splitY2 (by decide) c_60 c_65
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_67 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (163840) (966656) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨100,72⟩ 6) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨122,74⟩ 6)) (.leafQ3 5)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_68 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (163840) (966656) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (163840) (966656) (32768) (16384) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY3 t_66 t_69
private theorem c_70 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (163840) (950272) (32768) (32768) t_70 = true := combine_splitY3 (by decide) c_66 c_69
private def t_71 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨4,7⟩ ⟨0,-1⟩ ⟨132,-80⟩ 4)) (.splitY3 (.leafQ3 7) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 7) (.leafQ3 3)) (.splitY3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨184,76⟩ 6) (.leafQ3 4))))
private theorem c_71 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (229376) (933888) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 7) (.leafQ3 5)) (.splitX3 (.leafQ3 4) (.splitY3 (.leafQ3 3) (.leaf ⟨-2,3⟩ ⟨1,-2⟩ ⟨202,88⟩ 6))))
private theorem c_72 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (229376) (933888) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (229376) (933888) (32768) (16384) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_74 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (229376) (966656) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (229376) (950272) (32768) (32768) t_75 = true := combine_splitY3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitX3 t_70 t_75
private theorem c_76 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (196608) (950272) (65536) (32768) t_76 = true := combine_splitX3 (by decide) c_70 c_75
private def t_77 : TwoVarTree := .splitX2 t_59 t_76
private theorem c_77 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (196608) (950272) (65536) (32768) t_77 = true := combine_splitX2 (by decide) c_59 c_76
private def t_78 : TwoVarTree := .splitY2 t_38 t_77
private theorem c_78 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (196608) (950272) (65536) (32768) t_78 = true := combine_splitY2 (by decide) c_38 c_77
private def t_79 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_79 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (163840) (999424) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨1,2⟩ ⟨0,-3⟩ ⟨142,-18⟩ 3)) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_80 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (163840) (999424) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (163840) (999424) (32768) (16384) t_81 = true := combine_splitY2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨168,-8⟩ 5) (.leafQ3 2)) (.leafQ3 5)) (.splitX2 (.splitX3 (.leafQ3 4) (.leaf ⟨2,3⟩ ⟨0,-1⟩ ⟨180,-90⟩ 4)) (.leafQ3 4)))
private theorem c_82 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (163840) (1032192) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (163840) (1015808) (32768) (32768) t_83 = true := combine_splitY3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 4))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_84 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (229376) (999424) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.splitX3 (.leafQ3 3) .skip)) (.splitX2 (.leafQ3 4) (.leafQ3 4)))
private theorem c_85 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (229376) (1032192) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (229376) (1015808) (32768) (32768) t_86 = true := combine_splitY3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitX3 t_83 t_86
private theorem c_87 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (196608) (1015808) (65536) (32768) t_87 = true := combine_splitX3 (by decide) c_83 c_86
private def t_88 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip)) .skip) .skip)
private theorem c_88 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (196608) (1015808) (65536) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (196608) (1015808) (65536) (32768) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 5) (.leafQ3 3))) (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨1,-15⟩ ⟨144,48⟩ 5))) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨120,72⟩ 4) (.leafQ3 5))) (.splitY3 (.leafQ3 6) (.leafQ3 3)))))
private theorem c_90 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (163840) (999424) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨192,-72⟩ 4))) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨120,48⟩ 5) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨168,66⟩ 4)) (.leafQ3 4))))
private theorem c_91 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (163840) (1032192) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (163840) (1015808) (32768) (32768) t_92 = true := combine_splitY3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 .skip (.splitX3 (.leafQ3 4) (.leafQ3 3)))) (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.splitX2 .skip (.splitX3 (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨218,-90⟩ 4) (.leafQ3 3)))))
private theorem c_93 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (229376) (1015808) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (196608) (1015808) (65536) (32768) t_94 = true := combine_splitX3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 6) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨170,74⟩ 4) (.leafQ3 3)) (.leafQ3 4))) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip)))
private theorem c_95 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (163840) (1015808) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitX2 (.leafQ3 6) .skip)) (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)))
private theorem c_96 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (229376) (1015808) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (196608) (1015808) (65536) (32768) t_97 = true := combine_splitX3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitX2 t_94 t_97
private theorem c_98 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (196608) (1015808) (65536) (32768) t_98 = true := combine_splitX2 (by decide) c_94 c_97
private def t_99 : TwoVarTree := .splitY2 t_89 t_98
private theorem c_99 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (196608) (1015808) (65536) (32768) t_99 = true := combine_splitY2 (by decide) c_89 c_98
private def t_100 : TwoVarTree := .splitY3 t_78 t_99
private theorem c_100 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (196608) (983040) (65536) (65536) t_100 = true := combine_splitY3 (by decide) c_78 c_99

def s3_tree_26 : TwoVarTree := t_100
theorem s3_cert_26 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (196608) (983040) (65536) (65536) s3_tree_26 = true := c_100

end DualSmale
