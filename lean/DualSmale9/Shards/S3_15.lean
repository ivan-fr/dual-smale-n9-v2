import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨10,-89⟩ ⟨132,-4⟩ 5))) (.splitY2 (.splitX2 .skip (.leaf ⟨0,-1⟩ ⟨3,-46⟩ ⟨176,-32⟩ 3)) (.splitX2 .skip (.leaf ⟨0,-1⟩ ⟨7,-52⟩ ⟨178,-26⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨126,0⟩ 5))) (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨4,-20⟩ ⟨128,-8⟩ 5) (.leaf ⟨1,0⟩ ⟨2,-4⟩ ⟨128,0⟩ 5)))))
private theorem c_0 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-229376) (933888) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))))
private theorem c_1 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-229376) (933888) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-229376) (933888) (32768) (16384) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨29,-87⟩ ⟨128,8⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨7,-18⟩ ⟨158,0⟩ 3) (.leaf ⟨1,0⟩ ⟨7,-14⟩ ⟨146,0⟩ 3)))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨29,-108⟩ ⟨144,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨5,-88⟩ ⟨128,-32⟩ 3))))
private theorem c_3 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-245760) (933888) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨27,151⟩ 3) (.leaf ⟨1,0⟩ ⟨4,-9⟩ ⟨132,0⟩ 5))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨112,-2⟩ ⟨31,140⟩ 3) (.leaf ⟨1,0⟩ ⟨10,-16⟩ ⟨138,2⟩ 4))))
private theorem c_4 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-212992) (933888) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-229376) (933888) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))))
private theorem c_6 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-229376) (933888) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-229376) (933888) (32768) (16384) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_2 t_7
private theorem c_8 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-229376) (933888) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨138,-4⟩ 5)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 8)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨142,0⟩ 4)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨140,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)))
private theorem c_9 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-229376) (966656) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_10 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-229376) (966656) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-229376) (966656) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,-1⟩ ⟨10,-45⟩ ⟨184,-42⟩ 3)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 7))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨7,-12⟩ ⟨148,0⟩ 4)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨9,-16⟩ ⟨148,-4⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))))
private theorem c_12 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-229376) (966656) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_13 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-229376) (966656) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-229376) (966656) (32768) (16384) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-229376) (966656) (32768) (16384) t_15 = true := combine_splitY2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitY3 t_8 t_15
private theorem c_16 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-229376) (950272) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_8 c_15
private def t_17 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨26,-81⟩ ⟨112,16⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨128,-8⟩ 6)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨1,-5⟩ ⟨136,-4⟩ 6)))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨1,-5⟩ ⟨130,-4⟩ 5))))) (.leaf ⟨68,11⟩ ⟨0,1⟩ ⟨-1,-3⟩ 3))
private theorem c_17 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-163840) (933888) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨104,6⟩ ⟨3,128⟩ 3) (.leaf ⟨1,0⟩ ⟨5,-11⟩ ⟨144,0⟩ 6))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨25,-107⟩ ⟨128,8⟩ 3) (.leaf ⟨1,0⟩ ⟨7,-17⟩ ⟨142,-2⟩ 5)))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨26,1⟩ ⟨2,32⟩ 3) (.leaf ⟨1,0⟩ ⟨3,-8⟩ ⟨130,-4⟩ 4))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨18,127⟩ 3) (.leaf ⟨1,0⟩ ⟨5,-15⟩ ⟨132,-10⟩ 4)))))
private theorem c_18 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-163840) (933888) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_19 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-163840) (933888) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-163840) (933888) (32768) (16384) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_17 t_20
private theorem c_21 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-163840) (933888) (32768) (16384) t_21 = true := combine_splitY2 (by decide) c_17 c_20
private def t_22 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨2,-8⟩ ⟨144,-16⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨144,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨152,0⟩ 6) (.leaf ⟨1,0⟩ ⟨1,-3⟩ ⟨152,0⟩ 7))))
private theorem c_22 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-163840) (966656) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨1,-1⟩ ⟨154,-16⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY2 (.leaf ⟨1,0⟩ ⟨1,-1⟩ ⟨170,-16⟩ 5) (.leaf ⟨1,0⟩ ⟨1,-1⟩ ⟨156,-32⟩ 5)))
private theorem c_23 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-180224) (966656) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨146,-16⟩ 4) (.leaf ⟨1,0⟩ ⟨-3,-13⟩ ⟨192,-38⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨144,-16⟩ 4) (.leaf ⟨1,0⟩ ⟨0,-7⟩ ⟨162,-32⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨2,-4⟩ ⟨200,30⟩ 4) (.leaf ⟨1,0⟩ ⟨5,-7⟩ ⟨206,32⟩ 5)))
private theorem c_24 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-147456) (966656) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-163840) (966656) (32768) (16384) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-163840) (966656) (32768) (16384) t_26 = true := combine_splitX2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨144,-6⟩ 6)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨8,-16⟩ ⟨164,4⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨3,-8⟩ ⟨146,0⟩ 4)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨4,-13⟩ ⟨144,-10⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)))
private theorem c_27 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-163840) (966656) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨1,-3⟩ ⟨154,-16⟩ 6) (.leaf ⟨1,0⟩ ⟨2,-7⟩ ⟨164,-8⟩ 7)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 8)))
private theorem c_28 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-163840) (966656) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-163840) (966656) (32768) (16384) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY2 t_26 t_29
private theorem c_30 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-163840) (966656) (32768) (16384) t_30 = true := combine_splitY2 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitY3 t_21 t_30
private theorem c_31 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-163840) (950272) (32768) (32768) t_31 = true := combine_splitY3 (by decide) c_21 c_30
private def t_32 : TwoVarTree := .splitX3 t_16 t_31
private theorem c_32 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-196608) (950272) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_16 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) (.leaf ⟨66,7⟩ ⟨0,1⟩ ⟨-1,-2⟩ 4)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨65,-2⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 7))) (.splitX3 .skip (.leafQ3 3))))
private theorem c_33 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-229376) (933888) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 6)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨218,-26⟩ 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨4,-4⟩ ⟨218,6⟩ 4))) .skip))
private theorem c_34 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-229376) (966656) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-229376) (950272) (32768) (32768) t_35 = true := combine_splitY3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨62,7⟩ ⟨0,1⟩ ⟨-2,-2⟩ 3) (.leaf ⟨62,6⟩ ⟨0,1⟩ ⟨-2,-2⟩ 2)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨62,0⟩ ⟨0,1⟩ ⟨-1,-2⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨1,-3⟩ ⟨170,-32⟩ 6) (.leaf ⟨1,0⟩ ⟨6,-7⟩ ⟨204,16⟩ 8))) (.leaf ⟨65,2⟩ ⟨0,1⟩ ⟨0,0⟩ 5)) (.splitX3 (.leafQ3 3) (.leafQ3 4))))
private theorem c_36 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-163840) (933888) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨214,12⟩ 6) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨218,22⟩ 5) .skip)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨1,-1⟩ ⟨188,-28⟩ 6) (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨218,6⟩ 4)) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨2,-2⟩ ⟨218,8⟩ 5) (.leaf ⟨1,0⟩ ⟨0,-9⟩ ⟨182,-56⟩ 6)) (.leaf ⟨1,0⟩ ⟨2,-2⟩ ⟨218,6⟩ 5))) .skip))
private theorem c_37 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-163840) (966656) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-163840) (950272) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX3 t_35 t_38
private theorem c_39 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-196608) (950272) (65536) (32768) t_39 = true := combine_splitX3 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitX2 t_32 t_39
private theorem c_40 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-196608) (950272) (65536) (32768) t_40 = true := combine_splitX2 (by decide) c_32 c_39
private def t_41 : TwoVarTree := .skip
private theorem c_41 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (-229376) (933888) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨16,-27⟩ ⟨178,18⟩ 4) (.leaf ⟨1,0⟩ ⟨8,-15⟩ ⟨150,-18⟩ 5)) (.splitX2 (.leaf ⟨1,0⟩ ⟨16,-26⟩ ⟨150,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨10,-21⟩ ⟨162,-16⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitX2 (.leaf ⟨1,0⟩ ⟨16,-25⟩ ⟨176,0⟩ 4) (.leaf ⟨1,0⟩ ⟨8,-19⟩ ⟨184,-24⟩ 5))))
private theorem c_42 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-245760) (933888) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨7,-19⟩ ⟨136,-12⟩ 5) (.leaf ⟨1,0⟩ ⟨8,-16⟩ ⟨156,-4⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨15,-23⟩ ⟨148,2⟩ 4) (.leaf ⟨1,0⟩ ⟨8,-19⟩ ⟨152,-16⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitX2 (.leaf ⟨1,0⟩ ⟨16,-23⟩ ⟨168,12⟩ 4) (.leaf ⟨1,0⟩ ⟨8,-19⟩ ⟨168,-16⟩ 4))))
private theorem c_43 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-212992) (933888) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-229376) (933888) (32768) (16384) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_41 t_44
private theorem c_45 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-229376) (933888) (32768) (16384) t_45 = true := combine_splitX2 (by decide) c_41 c_44
private def t_46 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_46 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-229376) (966656) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-229376) (950272) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .skip
private theorem c_48 : checkTwoVarTree true (-1015808) (491520) (32768) (32768) (-229376) (950272) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨28,-29⟩ ⟨216,36⟩ 4)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨48,4⟩ ⟨29,75⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨18,-26⟩ ⟨214,-2⟩ 4)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨18,-29⟩ ⟨186,-24⟩ 3)))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨17,-24⟩ ⟨170,2⟩ 4)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨17,-38⟩ ⟨64,4⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨10,-27⟩ ⟨182,-16⟩ 3)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨17,-30⟩ ⟨188,-12⟩ 3)))))
private theorem c_49 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-229376) (933888) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_50 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-229376) (966656) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-229376) (950272) (32768) (32768) t_51 = true := combine_splitY3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_48 t_51
private theorem c_52 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (-229376) (950272) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := .splitY2 t_47 t_52
private theorem c_53 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-229376) (950272) (32768) (32768) t_53 = true := combine_splitY2 (by decide) c_47 c_52
private def t_54 : TwoVarTree := .skip
private theorem c_54 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (-163840) (933888) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨19,62⟩ 3) (.leaf ⟨1,0⟩ ⟨8,-19⟩ ⟨156,-8⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leaf ⟨1,0⟩ ⟨7,-19⟩ ⟨152,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨8,-14⟩ ⟨160,-16⟩ 4))))
private theorem c_55 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-180224) (933888) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)))
private theorem c_56 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-147456) (933888) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-163840) (933888) (32768) (16384) t_57 = true := combine_splitX3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX2 t_54 t_57
private theorem c_58 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-163840) (933888) (32768) (16384) t_58 = true := combine_splitX2 (by decide) c_54 c_57
private def t_59 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))))
private theorem c_59 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-163840) (966656) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-163840) (950272) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .skip
private theorem c_61 : checkTwoVarTree true (-1015808) (491520) (32768) (32768) (-163840) (950272) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨10,-27⟩ ⟨156,-16⟩ 4)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨56,155⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨8,-19⟩ ⟨154,-24⟩ 4)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨16,-30⟩ ⟨188,0⟩ 4)))) (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨11,-19⟩ ⟨152,-4⟩ 4)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨8,-19⟩ ⟨162,-16⟩ 4))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨43,-84⟩ ⟨128,16⟩ 3) (.leaf ⟨1,0⟩ ⟨16,-23⟩ ⟨176,10⟩ 4)))))
private theorem c_62 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-163840) (933888) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_63 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-163840) (966656) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-163840) (950272) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX2 t_61 t_64
private theorem c_65 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (-163840) (950272) (32768) (32768) t_65 = true := combine_splitX2 (by decide) c_61 c_64
private def t_66 : TwoVarTree := .splitY2 t_60 t_65
private theorem c_66 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-163840) (950272) (32768) (32768) t_66 = true := combine_splitY2 (by decide) c_60 c_65
private def t_67 : TwoVarTree := .splitX3 t_53 t_66
private theorem c_67 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-196608) (950272) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_53 c_66
private def t_68 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.leafQ3 3) (.leafQ3 4)))
private theorem c_68 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (-229376) (933888) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.leafQ3 3) (.leafQ3 4)))
private theorem c_69 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (-229376) (933888) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-229376) (933888) (32768) (16384) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leafQ3 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨5,-9⟩ ⟨218,-34⟩ 8))) .skip)
private theorem c_71 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (-229376) (966656) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-13⟩ ⟨218,-36⟩ 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨13,-13⟩ ⟨218,24⟩ 6))) (.splitX3 (.leafQ3 2) (.leafQ3 3)))
private theorem c_72 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (-229376) (966656) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-229376) (966656) (32768) (16384) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY3 t_70 t_73
private theorem c_74 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-229376) (950272) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_70 c_73
private def t_75 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨62,5⟩ ⟨0,1⟩ ⟨-2,-3⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.leaf ⟨64,5⟩ ⟨0,1⟩ ⟨-2,-3⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨180,-16⟩ 7) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))) (.splitX3 (.leafQ3 5) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_75 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (-163840) (933888) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)))
private theorem c_76 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (-163840) (933888) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.leaf ⟨1,0⟩ ⟨6,-7⟩ ⟨218,-12⟩ 4)) (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨1,0⟩ ⟨9,-10⟩ ⟨218,14⟩ 5)) (.leafQ3 4)))
private theorem c_77 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (-163840) (933888) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (-163840) (933888) (32768) (16384) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-163840) (933888) (32768) (16384) t_79 = true := combine_splitY2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨2,-5⟩ ⟨154,-42⟩ 6) (.splitY2 (.leafQ3 3) (.leafQ3 4))) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨4,-8⟩ ⟨204,-16⟩ 5) (.leaf ⟨1,0⟩ ⟨3,-7⟩ ⟨190,-32⟩ 5)) (.splitY2 (.leafQ3 4) (.leafQ3 7))))
private theorem c_80 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (-163840) (966656) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX3 (.leafQ3 3) (.leafQ3 3))
private theorem c_81 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (-163840) (966656) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (-163840) (966656) (32768) (16384) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨10,-13⟩ ⟨218,4⟩ 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨2,-7⟩ ⟨212,-40⟩ 5) (.splitX2 (.leaf ⟨1,1⟩ ⟨5,-11⟩ ⟨134,0⟩ 5) (.leaf ⟨1,1⟩ ⟨6,-8⟩ ⟨178,0⟩ 5))))) (.splitX3 (.leafQ3 3) (.leafQ3 4)))
private theorem c_83 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (-163840) (966656) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-163840) (966656) (32768) (16384) t_84 = true := combine_splitY2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitY3 t_79 t_84
private theorem c_85 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-163840) (950272) (32768) (32768) t_85 = true := combine_splitY3 (by decide) c_79 c_84
private def t_86 : TwoVarTree := .splitX3 t_74 t_85
private theorem c_86 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-196608) (950272) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_74 c_85
private def t_87 : TwoVarTree := .splitX2 t_67 t_86
private theorem c_87 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-196608) (950272) (65536) (32768) t_87 = true := combine_splitX2 (by decide) c_67 c_86
private def t_88 : TwoVarTree := .splitY2 t_40 t_87
private theorem c_88 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-196608) (950272) (65536) (32768) t_88 = true := combine_splitY2 (by decide) c_40 c_87
private def t_89 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨2,-4⟩ ⟨218,-10⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,-2⟩ ⟨194,-52⟩ 8))))
private theorem c_89 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-229376) (999424) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨186,-48⟩ 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨192,-48⟩ 6))))
private theorem c_90 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-229376) (999424) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-229376) (999424) (32768) (16384) t_91 = true := combine_splitY2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨1,-3⟩ ⟨218,-26⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨218,6⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨5,-9⟩ ⟨216,-28⟩ 7) .skip)) (.splitX3 (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨218,-42⟩ 4) (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨218,-42⟩ 5))))
private theorem c_92 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-229376) (1032192) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-229376) (1015808) (32768) (32768) t_93 = true := combine_splitY3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨156,-32⟩ 7)))
private theorem c_94 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-163840) (999424) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨1,-1⟩ ⟨174,-32⟩ 5) (.leaf ⟨1,0⟩ ⟨1,-1⟩ ⟨176,-48⟩ 5)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨2,-2⟩ ⟨204,24⟩ 3) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨128,0⟩ 6)) (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-5⟩ ⟨144,16⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨126,0⟩ 6))) (.splitY2 (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨154,-42⟩ 3) (.leafQ3 6))))
private theorem c_95 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-163840) (999424) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-163840) (999424) (32768) (16384) t_96 = true := combine_splitX2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_97 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-163840) (999424) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,-4⟩ ⟨180,-56⟩ 7)) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨6,-7⟩ ⟨218,32⟩ 4) (.leaf ⟨1,0⟩ ⟨5,-7⟩ ⟨214,18⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨4,-5⟩ ⟨218,18⟩ 3) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨144,0⟩ 5)) (.splitX2 (.leaf ⟨1,1⟩ ⟨2,-4⟩ ⟨160,16⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨148,0⟩ 5)))))
private theorem c_98 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-163840) (999424) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-163840) (999424) (32768) (16384) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY2 t_96 t_99
private theorem c_100 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-163840) (999424) (32768) (16384) t_100 = true := combine_splitY2 (by decide) c_96 c_99
private def t_101 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,-1⟩ ⟨3,-20⟩ ⟨218,-18⟩ 2)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨138,8⟩ 6))) (.leaf ⟨1,0⟩ ⟨0,-2⟩ ⟨218,-18⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨218,-10⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨154,-34⟩ 4)))
private theorem c_101 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-163840) (1032192) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-8⟩ ⟨184,-32⟩ 8) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6))) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 5)) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨196,-16⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨218,-10⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨176,-16⟩ 5))))
private theorem c_102 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-163840) (1032192) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-163840) (1032192) (32768) (16384) t_103 = true := combine_splitY2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitY3 t_100 t_103
private theorem c_104 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-163840) (1015808) (32768) (32768) t_104 = true := combine_splitY3 (by decide) c_100 c_103
private def t_105 : TwoVarTree := .splitX3 t_93 t_104
private theorem c_105 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-196608) (1015808) (65536) (32768) t_105 = true := combine_splitX3 (by decide) c_93 c_104
private def t_106 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) .skip)) .skip))
private theorem c_106 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-196608) (1015808) (65536) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-196608) (1015808) (65536) (32768) t_107 = true := combine_splitX2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-14⟩ ⟨218,2⟩ 5)))) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))))
private theorem c_108 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-229376) (999424) (32768) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨2,-5⟩ ⟨218,-82⟩ 4) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨218,-34⟩ 3) (.leaf ⟨1,0⟩ ⟨2,-5⟩ ⟨218,-74⟩ 3)) (.leaf ⟨1,0⟩ ⟨10,-15⟩ ⟨218,8⟩ 3)) .skip))) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨7,-19⟩ ⟨218,-74⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨9,-18⟩ ⟨218,-38⟩ 4))))
private theorem c_109 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-229376) (1032192) (32768) (16384) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY3 t_108 t_109
private theorem c_110 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-229376) (1015808) (32768) (32768) t_110 = true := combine_splitY3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨3,-7⟩ ⟨184,-48⟩ 7))))
private theorem c_111 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-163840) (999424) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.leaf ⟨1,0⟩ ⟨15,-21⟩ ⟨218,12⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨130,0⟩ 6)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6))))))
private theorem c_112 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (-163840) (999424) (32768) (16384) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-163840) (999424) (32768) (16384) t_113 = true := combine_splitY2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨2,-5⟩ ⟨218,-56⟩ 5) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨160,-16⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.leaf ⟨1,0⟩ ⟨3,-9⟩ ⟨202,-58⟩ 4)) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨178,-16⟩ 5))))
private theorem c_114 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-163840) (1032192) (32768) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨218,-34⟩ 3)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨7,-16⟩ ⟨218,-58⟩ 3))) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨162,-16⟩ 6)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨1,-7⟩ ⟨210,-68⟩ 3)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨2,-13⟩ ⟨212,-72⟩ 3))) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_115 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (-163840) (1032192) (32768) (16384) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitY2 t_114 t_115
private theorem c_116 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-163840) (1032192) (32768) (16384) t_116 = true := combine_splitY2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := .splitY3 t_113 t_116
private theorem c_117 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-163840) (1015808) (32768) (32768) t_117 = true := combine_splitY3 (by decide) c_113 c_116
private def t_118 : TwoVarTree := .splitX3 t_110 t_117
private theorem c_118 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-196608) (1015808) (65536) (32768) t_118 = true := combine_splitX3 (by decide) c_110 c_117
private def t_119 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 6)) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) .skip)))
private theorem c_119 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-229376) (1015808) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) (.splitY3 (.leaf ⟨1,0⟩ ⟨3,-5⟩ ⟨218,-2⟩ 4) (.leaf ⟨1,0⟩ ⟨5,-6⟩ ⟨218,14⟩ 3))) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 6) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.leaf ⟨1,0⟩ ⟨5,-9⟩ ⟨218,-34⟩ 5) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.leafQ3 5)))
private theorem c_120 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-163840) (999424) (32768) (16384) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨3,-6⟩ ⟨218,-42⟩ 4) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) .skip))
private theorem c_121 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-163840) (1032192) (32768) (16384) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitY3 t_120 t_121
private theorem c_122 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-163840) (1015808) (32768) (32768) t_122 = true := combine_splitY3 (by decide) c_120 c_121
private def t_123 : TwoVarTree := .splitX3 t_119 t_122
private theorem c_123 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-196608) (1015808) (65536) (32768) t_123 = true := combine_splitX3 (by decide) c_119 c_122
private def t_124 : TwoVarTree := .splitX2 t_118 t_123
private theorem c_124 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-196608) (1015808) (65536) (32768) t_124 = true := combine_splitX2 (by decide) c_118 c_123
private def t_125 : TwoVarTree := .splitY2 t_107 t_124
private theorem c_125 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-196608) (1015808) (65536) (32768) t_125 = true := combine_splitY2 (by decide) c_107 c_124
private def t_126 : TwoVarTree := .splitY3 t_88 t_125
private theorem c_126 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-196608) (983040) (65536) (65536) t_126 = true := combine_splitY3 (by decide) c_88 c_125

def s3_tree_15 : TwoVarTree := t_126
theorem s3_cert_15 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-196608) (983040) (65536) (65536) s3_tree_15 = true := c_126

end DualSmale
