import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨124,2⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨120,0⟩ 4))))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨112,8⟩ 5))) (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,14⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,4⟩ 4))))))))
private theorem c_0 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-1015808) (-245760) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨178,32⟩ ⟨1,1⟩ 4))))))))
private theorem c_1 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-1015808) (-212992) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-1032192) (-212992) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨154,32⟩ ⟨1,1⟩ 5)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨172,16⟩ ⟨1,1⟩ 4)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨172,16⟩ ⟨1,1⟩ 4)) (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨164,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨158,32⟩ ⟨1,1⟩ 4))))))
private theorem c_3 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-999424) (-221184) (16384) (8192) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨182,32⟩ ⟨1,1⟩ 4)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨168,32⟩ ⟨1,1⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨168,16⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨168,32⟩ ⟨1,1⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨154,32⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨174,32⟩ ⟨1,1⟩ 4))))))
private theorem c_4 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-999424) (-204800) (16384) (8192) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-999424) (-212992) (16384) (16384) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX3 t_2 t_5
private theorem c_6 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-1015808) (-212992) (32768) (16384) t_6 = true := combine_splitX3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitX2 t_1 t_6
private theorem c_7 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-1015808) (-212992) (32768) (16384) t_7 = true := combine_splitX2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .splitY3 t_0 t_7
private theorem c_8 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-1015808) (-229376) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_0 c_7
private def t_9 : TwoVarTree := (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_9 : checkTwoVarTree false (163840) (933888) (32768) (16384) (-950272) (-245760) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.leaf ⟨160,10⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)
private theorem c_10 : checkTwoVarTree false (147456) (966656) (16384) (16384) (-950272) (-245760) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨164,16⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨162,32⟩ ⟨1,1⟩ 4))) (.splitY2 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨184,-2⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨184,16⟩ ⟨1,1⟩ 4)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_11 : checkTwoVarTree false (180224) (958464) (16384) (8192) (-950272) (-245760) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨180,32⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨188,30⟩ ⟨1,1⟩ 8)) (.leaf ⟨27,58⟩ ⟨64,0⟩ ⟨0,0⟩ 3))
private theorem c_12 : checkTwoVarTree false (180224) (974848) (16384) (8192) (-950272) (-245760) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree false (180224) (966656) (16384) (16384) (-950272) (-245760) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX2 t_10 t_13
private theorem c_14 : checkTwoVarTree false (163840) (966656) (32768) (16384) (-950272) (-245760) (32768) (16384) t_14 = true := combine_splitX2 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .splitY2 t_9 t_14
private theorem c_15 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-950272) (-245760) (32768) (16384) t_15 = true := combine_splitY2 (by decide) c_9 c_14
private def t_16 : TwoVarTree := (.splitY2 (.leaf ⟨168,14⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨146,-14⟩ ⟨-4,-5⟩ ⟨-1,0⟩ 3) (.splitY2 (.splitX3 (.leaf ⟨148,-12⟩ ⟨-5,-7⟩ ⟨-1,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨146,-6⟩ ⟨-4,-7⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨192,56⟩ ⟨1,1⟩ 4)) (.leaf ⟨-1,5⟩ ⟨112,0⟩ ⟨1,0⟩ 7)))))
private theorem c_16 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-950272) (-212992) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-950272) (-229376) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨12,-47⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨13,-47⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨18,-73⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨19,-76⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨16,-69⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.leaf ⟨64,0⟩ ⟨13,-52⟩ ⟨0,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨20,-77⟩ ⟨0,0⟩ 2))))
private theorem c_18 : checkTwoVarTree false (212992) (933888) (16384) (16384) (-950272) (-229376) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨24,-75⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨25,-77⟩ ⟨0,0⟩ 3)))
private theorem c_19 : checkTwoVarTree false (245760) (925696) (16384) (8192) (-950272) (-229376) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨21,-70⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨21,-70⟩ ⟨0,0⟩ 2))) (.leaf ⟨128,0⟩ ⟨23,-74⟩ ⟨0,0⟩ 2))
private theorem c_20 : checkTwoVarTree false (245760) (942080) (16384) (8192) (-950272) (-245760) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨30,-105⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨29,-102⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨23,-71⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨33,-103⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨32,-101⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨24,-75⟩ ⟨0,0⟩ 2))
private theorem c_21 : checkTwoVarTree false (245760) (942080) (16384) (8192) (-950272) (-212992) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree false (245760) (942080) (16384) (8192) (-950272) (-229376) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree false (245760) (933888) (16384) (16384) (-950272) (-229376) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitX2 t_18 t_23
private theorem c_24 : checkTwoVarTree false (229376) (933888) (32768) (16384) (-950272) (-229376) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_18 c_23
private def t_25 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨24,-109⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨25,-110⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 2) (.leaf ⟨128,0⟩ ⟨28,-125⟩ ⟨0,0⟩ 2))) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨28,-125⟩ ⟨0,0⟩ 3)))) (.leaf ⟨32,0⟩ ⟨6,-25⟩ ⟨0,0⟩ 4)) (.leaf ⟨64,0⟩ ⟨14,-57⟩ ⟨0,0⟩ 3))
private theorem c_25 : checkTwoVarTree false (212992) (958464) (16384) (8192) (-950272) (-245760) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨25,-111⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨12,-53⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨28,-125⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨28,-125⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 2) (.leaf ⟨128,0⟩ ⟨28,-125⟩ ⟨0,0⟩ 3)))) (.leaf ⟨128,0⟩ ⟨31,-124⟩ ⟨0,0⟩ 4)) (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 3))
private theorem c_26 : checkTwoVarTree false (212992) (958464) (16384) (8192) (-950272) (-212992) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree false (212992) (958464) (16384) (8192) (-950272) (-229376) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨170,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨174,48⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨1,1⟩ 6)) (.leaf ⟨128,0⟩ ⟨30,-125⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨29,-125⟩ ⟨0,0⟩ 6))
private theorem c_28 : checkTwoVarTree false (212992) (974848) (16384) (8192) (-950272) (-229376) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree false (212992) (966656) (16384) (16384) (-950272) (-229376) (32768) (32768) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨27,-98⟩ ⟨0,0⟩ 6) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨29,-98⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨30,-99⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨37,-123⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨33,-110⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨34,-123⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨37,-122⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨19,-61⟩ ⟨0,0⟩ 2)))
private theorem c_30 : checkTwoVarTree false (245760) (958464) (16384) (8192) (-950272) (-229376) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨1,1⟩ 5) (.leaf ⟨128,0⟩ ⟨36,-123⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨36,-123⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨35,-123⟩ ⟨0,0⟩ 4))
private theorem c_31 : checkTwoVarTree false (245760) (974848) (16384) (8192) (-950272) (-229376) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree false (245760) (966656) (16384) (16384) (-950272) (-229376) (32768) (32768) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX2 t_29 t_32
private theorem c_33 : checkTwoVarTree false (229376) (966656) (32768) (16384) (-950272) (-229376) (32768) (32768) t_33 = true := combine_splitX2 (by decide) c_29 c_32
private def t_34 : TwoVarTree := .splitY2 t_24 t_33
private theorem c_34 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-950272) (-229376) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_24 c_33
private def t_35 : TwoVarTree := .splitX2 t_17 t_34
private theorem c_35 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-950272) (-229376) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_17 c_34
private def t_36 : TwoVarTree := .splitX3 t_8 t_35
private theorem c_36 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-983040) (-229376) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_8 c_35
private def t_37 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨182,36⟩ ⟨1,1⟩ 4)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-2,8⟩ ⟨182,48⟩ ⟨1,1⟩ 4)) (.splitY2 .skip (.leaf ⟨-2,4⟩ ⟨178,50⟩ ⟨1,1⟩ 4)))))))
private theorem c_37 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-1015808) (-180224) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨198,62⟩ ⟨1,1⟩ 3)) (.splitY2 .skip (.splitY3 (.leaf ⟨0,1⟩ ⟨84,-2⟩ ⟨1,0⟩ 5) (.leaf ⟨0,1⟩ ⟨88,0⟩ ⟨1,0⟩ 4))))) (.splitY2 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨184,48⟩ ⟨1,1⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨86,-16⟩ ⟨1,0⟩ 7) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨82,0⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨0,4⟩ ⟨108,-16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,4⟩ ⟨104,-8⟩ ⟨1,0⟩ 4))))))))
private theorem c_38 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-1015808) (-147456) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-1015808) (-163840) (32768) (32768) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .skip
private theorem c_40 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-1032192) (-180224) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .skip
private theorem c_41 : checkTwoVarTree false (229376) (933888) (32768) (16384) (-999424) (-180224) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨176,48⟩ ⟨1,1⟩ 5)) (.leaf ⟨0,0⟩ ⟨186,48⟩ ⟨1,1⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨168,32⟩ ⟨1,1⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨192,32⟩ ⟨1,1⟩ 3) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨1,0⟩ 5))))))
private theorem c_42 : checkTwoVarTree false (212992) (966656) (16384) (16384) (-999424) (-180224) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨156,32⟩ ⟨1,1⟩ 4))) (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨168,16⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨164,32⟩ ⟨1,1⟩ 4)))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨168,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨182,40⟩ ⟨1,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,32⟩ ⟨1,1⟩ 6)))
private theorem c_43 : checkTwoVarTree false (245760) (966656) (16384) (16384) (-999424) (-180224) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree false (229376) (966656) (32768) (16384) (-999424) (-180224) (16384) (16384) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY2 t_41 t_44
private theorem c_45 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-999424) (-180224) (16384) (16384) t_45 = true := combine_splitY2 (by decide) c_41 c_44
private def t_46 : TwoVarTree := .splitX3 t_40 t_45
private theorem c_46 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-1015808) (-180224) (32768) (16384) t_46 = true := combine_splitX3 (by decide) c_40 c_45
private def t_47 : TwoVarTree := .skip
private theorem c_47 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-1032192) (-147456) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .skip
private theorem c_48 : checkTwoVarTree false (229376) (933888) (32768) (16384) (-999424) (-147456) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨180,32⟩ ⟨1,1⟩ 4)))
private theorem c_49 : checkTwoVarTree false (212992) (958464) (16384) (8192) (-999424) (-147456) (16384) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨70,0⟩ ⟨1,0⟩ 5)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨78,0⟩ ⟨1,0⟩ 4))) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨100,-16⟩ ⟨1,0⟩ 3))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨1,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨80,-8⟩ ⟨1,0⟩ 6)) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨82,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨1,0⟩ 5))))
private theorem c_50 : checkTwoVarTree false (212992) (974848) (16384) (8192) (-999424) (-147456) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree false (212992) (966656) (16384) (16384) (-999424) (-147456) (16384) (16384) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨178,30⟩ ⟨1,1⟩ 4)) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨168,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨180,32⟩ ⟨1,1⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨104,-32⟩ ⟨1,0⟩ 8) (.leaf ⟨0,0⟩ ⟨186,56⟩ ⟨1,1⟩ 4)))
private theorem c_52 : checkTwoVarTree false (245760) (966656) (16384) (16384) (-999424) (-147456) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree false (229376) (966656) (32768) (16384) (-999424) (-147456) (16384) (16384) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY2 t_48 t_53
private theorem c_54 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-999424) (-147456) (16384) (16384) t_54 = true := combine_splitY2 (by decide) c_48 c_53
private def t_55 : TwoVarTree := .splitX3 t_47 t_54
private theorem c_55 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-1015808) (-147456) (32768) (16384) t_55 = true := combine_splitX3 (by decide) c_47 c_54
private def t_56 : TwoVarTree := .splitY3 t_46 t_55
private theorem c_56 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-1015808) (-163840) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_46 c_55
private def t_57 : TwoVarTree := .splitX2 t_39 t_56
private theorem c_57 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-1015808) (-163840) (32768) (32768) t_57 = true := combine_splitX2 (by decide) c_39 c_56
private def t_58 : TwoVarTree := (.leaf ⟨164,42⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)
private theorem c_58 : checkTwoVarTree false (163840) (933888) (32768) (16384) (-950272) (-163840) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨142,-12⟩ ⟨-4,-5⟩ ⟨-1,0⟩ 2) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,2⟩ ⟨136,0⟩ ⟨1,0⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨146,0⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨0,2⟩ ⟨122,-4⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨170,16⟩ ⟨1,0⟩ 3))))
private theorem c_59 : checkTwoVarTree false (147456) (966656) (16384) (16384) (-950272) (-163840) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨55,115⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,2⟩ ⟨136,0⟩ ⟨1,0⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,2⟩ ⟨152,-8⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨152,16⟩ ⟨1,0⟩ 3))))
private theorem c_60 : checkTwoVarTree false (180224) (966656) (16384) (16384) (-950272) (-163840) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX2 t_59 t_60
private theorem c_61 : checkTwoVarTree false (163840) (966656) (32768) (16384) (-950272) (-163840) (32768) (32768) t_61 = true := combine_splitX2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY2 t_58 t_61
private theorem c_62 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-950272) (-163840) (32768) (32768) t_62 = true := combine_splitY2 (by decide) c_58 c_61
private def t_63 : TwoVarTree := (.leaf ⟨160,0⟩ ⟨-7,-8⟩ ⟨-1,0⟩ 5)
private theorem c_63 : checkTwoVarTree false (212992) (933888) (16384) (16384) (-950272) (-163840) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨160,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨64,0⟩ ⟨13,-39⟩ ⟨0,0⟩ 2)) (.leaf ⟨164,-18⟩ ⟨-7,-12⟩ ⟨-1,0⟩ 3)) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨30,-105⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨33,-103⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨38,-117⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨33,-106⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨39,-118⟩ ⟨0,0⟩ 2))))
private theorem c_64 : checkTwoVarTree false (245760) (933888) (16384) (16384) (-950272) (-163840) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree false (229376) (933888) (32768) (16384) (-950272) (-163840) (32768) (32768) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨30,-125⟩ ⟨0,0⟩ 6) (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨31,-124⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨29,-125⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨37,-123⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨37,-122⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨36,-123⟩ ⟨0,0⟩ 4)))
private theorem c_66 : checkTwoVarTree false (229376) (966656) (32768) (16384) (-950272) (-163840) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-950272) (-163840) (32768) (32768) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX2 t_62 t_67
private theorem c_68 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-950272) (-163840) (32768) (32768) t_68 = true := combine_splitX2 (by decide) c_62 c_67
private def t_69 : TwoVarTree := .splitX3 t_57 t_68
private theorem c_69 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-983040) (-163840) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_57 c_68
private def t_70 : TwoVarTree := .splitY3 t_36 t_69
private theorem c_70 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-983040) (-196608) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_36 c_69
private def t_71 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨162,42⟩ ⟨1,1⟩ 4)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨178,26⟩ ⟨1,1⟩ 4)))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨104,-16⟩ ⟨1,0⟩ 4))) (.leaf ⟨0,2⟩ ⟨194,32⟩ ⟨1,1⟩ 5))))
private theorem c_71 : checkTwoVarTree false (147456) (991232) (16384) (8192) (-1015808) (-229376) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨1,0⟩ 5))) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨92,-10⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨80,-8⟩ ⟨1,0⟩ 5)) (.splitY2 (.leaf ⟨0,2⟩ ⟨178,46⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨104,-32⟩ ⟨1,0⟩ 3))))
private theorem c_72 : checkTwoVarTree false (147456) (1007616) (16384) (8192) (-1015808) (-245760) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 6) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨86,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨1,0⟩ 4))))
private theorem c_73 : checkTwoVarTree false (147456) (1007616) (16384) (8192) (-1015808) (-212992) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree false (147456) (1007616) (16384) (8192) (-1015808) (-229376) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitY2 t_71 t_74
private theorem c_75 : checkTwoVarTree false (147456) (999424) (16384) (16384) (-1015808) (-229376) (32768) (32768) t_75 = true := combine_splitY2 (by decide) c_71 c_74
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨174,32⟩ ⟨1,1⟩ 4)) (.splitY2 (.splitY3 .skip (.leaf ⟨0,2⟩ ⟨172,32⟩ ⟨1,1⟩ 5)) (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨1,1⟩ 4)))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨170,42⟩ ⟨1,1⟩ 4) (.leaf ⟨-2,4⟩ ⟨180,56⟩ ⟨1,1⟩ 3)) (.splitY2 (.leaf ⟨0,2⟩ ⟨190,28⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨186,48⟩ ⟨1,1⟩ 3)))))
private theorem c_76 : checkTwoVarTree false (180224) (991232) (16384) (8192) (-1015808) (-229376) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨182,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨188,48⟩ ⟨1,1⟩ 4))) (.splitX3 (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨186,56⟩ ⟨1,1⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨100,-16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨116,-24⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨120,-34⟩ ⟨1,0⟩ 4))))
private theorem c_77 : checkTwoVarTree false (180224) (1007616) (16384) (8192) (-1015808) (-229376) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree false (180224) (999424) (16384) (16384) (-1015808) (-229376) (32768) (32768) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX2 t_75 t_78
private theorem c_79 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_79 = true := combine_splitX2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨102,-24⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨124,-10⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨156,0⟩ ⟨1,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨3,8⟩ ⟨174,-58⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨162,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨130,0⟩ ⟨1,0⟩ 5)))
private theorem c_80 : checkTwoVarTree false (147456) (999424) (16384) (16384) (-950272) (-229376) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,56⟩ ⟨1,1⟩ 6) (.leaf ⟨-1,5⟩ ⟨112,0⟩ ⟨1,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨5,11⟩ ⟨170,-90⟩ ⟨1,0⟩ 3) (.leaf ⟨0,4⟩ ⟨116,-8⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨1,0⟩ 3)))
private theorem c_81 : checkTwoVarTree false (180224) (991232) (16384) (8192) (-950272) (-229376) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨132,-32⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨118,-12⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6))
private theorem c_82 : checkTwoVarTree false (180224) (1007616) (16384) (8192) (-950272) (-229376) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree false (180224) (999424) (16384) (16384) (-950272) (-229376) (32768) (32768) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX2 t_80 t_83
private theorem c_84 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-950272) (-229376) (32768) (32768) t_84 = true := combine_splitX2 (by decide) c_80 c_83
private def t_85 : TwoVarTree := .splitX3 t_79 t_84
private theorem c_85 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-983040) (-229376) (65536) (32768) t_85 = true := combine_splitX3 (by decide) c_79 c_84
private def t_86 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 6) (.leaf ⟨0,1⟩ ⟨82,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,4⟩ ⟨96,0⟩ ⟨1,0⟩ 7)) (.splitY2 (.leaf ⟨0,2⟩ ⟨182,58⟩ ⟨1,1⟩ 3) (.leaf ⟨0,2⟩ ⟨90,0⟩ ⟨1,0⟩ 4)))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨124,-14⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 4))))
private theorem c_86 : checkTwoVarTree false (147456) (991232) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 5)) (.splitX2 (.leaf ⟨0,4⟩ ⟨116,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,2⟩ ⟨126,-16⟩ ⟨1,0⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨94,4⟩ ⟨1,0⟩ 4) (.leaf ⟨0,2⟩ ⟨110,-8⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨140,-4⟩ ⟨1,0⟩ 4)))
private theorem c_87 : checkTwoVarTree false (147456) (1007616) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree false (147456) (999424) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨96,-4⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,4⟩ ⟨100,-8⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,2⟩ ⟨94,0⟩ ⟨1,0⟩ 6)) (.splitY2 (.leaf ⟨-2,4⟩ ⟨194,56⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨116,-24⟩ ⟨1,0⟩ 4)))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨118,-14⟩ ⟨1,0⟩ 4) (.leaf ⟨0,2⟩ ⟨122,-16⟩ ⟨1,0⟩ 4))))
private theorem c_89 : checkTwoVarTree false (180224) (991232) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 6) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨102,-2⟩ ⟨1,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨136,-32⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,2⟩ ⟨110,-4⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨130,-2⟩ ⟨1,0⟩ 4)))
private theorem c_90 : checkTwoVarTree false (180224) (1007616) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY2 t_89 t_90
private theorem c_91 : checkTwoVarTree false (180224) (999424) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_91 = true := combine_splitY2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitX2 t_88 t_91
private theorem c_92 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_92 = true := combine_splitX2 (by decide) c_88 c_91
private def t_93 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨160,-16⟩ ⟨1,0⟩ 7) (.leaf ⟨0,0⟩ ⟨174,16⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨122,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨162,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨172,-16⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨152,16⟩ ⟨1,0⟩ 4)))
private theorem c_93 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-950272) (-163840) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX3 t_92 t_93
private theorem c_94 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-983040) (-163840) (65536) (32768) t_94 = true := combine_splitX3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY3 t_85 t_94
private theorem c_95 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-983040) (-196608) (65536) (65536) t_95 = true := combine_splitY3 (by decide) c_85 c_94
private def t_96 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨78,0⟩ ⟨1,0⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨90,-4⟩ ⟨1,0⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 8) (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨1,0⟩ 3)))) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨108,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,2⟩ ⟨98,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨1,0⟩ 5)))
private theorem c_96 : checkTwoVarTree false (147456) (1024000) (16384) (8192) (-1015808) (-229376) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨1,0⟩ 7)
private theorem c_97 : checkTwoVarTree false (147456) (1040384) (16384) (8192) (-1015808) (-229376) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY2 t_96 t_97
private theorem c_98 : checkTwoVarTree false (147456) (1032192) (16384) (16384) (-1015808) (-229376) (32768) (32768) t_98 = true := combine_splitY2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨96,-8⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨104,-18⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨122,-34⟩ ⟨1,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨124,-24⟩ ⟨1,0⟩ 6)) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨1,0⟩ 4)))
private theorem c_99 : checkTwoVarTree false (180224) (1032192) (16384) (16384) (-1015808) (-229376) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX2 t_98 t_99
private theorem c_100 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_100 = true := combine_splitX2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨188,24⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨160,16⟩ ⟨1,0⟩ 3)))
private theorem c_101 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-950272) (-229376) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX3 t_100 t_101
private theorem c_102 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-983040) (-229376) (65536) (32768) t_102 = true := combine_splitX3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨118,0⟩ ⟨1,0⟩ 8) (.leaf ⟨0,1⟩ ⟨164,-16⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,2⟩ ⟨172,14⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨138,-2⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨132,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨162,-2⟩ ⟨1,0⟩ 4)))
private theorem c_103 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨194,64⟩ ⟨1,0⟩ 4) (.leaf ⟨-2,1⟩ ⟨202,48⟩ ⟨1,0⟩ 4))
private theorem c_104 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-950272) (-163840) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX3 t_103 t_104
private theorem c_105 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-983040) (-163840) (65536) (32768) t_105 = true := combine_splitX3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitY3 t_102 t_105
private theorem c_106 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-983040) (-196608) (65536) (65536) t_106 = true := combine_splitY3 (by decide) c_102 c_105
private def t_107 : TwoVarTree := .splitY2 t_95 t_106
private theorem c_107 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-983040) (-196608) (65536) (65536) t_107 = true := combine_splitY2 (by decide) c_95 c_106
private def t_108 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,12⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨188,18⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨186,32⟩ ⟨1,1⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨166,16⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨188,20⟩ ⟨1,1⟩ 4)))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨166,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨188,56⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨170,48⟩ ⟨1,1⟩ 5))))
private theorem c_108 : checkTwoVarTree false (212992) (991232) (16384) (8192) (-1015808) (-229376) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨182,48⟩ ⟨1,1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨188,56⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨194,48⟩ ⟨1,1⟩ 4)))
private theorem c_109 : checkTwoVarTree false (212992) (1007616) (16384) (8192) (-1015808) (-245760) (32768) (16384) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨92,-20⟩ ⟨1,0⟩ 5) (.splitY2 .skip (.splitY3 (.leaf ⟨8,31⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨1,0⟩ 5))))
private theorem c_110 : checkTwoVarTree false (212992) (1007616) (16384) (8192) (-1032192) (-212992) (16384) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨100,-26⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨80,-4⟩ ⟨1,0⟩ 3)) (.leaf ⟨3,10⟩ ⟨156,-84⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨70,0⟩ ⟨1,0⟩ 6)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨74,-8⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨17,62⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨9,32⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_111 : checkTwoVarTree false (212992) (1007616) (16384) (8192) (-999424) (-212992) (16384) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitX3 t_110 t_111
private theorem c_112 : checkTwoVarTree false (212992) (1007616) (16384) (8192) (-1015808) (-212992) (32768) (16384) t_112 = true := combine_splitX3 (by decide) c_110 c_111
private def t_113 : TwoVarTree := .splitY3 t_109 t_112
private theorem c_113 : checkTwoVarTree false (212992) (1007616) (16384) (8192) (-1015808) (-229376) (32768) (32768) t_113 = true := combine_splitY3 (by decide) c_109 c_112
private def t_114 : TwoVarTree := .splitY2 t_108 t_113
private theorem c_114 : checkTwoVarTree false (212992) (999424) (16384) (16384) (-1015808) (-229376) (32768) (32768) t_114 = true := combine_splitY2 (by decide) c_108 c_113
private def t_115 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨168,14⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨166,32⟩ ⟨1,1⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨170,16⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨170,32⟩ ⟨1,1⟩ 4)))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨182,40⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨172,48⟩ ⟨1,1⟩ 5))))
private theorem c_115 : checkTwoVarTree false (245760) (991232) (16384) (8192) (-1015808) (-229376) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.splitX3 (.leaf ⟨0,0⟩ ⟨182,40⟩ ⟨1,1⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨182,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨184,48⟩ ⟨1,1⟩ 4)))
private theorem c_116 : checkTwoVarTree false (245760) (1007616) (16384) (8192) (-1015808) (-245760) (32768) (16384) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨184,48⟩ ⟨1,1⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨70,-4⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨70,0⟩ ⟨1,0⟩ 7))) (.leaf ⟨0,0⟩ ⟨184,56⟩ ⟨1,1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨100,-20⟩ ⟨1,0⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨190,64⟩ ⟨1,1⟩ 2) (.leaf ⟨0,0⟩ ⟨110,-24⟩ ⟨1,0⟩ 3))))
private theorem c_117 : checkTwoVarTree false (245760) (1007616) (16384) (8192) (-1015808) (-212992) (32768) (16384) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitY3 t_116 t_117
private theorem c_118 : checkTwoVarTree false (245760) (1007616) (16384) (8192) (-1015808) (-229376) (32768) (32768) t_118 = true := combine_splitY3 (by decide) c_116 c_117
private def t_119 : TwoVarTree := .splitY2 t_115 t_118
private theorem c_119 : checkTwoVarTree false (245760) (999424) (16384) (16384) (-1015808) (-229376) (32768) (32768) t_119 = true := combine_splitY2 (by decide) c_115 c_118
private def t_120 : TwoVarTree := .splitX2 t_114 t_119
private theorem c_120 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_120 = true := combine_splitX2 (by decide) c_114 c_119
private def t_121 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨24,95⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨128,0⟩ ⟨28,-125⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,4⟩ ⟨172,-58⟩ ⟨1,0⟩ 5))
private theorem c_121 : checkTwoVarTree false (212992) (999424) (16384) (16384) (-950272) (-229376) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,56⟩ ⟨1,1⟩ 5) (.leaf ⟨29,66⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,-34⟩ ⟨1,0⟩ 7)) (.splitY3 (.splitX3 (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨-1,5⟩ ⟨160,-24⟩ ⟨1,0⟩ 4)))
private theorem c_122 : checkTwoVarTree false (245760) (999424) (16384) (16384) (-950272) (-229376) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitX2 t_121 t_122
private theorem c_123 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-950272) (-229376) (32768) (32768) t_123 = true := combine_splitX2 (by decide) c_121 c_122
private def t_124 : TwoVarTree := .splitX3 t_120 t_123
private theorem c_124 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-983040) (-229376) (65536) (32768) t_124 = true := combine_splitX3 (by decide) c_120 c_123
private def t_125 : TwoVarTree := .skip
private theorem c_125 : checkTwoVarTree false (212992) (991232) (16384) (8192) (-1032192) (-180224) (16384) (16384) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨70,0⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨1,0⟩ 6) (.leaf ⟨0,12⟩ ⟨142,-18⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 8) (.leaf ⟨0,0⟩ ⟨78,0⟩ ⟨1,0⟩ 4)))
private theorem c_126 : checkTwoVarTree false (204800) (991232) (8192) (8192) (-999424) (-180224) (16384) (16384) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨72,-8⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨74,-8⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨98,-16⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨70,0⟩ ⟨1,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨82,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨96,-16⟩ ⟨1,0⟩ 4))
private theorem c_127 : checkTwoVarTree false (221184) (991232) (8192) (8192) (-999424) (-180224) (16384) (16384) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitX2 t_126 t_127
private theorem c_128 : checkTwoVarTree false (212992) (991232) (16384) (8192) (-999424) (-180224) (16384) (16384) t_128 = true := combine_splitX2 (by decide) c_126 c_127
private def t_129 : TwoVarTree := .splitX3 t_125 t_128
private theorem c_129 : checkTwoVarTree false (212992) (991232) (16384) (8192) (-1015808) (-180224) (32768) (16384) t_129 = true := combine_splitX3 (by decide) c_125 c_128
private def t_130 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨76,-4⟩ ⟨1,0⟩ 5))) (.leaf ⟨1,2⟩ ⟨152,-78⟩ ⟨1,0⟩ 5))
private theorem c_130 : checkTwoVarTree false (212992) (991232) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitY3 t_129 t_130
private theorem c_131 : checkTwoVarTree false (212992) (991232) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_131 = true := combine_splitY3 (by decide) c_129 c_130
private def t_132 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨92,-12⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,4⟩ ⟨128,-20⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨1,0⟩ 6))) (.leaf ⟨0,0⟩ ⟨70,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨1,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨126,-18⟩ ⟨1,0⟩ 5))
private theorem c_132 : checkTwoVarTree false (212992) (1007616) (16384) (8192) (-1015808) (-180224) (32768) (16384) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨126,-18⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨86,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨1,0⟩ 4))
private theorem c_133 : checkTwoVarTree false (212992) (1007616) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := .splitY3 t_132 t_133
private theorem c_134 : checkTwoVarTree false (212992) (1007616) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_134 = true := combine_splitY3 (by decide) c_132 c_133
private def t_135 : TwoVarTree := .splitY2 t_131 t_134
private theorem c_135 : checkTwoVarTree false (212992) (999424) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_135 = true := combine_splitY2 (by decide) c_131 c_134
private def t_136 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨190,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨190,32⟩ ⟨1,1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨108,-32⟩ ⟨1,0⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨188,56⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨116,-32⟩ ⟨1,0⟩ 3))))
private theorem c_136 : checkTwoVarTree false (245760) (991232) (16384) (8192) (-1015808) (-180224) (32768) (16384) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨110,-36⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨178,48⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨96,-16⟩ ⟨1,0⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 6)))
private theorem c_137 : checkTwoVarTree false (245760) (991232) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := .splitY3 t_136 t_137
private theorem c_138 : checkTwoVarTree false (245760) (991232) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_138 = true := combine_splitY3 (by decide) c_136 c_137
private def t_139 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-16⟩ ⟨1,0⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨102,-24⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨84,0⟩ ⟨1,0⟩ 4))) (.leaf ⟨-1,4⟩ ⟨112,-8⟩ ⟨1,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨118,0⟩ ⟨1,0⟩ 4)))
private theorem c_139 : checkTwoVarTree false (245760) (1007616) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := .splitY2 t_138 t_139
private theorem c_140 : checkTwoVarTree false (245760) (999424) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_140 = true := combine_splitY2 (by decide) c_138 c_139
private def t_141 : TwoVarTree := .splitX2 t_135 t_140
private theorem c_141 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_141 = true := combine_splitX2 (by decide) c_135 c_140
private def t_142 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨9,33⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨164,16⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨128,0⟩ ⟨35,-123⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,9⟩ ⟨166,16⟩ ⟨1,0⟩ 4)))
private theorem c_142 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-950272) (-163840) (32768) (32768) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := .splitX3 t_141 t_142
private theorem c_143 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-983040) (-163840) (65536) (32768) t_143 = true := combine_splitX3 (by decide) c_141 c_142
private def t_144 : TwoVarTree := .splitY3 t_124 t_143
private theorem c_144 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-983040) (-196608) (65536) (65536) t_144 = true := combine_splitY3 (by decide) c_124 c_143
private def t_145 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨138,-44⟩ ⟨1,0⟩ 7) (.leaf ⟨0,0⟩ ⟨136,-28⟩ ⟨1,0⟩ 7)) .skip)
private theorem c_145 : checkTwoVarTree false (212992) (1032192) (16384) (16384) (-1015808) (-229376) (32768) (32768) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨102,-44⟩ 4)) (.leaf ⟨0,0⟩ ⟨82,-8⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨114,-36⟩ ⟨1,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨122,-48⟩ ⟨1,0⟩ 3) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨208,64⟩ ⟨1,1⟩ 2) .skip))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨78,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨82,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨-1,5⟩ ⟨128,-16⟩ ⟨1,0⟩ 4))) .skip)
private theorem c_146 : checkTwoVarTree false (245760) (1032192) (16384) (16384) (-1015808) (-229376) (32768) (32768) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := .splitX2 t_145 t_146
private theorem c_147 : checkTwoVarTree false (229376) (1032192) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_147 = true := combine_splitX2 (by decide) c_145 c_146
private def t_148 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨1,0⟩ 6) .skip) (.splitY2 (.leaf ⟨-3,9⟩ ⟨136,0⟩ ⟨1,0⟩ 4) .skip))
private theorem c_148 : checkTwoVarTree false (229376) (1032192) (32768) (16384) (-950272) (-229376) (32768) (32768) t_148 = true := by decide +kernel
private def t_149 : TwoVarTree := .splitX3 t_147 t_148
private theorem c_149 : checkTwoVarTree false (229376) (1032192) (32768) (16384) (-983040) (-229376) (65536) (32768) t_149 = true := combine_splitX3 (by decide) c_147 c_148
private def t_150 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨154,-16⟩ ⟨1,0⟩ 4)) .skip) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨122,0⟩ ⟨1,0⟩ 5)) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨196,48⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨200,56⟩ ⟨1,0⟩ 4)))
private theorem c_150 : checkTwoVarTree false (229376) (1032192) (32768) (16384) (-983040) (-163840) (65536) (32768) t_150 = true := by decide +kernel
private def t_151 : TwoVarTree := .splitY3 t_149 t_150
private theorem c_151 : checkTwoVarTree false (229376) (1032192) (32768) (16384) (-983040) (-196608) (65536) (65536) t_151 = true := combine_splitY3 (by decide) c_149 c_150
private def t_152 : TwoVarTree := .splitY2 t_144 t_151
private theorem c_152 : checkTwoVarTree false (229376) (1015808) (32768) (32768) (-983040) (-196608) (65536) (65536) t_152 = true := combine_splitY2 (by decide) c_144 c_151
private def t_153 : TwoVarTree := .splitX2 t_107 t_152
private theorem c_153 : checkTwoVarTree false (196608) (1015808) (65536) (32768) (-983040) (-196608) (65536) (65536) t_153 = true := combine_splitX2 (by decide) c_107 c_152
private def t_154 : TwoVarTree := .splitY2 t_70 t_153
private theorem c_154 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-983040) (-196608) (65536) (65536) t_154 = true := combine_splitY2 (by decide) c_70 c_153

def s2_tree_98 : TwoVarTree := t_154
theorem s2_cert_98 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-983040) (-196608) (65536) (65536) s2_tree_98 = true := c_154

end DualSmale
