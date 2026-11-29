import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-1015808) (-229376) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree false (327680) (819200) (65536) (32768) (-950272) (-245760) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_2 : checkTwoVarTree false (294912) (884736) (32768) (32768) (-950272) (-245760) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,0⟩ 4)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,6⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨126,44⟩ 8)))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨100,0⟩ 4)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨100,-2⟩ 4) (.leaf ⟨69,0⟩ ⟨0,-56⟩ ⟨0,0⟩ 4)))))
private theorem c_3 : checkTwoVarTree false (360448) (884736) (32768) (32768) (-966656) (-245760) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨96,4⟩ ⟨-1,-49⟩ ⟨0,0⟩ 4) (.leaf ⟨118,0⟩ ⟨1,-64⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-2,-77⟩ ⟨0,0⟩ 7))
private theorem c_4 : checkTwoVarTree false (360448) (884736) (32768) (32768) (-933888) (-245760) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree false (360448) (884736) (32768) (32768) (-950272) (-245760) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_2 t_5
private theorem c_6 : checkTwoVarTree false (327680) (884736) (65536) (32768) (-950272) (-245760) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitY2 t_1 t_6
private theorem c_7 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-950272) (-245760) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_8 : checkTwoVarTree false (327680) (819200) (65536) (32768) (-950272) (-212992) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 .skip (.leaf ⟨112,2⟩ ⟨-4,-51⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX3 .skip (.leaf ⟨136,0⟩ ⟨-7,-81⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-11,-114⟩ ⟨0,0⟩ 6)) (.splitX3 .skip (.leaf ⟨142,0⟩ ⟨-11,-115⟩ ⟨0,0⟩ 3))))) (.leaf ⟨128,0⟩ ⟨-8,-79⟩ ⟨0,0⟩ 3)))))
private theorem c_9 : checkTwoVarTree false (294912) (884736) (32768) (32768) (-950272) (-212992) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨96,0⟩ ⟨-1,-50⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨112,2⟩ ⟨1,-65⟩ ⟨0,0⟩ 3)))
private theorem c_10 : checkTwoVarTree false (360448) (868352) (32768) (16384) (-950272) (-212992) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-3,-72⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨136,4⟩ ⟨-7,-107⟩ ⟨0,0⟩ 3) (.leaf ⟨128,10⟩ ⟨-2,-107⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,139⟩ ⟨112,-16⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨144,0⟩ ⟨0,-109⟩ ⟨0,0⟩ 3) (.leaf ⟨136,4⟩ ⟨3,-108⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,148⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,142⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_11 : checkTwoVarTree false (360448) (901120) (32768) (16384) (-950272) (-212992) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree false (360448) (884736) (32768) (32768) (-950272) (-212992) (32768) (16384) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX2 t_9 t_12
private theorem c_13 : checkTwoVarTree false (327680) (884736) (65536) (32768) (-950272) (-212992) (32768) (16384) t_13 = true := combine_splitX2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitY2 t_8 t_13
private theorem c_14 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-950272) (-212992) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitY3 t_7 t_14
private theorem c_15 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-950272) (-229376) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_7 c_14
private def t_16 : TwoVarTree := .splitX3 t_0 t_15
private theorem c_16 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-983040) (-229376) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_0 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-1015808) (-245760) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,14⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨100,4⟩ 3)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,-2⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨100,4⟩ 3))))))
private theorem c_18 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-1015808) (-245760) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 8)) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-40⟩ 5)))) (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 8)) (.splitY2 (.leafQ3 6) (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,-2⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨96,14⟩ 3)) (.leafQ3 5)))))
private theorem c_19 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-1015808) (-245760) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-1015808) (-245760) (32768) (16384) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_17 t_20
private theorem c_21 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-1015808) (-245760) (32768) (16384) t_21 = true := combine_splitY2 (by decide) c_17 c_20
private def t_22 : TwoVarTree := .skip
private theorem c_22 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-1015808) (-212992) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .skip
private theorem c_23 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-1032192) (-212992) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨96,4⟩ 2) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨126,12⟩ 4))) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨94,10⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨126,10⟩ 8))))
private theorem c_24 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-999424) (-221184) (16384) (8192) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,26⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,18⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨128,12⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,18⟩ 4)) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,20⟩ 4) (.splitY2 (.leaf ⟨0,33⟩ ⟨32,2⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,12⟩ 4))))))
private theorem c_25 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-999424) (-204800) (16384) (8192) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-999424) (-212992) (16384) (16384) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_23 t_26
private theorem c_27 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-1015808) (-212992) (32768) (16384) t_27 = true := combine_splitX3 (by decide) c_23 c_26
private def t_28 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,8⟩ 2)) (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨102,14⟩ 2)))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨96,12⟩ 3)) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,12⟩ 5))))
private theorem c_28 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-1032192) (-212992) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨128,8⟩ 4)) (.leafQ3 5)) (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨96,2⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨126,4⟩ 6)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨128,8⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,8⟩ 5))))
private theorem c_29 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-999424) (-221184) (16384) (8192) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,22⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨80,-20⟩ 4))) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,12⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,8⟩ 5)))
private theorem c_30 : checkTwoVarTree false (491520) (868352) (32768) (16384) (-999424) (-204800) (16384) (8192) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨126,8⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,28⟩ 3)) (.leaf ⟨128,0⟩ ⟨23,-126⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,18⟩ 6) (.leaf ⟨8,40⟩ ⟨60,-3⟩ ⟨0,0⟩ 5)))
private theorem c_31 : checkTwoVarTree false (491520) (901120) (32768) (16384) (-999424) (-204800) (16384) (8192) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-999424) (-204800) (16384) (8192) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY3 t_29 t_32
private theorem c_33 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-999424) (-212992) (16384) (16384) t_33 = true := combine_splitY3 (by decide) c_29 c_32
private def t_34 : TwoVarTree := .splitX3 t_28 t_33
private theorem c_34 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-1015808) (-212992) (32768) (16384) t_34 = true := combine_splitX3 (by decide) c_28 c_33
private def t_35 : TwoVarTree := .splitX2 t_27 t_34
private theorem c_35 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-1015808) (-212992) (32768) (16384) t_35 = true := combine_splitX2 (by decide) c_27 c_34
private def t_36 : TwoVarTree := .splitY2 t_22 t_35
private theorem c_36 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-1015808) (-212992) (32768) (16384) t_36 = true := combine_splitY2 (by decide) c_22 c_35
private def t_37 : TwoVarTree := .splitY3 t_21 t_36
private theorem c_37 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-1015808) (-229376) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_21 c_36
private def t_38 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨6,-49⟩ ⟨0,0⟩ 6)) (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨6,-49⟩ ⟨0,0⟩ 4)))) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 5)) (.splitY3 (.leafQ3 4) (.leafQ3 8))))
private theorem c_38 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-950272) (-245760) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 6) (.leafQ3 4)) (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨100,6⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,42⟩ 5)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨100,16⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,48⟩ 4))))
private theorem c_39 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-966656) (-253952) (16384) (8192) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨128,34⟩ 7)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨98,4⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,48⟩ 5))) (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨98,4⟩ 3) (.leaf ⟨60,2⟩ ⟨3,-55⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨96,8⟩ 3) (.leaf ⟨128,0⟩ ⟨17,-127⟩ ⟨0,0⟩ 3))))
private theorem c_40 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-966656) (-237568) (16384) (8192) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-966656) (-245760) (16384) (16384) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨3,-39⟩ ⟨0,0⟩ 3) (.leaf ⟨108,4⟩ ⟨15,-76⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-17,140⟩ ⟨128,16⟩ ⟨0,0⟩ 3) (.leaf ⟨9,126⟩ ⟨128,-2⟩ ⟨0,0⟩ 2)))
private theorem c_42 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-933888) (-245760) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-950272) (-245760) (32768) (16384) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 5) (.leaf ⟨9,95⟩ ⟨128,8⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leafQ3 5) (.leafQ3 4)) (.splitX2 (.leaf ⟨14,111⟩ ⟨128,2⟩ ⟨0,0⟩ 4) (.leaf ⟨15,100⟩ ⟨144,12⟩ ⟨0,0⟩ 3))))
private theorem c_44 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-966656) (-245760) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,133⟩ ⟨112,16⟩ ⟨0,0⟩ 3) (.leaf ⟨17,128⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨52,6⟩ ⟨19,-63⟩ ⟨0,0⟩ 5))
private theorem c_45 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-933888) (-245760) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-950272) (-245760) (32768) (16384) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX2 t_43 t_46
private theorem c_47 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-950272) (-245760) (32768) (16384) t_47 = true := combine_splitX2 (by decide) c_43 c_46
private def t_48 : TwoVarTree := .splitY2 t_38 t_47
private theorem c_48 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-950272) (-245760) (32768) (16384) t_48 = true := combine_splitY2 (by decide) c_38 c_47
private def t_49 : TwoVarTree := (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_49 : checkTwoVarTree false (425984) (819200) (32768) (32768) (-950272) (-212992) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 5) (.leafQ3 4))) (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,20⟩ 5)) (.leaf ⟨64,0⟩ ⟨9,-35⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨32,0⟩ ⟨3,-12⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨128,8⟩ ⟨15,-79⟩ ⟨0,0⟩ 2) (.leaf ⟨26,151⟩ ⟨112,6⟩ ⟨0,0⟩ 2))))
private theorem c_50 : checkTwoVarTree false (491520) (819200) (32768) (32768) (-950272) (-212992) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-950272) (-212992) (32768) (16384) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨59,3⟩ ⟨4,-35⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨6,-71⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨128,0⟩ ⟨10,-71⟩ ⟨0,0⟩ 3) (.leaf ⟨64,8⟩ ⟨7,-53⟩ ⟨0,0⟩ 5))) (.splitX2 (.splitY2 (.leaf ⟨-22,131⟩ ⟨112,16⟩ ⟨0,0⟩ 4) (.leaf ⟨-19,123⟩ ⟨128,16⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨5,136⟩ ⟨128,8⟩ ⟨0,0⟩ 3) (.leaf ⟨112,12⟩ ⟨14,-127⟩ ⟨0,0⟩ 3))))
private theorem c_52 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-950272) (-212992) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-7,134⟩ ⟨112,4⟩ ⟨0,0⟩ 5) (.leaf ⟨136,4⟩ ⟨23,-126⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨116,10⟩ ⟨26,-103⟩ ⟨0,0⟩ 3) (.leaf ⟨11,59⟩ ⟨66,-7⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨50,4⟩ ⟨9,-59⟩ ⟨0,0⟩ 5) (.leaf ⟨1,43⟩ ⟨60,8⟩ ⟨0,0⟩ 3)))
private theorem c_53 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-950272) (-212992) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-950272) (-212992) (32768) (16384) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY2 t_51 t_54
private theorem c_55 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-950272) (-212992) (32768) (16384) t_55 = true := combine_splitY2 (by decide) c_51 c_54
private def t_56 : TwoVarTree := .splitY3 t_48 t_55
private theorem c_56 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-950272) (-229376) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_48 c_55
private def t_57 : TwoVarTree := .splitX3 t_37 t_56
private theorem c_57 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-983040) (-229376) (65536) (32768) t_57 = true := combine_splitX3 (by decide) c_37 c_56
private def t_58 : TwoVarTree := .splitX2 t_16 t_57
private theorem c_58 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-983040) (-229376) (65536) (32768) t_58 = true := combine_splitX2 (by decide) c_16 c_57
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨132,12⟩ ⟨5,-128⟩ ⟨0,0⟩ 5)) (.splitY2 .skip (.leaf ⟨128,30⟩ ⟨15,-128⟩ ⟨0,0⟩ 4)))))))))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨59,0⟩ ⟨2,-62⟩ ⟨0,0⟩ 4)))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-13,128⟩ ⟨128,16⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨67,0⟩ ⟨2,-72⟩ ⟨0,0⟩ 3)))))))))))
private theorem c_59 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-1015808) (-163840) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨106,0⟩ ⟨1,-45⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨1,-24⟩ ⟨0,0⟩ 5)))))
private theorem c_60 : checkTwoVarTree false (327680) (819200) (65536) (32768) (-950272) (-163840) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨-3,-26⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-6,-53⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨108,0⟩ ⟨-4,-51⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨-3,-47⟩ ⟨0,0⟩ 6)))
private theorem c_61 : checkTwoVarTree false (294912) (868352) (32768) (16384) (-950272) (-163840) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-7,-50⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-7,-51⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-7,-49⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨168,36⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨128,0⟩ ⟨-7,-50⟩ ⟨0,0⟩ 2))))
private theorem c_62 : checkTwoVarTree false (278528) (901120) (16384) (16384) (-950272) (-163840) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨112,4⟩ ⟨-5,-71⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-7,-75⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨-7,-72⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,18⟩ ⟨14,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,51⟩ ⟨176,14⟩ ⟨0,1⟩ 4) (.leaf ⟨128,0⟩ ⟨-8,-73⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,77⟩ ⟨64,-6⟩ ⟨0,0⟩ 4)) (.leaf ⟨100,-4⟩ ⟨-7,-81⟩ ⟨0,0⟩ 2))))
private theorem c_63 : checkTwoVarTree false (311296) (901120) (16384) (16384) (-950272) (-163840) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree false (294912) (901120) (32768) (16384) (-950272) (-163840) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitY2 t_61 t_64
private theorem c_65 : checkTwoVarTree false (294912) (884736) (32768) (32768) (-950272) (-163840) (32768) (32768) t_65 = true := combine_splitY2 (by decide) c_61 c_64
private def t_66 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-1,-46⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-1,-47⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 .skip (.leaf ⟨94,2⟩ ⟨-1,-55⟩ ⟨0,0⟩ 2)) (.leaf ⟨64,0⟩ ⟨-1,-38⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨51,0⟩ ⟨1,-28⟩ ⟨0,0⟩ 2)) (.leaf ⟨112,6⟩ ⟨2,-67⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨2,-73⟩ ⟨0,0⟩ 3)))
private theorem c_66 : checkTwoVarTree false (360448) (868352) (32768) (16384) (-950272) (-163840) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-3,-73⟩ ⟨0,0⟩ 3) (.leaf ⟨1,130⟩ ⟨112,-12⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨68,0⟩ ⟨1,-55⟩ ⟨0,0⟩ 6) (.leaf ⟨66,0⟩ ⟨1,-56⟩ ⟨0,0⟩ 4)) (.leaf ⟨132,4⟩ ⟨1,-128⟩ ⟨0,0⟩ 4)))
private theorem c_67 : checkTwoVarTree false (360448) (901120) (32768) (16384) (-950272) (-163840) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree false (360448) (884736) (32768) (32768) (-950272) (-163840) (32768) (32768) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitX2 t_65 t_68
private theorem c_69 : checkTwoVarTree false (327680) (884736) (65536) (32768) (-950272) (-163840) (32768) (32768) t_69 = true := combine_splitX2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := .splitY2 t_60 t_69
private theorem c_70 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-950272) (-163840) (32768) (32768) t_70 = true := combine_splitY2 (by decide) c_60 c_69
private def t_71 : TwoVarTree := .splitX3 t_59 t_70
private theorem c_71 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-983040) (-163840) (65536) (32768) t_71 = true := combine_splitX3 (by decide) c_59 c_70
private def t_72 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,36⟩ 5)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,32⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,30⟩ 4))))))))
private theorem c_72 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-1015808) (-180224) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .skip
private theorem c_73 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-1032192) (-180224) (16384) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,16⟩ 6) (.splitY2 .skip (.leaf ⟨30,1⟩ ⟨2,-32⟩ ⟨0,0⟩ 4)))) (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,16⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,28⟩ 6)) (.splitY3 (.splitY2 (.leaf ⟨128,14⟩ ⟨16,-127⟩ ⟨0,0⟩ 4) (.leaf ⟨108,-4⟩ ⟨-5,-127⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,16⟩ ⟨16,0⟩ ⟨0,0⟩ 6)))))
private theorem c_74 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-999424) (-188416) (16384) (8192) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨14,-103⟩ ⟨0,0⟩ 3))))) (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨65,5⟩ ⟨4,-72⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨112,8⟩ ⟨7,-103⟩ ⟨0,0⟩ 4) (.leaf ⟨29,1⟩ ⟨2,-32⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨-11,127⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨-11,128⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨16,-127⟩ ⟨0,0⟩ 7))))
private theorem c_75 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-999424) (-172032) (16384) (8192) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY3 t_74 t_75
private theorem c_76 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-999424) (-180224) (16384) (16384) t_76 = true := combine_splitY3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX3 t_73 t_76
private theorem c_77 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-1015808) (-180224) (32768) (16384) t_77 = true := combine_splitX3 (by decide) c_73 c_76
private def t_78 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨86,-24⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨128,16⟩ 4))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-24⟩ 3) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨80,-40⟩ 4) (.splitY2 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨84,-22⟩ 4) (.splitX2 (.leaf ⟨-5,90⟩ ⟨136,8⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,32⟩ ⟨52,4⟩ ⟨0,0⟩ 3)))))))
private theorem c_78 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-1032192) (-188416) (16384) (8192) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitY2 .skip (.splitX2 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,22⟩ 6))))) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨102,18⟩ 3) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨122,26⟩ 5) (.splitY2 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,24⟩ 5) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨128,0⟩ 7))))))
private theorem c_79 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-1032192) (-172032) (16384) (8192) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY3 t_78 t_79
private theorem c_80 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-1032192) (-180224) (16384) (16384) t_80 = true := combine_splitY3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨80,-20⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,36⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨80,-28⟩ 4) (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨80,-24⟩ 4))) (.splitY2 (.leaf ⟨4,133⟩ ⟨128,8⟩ ⟨0,0⟩ 3) (.leaf ⟨112,16⟩ ⟨31,-124⟩ ⟨0,0⟩ 3))))
private theorem c_81 : checkTwoVarTree false (491520) (868352) (32768) (16384) (-999424) (-188416) (16384) (8192) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨80,-26⟩ 5) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,16⟩ 4)) (.leaf ⟨164,-12⟩ ⟨19,-198⟩ ⟨0,1⟩ 3)) (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨80,-20⟩ 5) (.splitY2 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨80,-20⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨80,-20⟩ 6))) (.leaf ⟨96,-18⟩ ⟨-15,-142⟩ ⟨0,0⟩ 3)))
private theorem c_82 : checkTwoVarTree false (491520) (901120) (32768) (16384) (-999424) (-188416) (16384) (8192) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-999424) (-188416) (16384) (8192) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,34⟩ 5) (.splitY2 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,36⟩ 5) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,32⟩ 6)))) (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨118,22⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,44⟩ 6)) (.leaf ⟨-3,128⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_84 : checkTwoVarTree false (491520) (868352) (32768) (16384) (-999424) (-172032) (16384) (8192) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,20⟩ 8) (.splitY2 (.leaf ⟨128,0⟩ ⟨25,-126⟩ ⟨0,0⟩ 3) (.leaf ⟨-7,93⟩ ⟨128,14⟩ ⟨0,0⟩ 3))) (.leaf ⟨19,106⟩ ⟨136,-12⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨-1,94⟩ ⟨128,2⟩ ⟨0,0⟩ 4) (.leaf ⟨15,65⟩ ⟨102,-24⟩ ⟨0,0⟩ 3)))
private theorem c_85 : checkTwoVarTree false (491520) (901120) (32768) (16384) (-999424) (-172032) (16384) (8192) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY2 t_84 t_85
private theorem c_86 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-999424) (-172032) (16384) (8192) t_86 = true := combine_splitY2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitY3 t_83 t_86
private theorem c_87 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-999424) (-180224) (16384) (16384) t_87 = true := combine_splitY3 (by decide) c_83 c_86
private def t_88 : TwoVarTree := .splitX3 t_80 t_87
private theorem c_88 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-1015808) (-180224) (32768) (16384) t_88 = true := combine_splitX3 (by decide) c_80 c_87
private def t_89 : TwoVarTree := .splitX2 t_77 t_88
private theorem c_89 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-1015808) (-180224) (32768) (16384) t_89 = true := combine_splitX2 (by decide) c_77 c_88
private def t_90 : TwoVarTree := .splitY2 t_72 t_89
private theorem c_90 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-1015808) (-180224) (32768) (16384) t_90 = true := combine_splitY2 (by decide) c_72 c_89
private def t_91 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,32⟩ 5) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨116,12⟩ 7))))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨110,-8⟩ 6)) (.splitY2 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,14⟩ 8)))))))))
private theorem c_91 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-1015808) (-147456) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-25,99⟩ ⟨128,16⟩ ⟨0,0⟩ 8))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-13,100⟩ ⟨128,6⟩ ⟨0,0⟩ 5)))))))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨116,10⟩ ⟨18,-103⟩ ⟨0,0⟩ 5)) (.splitX2 .skip (.leaf ⟨148,-6⟩ ⟨21,-134⟩ ⟨0,1⟩ 2))))) (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨128,16⟩ ⟨13,-127⟩ ⟨0,0⟩ 3))) (.leaf ⟨2,141⟩ ⟨128,20⟩ ⟨-1,0⟩ 4)) (.splitY2 (.leaf ⟨144,8⟩ ⟨27,-147⟩ ⟨0,1⟩ 4) (.leaf ⟨148,0⟩ ⟨18,-155⟩ ⟨0,1⟩ 3)))))
private theorem c_92 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-1015808) (-147456) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨126,8⟩ 5) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,-16⟩ 7)))) (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,18⟩ 7)) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,-8⟩ 6)))))))
private theorem c_93 : checkTwoVarTree false (491520) (868352) (32768) (16384) (-1032192) (-147456) (16384) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨148,-16⟩ ⟨21,-137⟩ ⟨0,1⟩ 5) (.leaf ⟨140,4⟩ ⟨42,-157⟩ ⟨0,1⟩ 3)) (.splitY2 (.leaf ⟨148,-16⟩ ⟨21,-136⟩ ⟨0,1⟩ 4) (.leaf ⟨164,2⟩ ⟨26,-173⟩ ⟨0,1⟩ 3)))
private theorem c_94 : checkTwoVarTree false (475136) (868352) (16384) (16384) (-999424) (-147456) (16384) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨118,24⟩ 5) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨118,-10⟩ 5)) (.leaf ⟨17,126⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨64,-14⟩ ⟨-11,-63⟩ ⟨0,0⟩ 3) (.leaf ⟨118,-10⟩ ⟨-2,-127⟩ ⟨0,0⟩ 3))) (.leaf ⟨-7,128⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_95 : checkTwoVarTree false (507904) (868352) (16384) (16384) (-999424) (-147456) (16384) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX2 t_94 t_95
private theorem c_96 : checkTwoVarTree false (491520) (868352) (32768) (16384) (-999424) (-147456) (16384) (16384) t_96 = true := combine_splitX2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitX3 t_93 t_96
private theorem c_97 : checkTwoVarTree false (491520) (868352) (32768) (16384) (-1015808) (-147456) (32768) (16384) t_97 = true := combine_splitX3 (by decide) c_93 c_96
private def t_98 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨-6,137⟩ ⟨160,16⟩ ⟨-1,0⟩ 5)) (.splitX3 .skip (.splitY3 (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨116,-14⟩ 3))) (.splitX2 .skip (.leaf ⟨-5,101⟩ ⟨128,0⟩ ⟨0,0⟩ 5))))) (.splitX2 (.leaf ⟨9,169⟩ ⟨176,10⟩ ⟨-1,0⟩ 2) (.leaf ⟨56,-7⟩ ⟨-8,-70⟩ ⟨0,0⟩ 3)))
private theorem c_98 : checkTwoVarTree false (475136) (892928) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨128,-4⟩ 3)) (.leaf ⟨-3,90⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,-16⟩ 3)) (.leaf ⟨-5,91⟩ ⟨128,-4⟩ ⟨0,0⟩ 3))))
private theorem c_99 : checkTwoVarTree false (475136) (909312) (16384) (8192) (-1032192) (-155648) (16384) (8192) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,-12⟩ 6) (.splitY3 (.splitX2 (.leaf ⟨13,87⟩ ⟨120,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨-7,91⟩ ⟨132,4⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨15,88⟩ ⟨128,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨5,92⟩ ⟨144,8⟩ ⟨0,0⟩ 3))))
private theorem c_100 : checkTwoVarTree false (475136) (909312) (16384) (8192) (-1032192) (-139264) (16384) (8192) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY3 t_99 t_100
private theorem c_101 : checkTwoVarTree false (475136) (909312) (16384) (8192) (-1032192) (-147456) (16384) (16384) t_101 = true := combine_splitY3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.leaf ⟨96,-18⟩ ⟨-18,-139⟩ ⟨0,0⟩ 4)
private theorem c_102 : checkTwoVarTree false (475136) (909312) (16384) (8192) (-999424) (-147456) (16384) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX3 t_101 t_102
private theorem c_103 : checkTwoVarTree false (475136) (909312) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_103 = true := combine_splitX3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitY2 t_98 t_103
private theorem c_104 : checkTwoVarTree false (475136) (901120) (16384) (16384) (-1015808) (-147456) (32768) (16384) t_104 = true := combine_splitY2 (by decide) c_98 c_103
private def t_105 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,4⟩ 6) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨118,-16⟩ 5) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨118,-16⟩ 5)))) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,-12⟩ 4) (.splitY3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,14⟩ 8) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,12⟩ 6)) (.splitX2 (.leaf ⟨-3,89⟩ ⟨128,12⟩ ⟨0,0⟩ 4) (.leaf ⟨-9,93⟩ ⟨140,8⟩ ⟨0,0⟩ 3)))))
private theorem c_105 : checkTwoVarTree false (507904) (892928) (16384) (8192) (-1032192) (-147456) (16384) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.leaf ⟨96,-20⟩ ⟨-20,-141⟩ ⟨0,0⟩ 4)
private theorem c_106 : checkTwoVarTree false (507904) (892928) (16384) (8192) (-999424) (-147456) (16384) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX3 t_105 t_106
private theorem c_107 : checkTwoVarTree false (507904) (892928) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_107 = true := combine_splitX3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨106,-12⟩ 3) (.splitY3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,-8⟩ 7) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,-4⟩ 6)) (.leaf ⟨13,63⟩ ⟨106,-18⟩ ⟨0,0⟩ 5)))
private theorem c_108 : checkTwoVarTree false (507904) (909312) (16384) (8192) (-1032192) (-155648) (16384) (8192) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,-32⟩ 5) (.splitY3 (.splitX2 (.leaf ⟨25,80⟩ ⟨146,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨17,65⟩ ⟨124,-12⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨13,79⟩ ⟨136,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨17,65⟩ ⟨128,-8⟩ ⟨0,0⟩ 3))))
private theorem c_109 : checkTwoVarTree false (507904) (909312) (16384) (8192) (-1032192) (-139264) (16384) (8192) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY3 t_108 t_109
private theorem c_110 : checkTwoVarTree false (507904) (909312) (16384) (8192) (-1032192) (-147456) (16384) (16384) t_110 = true := combine_splitY3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.leaf ⟨96,-20⟩ ⟨-32,-157⟩ ⟨0,0⟩ 3)
private theorem c_111 : checkTwoVarTree false (507904) (909312) (16384) (8192) (-999424) (-147456) (16384) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitX3 t_110 t_111
private theorem c_112 : checkTwoVarTree false (507904) (909312) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_112 = true := combine_splitX3 (by decide) c_110 c_111
private def t_113 : TwoVarTree := .splitY2 t_107 t_112
private theorem c_113 : checkTwoVarTree false (507904) (901120) (16384) (16384) (-1015808) (-147456) (32768) (16384) t_113 = true := combine_splitY2 (by decide) c_107 c_112
private def t_114 : TwoVarTree := .splitX2 t_104 t_113
private theorem c_114 : checkTwoVarTree false (491520) (901120) (32768) (16384) (-1015808) (-147456) (32768) (16384) t_114 = true := combine_splitX2 (by decide) c_104 c_113
private def t_115 : TwoVarTree := .splitY2 t_97 t_114
private theorem c_115 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-1015808) (-147456) (32768) (16384) t_115 = true := combine_splitY2 (by decide) c_97 c_114
private def t_116 : TwoVarTree := .splitX2 t_92 t_115
private theorem c_116 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-1015808) (-147456) (32768) (16384) t_116 = true := combine_splitX2 (by decide) c_92 c_115
private def t_117 : TwoVarTree := .splitY2 t_91 t_116
private theorem c_117 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-1015808) (-147456) (32768) (16384) t_117 = true := combine_splitY2 (by decide) c_91 c_116
private def t_118 : TwoVarTree := .splitY3 t_90 t_117
private theorem c_118 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-1015808) (-163840) (32768) (32768) t_118 = true := combine_splitY3 (by decide) c_90 c_117
private def t_119 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨112,-2⟩ ⟨5,-45⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨9,-52⟩ ⟨0,0⟩ 2))))
private theorem c_119 : checkTwoVarTree false (425984) (802816) (32768) (16384) (-950272) (-163840) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨57,3⟩ ⟨4,-28⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨5,-47⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨16,0⟩ ⟨1,-9⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨140,0⟩ ⟨12,-79⟩ ⟨0,0⟩ 3))) (.leaf ⟨116,-4⟩ ⟨7,-65⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨112,4⟩ ⟨7,-62⟩ ⟨0,0⟩ 4) (.leaf ⟨118,2⟩ ⟨11,-75⟩ ⟨0,0⟩ 4))))
private theorem c_120 : checkTwoVarTree false (425984) (835584) (32768) (16384) (-950272) (-163840) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitY2 t_119 t_120
private theorem c_121 : checkTwoVarTree false (425984) (819200) (32768) (32768) (-950272) (-163840) (32768) (32768) t_121 = true := combine_splitY2 (by decide) c_119 c_120
private def t_122 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨11,-46⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨11,-46⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.splitY3 (.leafQ3 8) (.splitX3 .skip (.leaf ⟨112,-4⟩ ⟨13,-63⟩ ⟨0,0⟩ 3))) (.leaf ⟨116,-4⟩ ⟨13,-64⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨138,2⟩ ⟨21,-78⟩ ⟨0,0⟩ 3)) (.leaf ⟨132,2⟩ ⟨21,-75⟩ ⟨0,0⟩ 7)) (.leaf ⟨94,2⟩ ⟨15,-54⟩ ⟨0,0⟩ 2))))
private theorem c_122 : checkTwoVarTree false (491520) (802816) (32768) (16384) (-950272) (-163840) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨16,-73⟩ ⟨0,0⟩ 5) (.leaf ⟨104,0⟩ ⟨15,-72⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨100,2⟩ ⟨19,-71⟩ ⟨0,0⟩ 5) (.leaf ⟨26,131⟩ ⟨112,4⟩ ⟨0,0⟩ 3)))
private theorem c_123 : checkTwoVarTree false (491520) (835584) (32768) (16384) (-950272) (-163840) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY2 t_122 t_123
private theorem c_124 : checkTwoVarTree false (491520) (819200) (32768) (32768) (-950272) (-163840) (32768) (32768) t_124 = true := combine_splitY2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := .splitX2 t_121 t_124
private theorem c_125 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-950272) (-163840) (32768) (32768) t_125 = true := combine_splitX2 (by decide) c_121 c_124
private def t_126 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨7,-74⟩ ⟨0,0⟩ 4) (.leaf ⟨-29,70⟩ ⟨56,20⟩ ⟨0,0⟩ 7)) (.splitY2 (.leaf ⟨64,0⟩ ⟨5,-36⟩ ⟨0,0⟩ 3) (.leaf ⟨13,35⟩ ⟨32,-6⟩ ⟨0,0⟩ 5))) (.splitX2 (.splitY2 (.leaf ⟨-16,139⟩ ⟨128,16⟩ ⟨0,0⟩ 4) (.leaf ⟨61,3⟩ ⟨6,-68⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨15,-127⟩ ⟨0,0⟩ 4)))
private theorem c_126 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-950272) (-163840) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨124,12⟩ ⟨21,-107⟩ ⟨0,0⟩ 4) (.leaf ⟨62,2⟩ ⟨12,-63⟩ ⟨0,0⟩ 3)) (.leaf ⟨24,56⟩ ⟨64,-17⟩ ⟨0,0⟩ 6)) (.splitX2 (.leaf ⟨12,99⟩ ⟨128,4⟩ ⟨0,0⟩ 4) (.leaf ⟨96,16⟩ ⟨46,-141⟩ ⟨0,0⟩ 3)))
private theorem c_127 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-950272) (-163840) (32768) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitX2 t_126 t_127
private theorem c_128 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-950272) (-163840) (32768) (32768) t_128 = true := combine_splitX2 (by decide) c_126 c_127
private def t_129 : TwoVarTree := .splitY2 t_125 t_128
private theorem c_129 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-950272) (-163840) (32768) (32768) t_129 = true := combine_splitY2 (by decide) c_125 c_128
private def t_130 : TwoVarTree := .splitX3 t_118 t_129
private theorem c_130 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-983040) (-163840) (65536) (32768) t_130 = true := combine_splitX3 (by decide) c_118 c_129
private def t_131 : TwoVarTree := .splitX2 t_71 t_130
private theorem c_131 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-983040) (-163840) (65536) (32768) t_131 = true := combine_splitX2 (by decide) c_71 c_130
private def t_132 : TwoVarTree := .splitY3 t_58 t_131
private theorem c_132 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-983040) (-196608) (65536) (65536) t_132 = true := combine_splitY3 (by decide) c_58 c_131

def s2_tree_102 : TwoVarTree := t_132
theorem s2_cert_102 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-983040) (-196608) (65536) (65536) s2_tree_102 = true := c_132

end DualSmale
