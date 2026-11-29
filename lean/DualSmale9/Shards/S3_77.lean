import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨62,7⟩ ⟨-1,-2⟩ ⟨0,1⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_0 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-851968) (294912) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨0,1⟩ 5) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨2,-9⟩ 4)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨134,34⟩ ⟨6,-11⟩ 4)) .skip)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨0,1⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨64,2⟩ ⟨0,0⟩ ⟨0,1⟩ 3))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_1 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-851968) (360448) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-851968) (327680) (65536) (65536) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (-65536) (819200) (65536) (32768) (-851968) (294912) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.splitX2 (.splitY3 (.leaf ⟨188,88⟩ ⟨0,-11⟩ ⟨-2,2⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_4 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-851968) (294912) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨27,7⟩ ⟨0,-2⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨0,-1⟩ ⟨0,0⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_5 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-851968) (294912) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-65536) (884736) (65536) (32768) (-851968) (294912) (65536) (32768) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-851968) (294912) (65536) (32768) t_7 = true := combine_splitY2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨65,2⟩ ⟨0,0⟩ ⟨0,1⟩ 4)))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_8 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-851968) (360448) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-851968) (327680) (65536) (65536) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_2 t_9
private theorem c_10 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-851968) (327680) (65536) (65536) t_10 = true := combine_splitX2 (by decide) c_2 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨62,7⟩ ⟨-2,-2⟩ ⟨0,1⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_11 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-851968) (294912) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨158,-2⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨2,-3⟩ 4)) (.leaf ⟨1,0⟩ ⟨186,-48⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨4,-7⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨4,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨6,-7⟩ 4))) (.leaf ⟨1,0⟩ ⟨186,-32⟩ ⟨2,-6⟩ 3)))
private theorem c_12 : checkTwoVarTree true (-245760) (925696) (16384) (8192) (-884736) (360448) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨202,-72⟩ ⟨0,0⟩ 3)))
private theorem c_13 : checkTwoVarTree true (-245760) (942080) (16384) (8192) (-884736) (360448) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-245760) (933888) (16384) (16384) (-884736) (360448) (32768) (32768) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,0⟩ ⟨132,8⟩ ⟨2,-5⟩ 4)) (.leaf ⟨1,0⟩ ⟨176,-48⟩ ⟨0,-8⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨2,-4⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨122,-4⟩ ⟨3,-10⟩ 4))) (.leaf ⟨1,0⟩ ⟨164,-16⟩ ⟨1,-2⟩ 4)))
private theorem c_15 : checkTwoVarTree true (-212992) (925696) (16384) (8192) (-884736) (360448) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨152,-16⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨124,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨152,-2⟩ ⟨2,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨3,-5⟩ 4)) (.leaf ⟨1,0⟩ ⟨218,-6⟩ ⟨3,-3⟩ 3)))
private theorem c_16 : checkTwoVarTree true (-212992) (942080) (16384) (8192) (-884736) (360448) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-212992) (933888) (16384) (16384) (-884736) (360448) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX2 t_14 t_17
private theorem c_18 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-884736) (360448) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_14 c_17
private def t_19 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_19 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-819200) (360448) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-851968) (360448) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY3 t_11 t_20
private theorem c_21 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-851968) (327680) (65536) (65536) t_21 = true := combine_splitY3 (by decide) c_11 c_20
private def t_22 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨214,-90⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨218,22⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨218,-12⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_22 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-851968) (294912) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨162,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨204,-68⟩ ⟨0,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨218,6⟩ ⟨4,-4⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_23 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-851968) (360448) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-851968) (327680) (65536) (65536) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-851968) (327680) (65536) (65536) t_25 = true := combine_splitY2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨64,0⟩ ⟨-2,-2⟩ ⟨0,1⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨174,-32⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨170,-16⟩ ⟨1,-1⟩ 6))) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.leaf ⟨65,16⟩ ⟨-1,-3⟩ ⟨0,1⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨178,20⟩ ⟨3,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨156,0⟩ ⟨0,-1⟩ 3)))))
private theorem c_26 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-884736) (294912) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_27 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-819200) (294912) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-851968) (294912) (65536) (32768) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨140,16⟩ ⟨3,-9⟩ 5) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨1,-1⟩ 4))) (.leaf ⟨1,0⟩ ⟨168,-16⟩ ⟨1,-1⟩ 4)) (.splitX3 .skip (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨0,1⟩ 2)))
private theorem c_29 : checkTwoVarTree true (-180224) (925696) (16384) (8192) (-884736) (360448) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨136,-24⟩ ⟨1,-3⟩ 4)) (.leaf ⟨1,0⟩ ⟨218,6⟩ ⟨3,-4⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨154,16⟩ ⟨4,-5⟩ 4) (.leaf ⟨1,0⟩ ⟨144,2⟩ ⟨4,-5⟩ 6)) (.leaf ⟨1,0⟩ ⟨174,-48⟩ ⟨2,-3⟩ 4)))
private theorem c_30 : checkTwoVarTree true (-180224) (942080) (16384) (8192) (-884736) (360448) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-180224) (933888) (16384) (16384) (-884736) (360448) (32768) (32768) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,6⟩ ⟨1,-5⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨116,-8⟩ ⟨1,-7⟩ 3))) (.leaf ⟨58,12⟩ ⟨-1,-3⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨0,1⟩ 3)))
private theorem c_32 : checkTwoVarTree true (-147456) (925696) (16384) (8192) (-884736) (360448) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨144,4⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨136,-2⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,1⟩ ⟨132,0⟩ ⟨0,-1⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,-8⟩ ⟨3,-5⟩ 6) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨2,-7⟩ 5)) (.splitX2 (.leaf ⟨1,1⟩ ⟨136,14⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,1⟩ ⟨140,16⟩ ⟨2,-3⟩ 4))))
private theorem c_33 : checkTwoVarTree true (-147456) (942080) (16384) (8192) (-884736) (360448) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-147456) (933888) (16384) (16384) (-884736) (360448) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_31 t_34
private theorem c_35 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-884736) (360448) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_36 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-819200) (360448) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-851968) (360448) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitY3 t_28 t_37
private theorem c_38 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-851968) (327680) (65536) (65536) t_38 = true := combine_splitY3 (by decide) c_28 c_37
private def t_39 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨218,22⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨204,-88⟩ ⟨0,-2⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨218,22⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨154,-16⟩ ⟨0,-1⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_39 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-851968) (294912) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨154,-54⟩ ⟨1,-2⟩ 5) (.splitX3 (.leaf ⟨1,0⟩ ⟨184,4⟩ ⟨4,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨200,2⟩ ⟨2,-2⟩ 3))) (.leaf ⟨1,0⟩ ⟨218,14⟩ ⟨3,-4⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨212,24⟩ ⟨2,-3⟩ 6) (.splitX3 (.leaf ⟨1,0⟩ ⟨148,-20⟩ ⟨1,-3⟩ 5) (.leaf ⟨1,1⟩ ⟨162,0⟩ ⟨1,-1⟩ 4))) (.leaf ⟨1,0⟩ ⟨218,22⟩ ⟨4,-4⟩ 5)))
private theorem c_40 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-884736) (360448) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_41 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-819200) (360448) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-851968) (360448) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY3 t_39 t_42
private theorem c_43 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-851968) (327680) (65536) (65536) t_43 = true := combine_splitY3 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .splitY2 t_38 t_43
private theorem c_44 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-851968) (327680) (65536) (65536) t_44 = true := combine_splitY2 (by decide) c_38 c_43
private def t_45 : TwoVarTree := .splitX2 t_25 t_44
private theorem c_45 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-851968) (327680) (65536) (65536) t_45 = true := combine_splitX2 (by decide) c_25 c_44
private def t_46 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,1⟩ ⟨200,-56⟩ ⟨0,0⟩ 3) (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨218,-34⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨218,-32⟩ ⟨0,0⟩ 7)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_46 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-851968) (327680) (65536) (65536) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_47 : checkTwoVarTree true (-229376) (1032192) (32768) (16384) (-851968) (327680) (65536) (65536) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-229376) (1015808) (32768) (32768) (-851968) (327680) (65536) (65536) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨1,0⟩ ⟨218,-90⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-90⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨1,-13⟩ ⟨0,0⟩ 2)))
private theorem c_49 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-851968) (327680) (65536) (65536) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨212,-48⟩ ⟨0,0⟩ 5) (.leaf ⟨1,2⟩ ⟨212,-44⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_50 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-851968) (327680) (65536) (65536) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-163840) (1015808) (32768) (32768) (-851968) (327680) (65536) (65536) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_48 t_51
private theorem c_52 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-851968) (327680) (65536) (65536) t_52 = true := combine_splitX2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := .splitY2 t_45 t_52
private theorem c_53 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-851968) (327680) (65536) (65536) t_53 = true := combine_splitY2 (by decide) c_45 c_52
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨65,2⟩ ⟨-2,-3⟩ ⟨0,1⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,-2⟩ ⟨0,-7⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨156,20⟩ ⟨-1,-10⟩ ⟨0,2⟩ 1))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨146,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨122,16⟩ ⟨0,-7⟩ 4)) (.leaf ⟨1,1⟩ ⟨180,0⟩ ⟨0,-1⟩ 3))))
private theorem c_54 : checkTwoVarTree true (-114688) (933888) (16384) (16384) (-884736) (294912) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨144,76⟩ ⟨3,-13⟩ ⟨-2,2⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,24⟩ ⟨1,-3⟩ 4) (.leaf ⟨1,0⟩ ⟨138,-16⟩ ⟨-1,-3⟩ 3)) (.leaf ⟨1,2⟩ ⟨184,8⟩ ⟨-1,-7⟩ 6))))
private theorem c_55 : checkTwoVarTree true (-81920) (933888) (16384) (16384) (-884736) (294912) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-884736) (294912) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_57 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-819200) (294912) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-851968) (294912) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨1,-2⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨94,16⟩ ⟨0,-4⟩ 5) (.leaf ⟨1,1⟩ ⟨86,4⟩ ⟨0,-2⟩ 5)))) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨112,22⟩ ⟨1,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨126,18⟩ ⟨1,-5⟩ 6))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨160,12⟩ ⟨1,-6⟩ 4))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_59 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-884736) (344064) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨146,-16⟩ ⟨2,-4⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨140,40⟩ ⟨3,-4⟩ 3) .skip))) .skip))
private theorem c_60 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-901120) (376832) (16384) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨0,1⟩ 5) (.splitX2 (.leaf ⟨1,1⟩ ⟨160,32⟩ ⟨3,-6⟩ 3) (.leaf ⟨1,0⟩ ⟨184,56⟩ ⟨5,-7⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨63,2⟩ ⟨0,0⟩ ⟨0,1⟩ 5) (.splitY2 (.leaf ⟨1,1⟩ ⟨102,20⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨144,54⟩ ⟨2,-4⟩ 3))) (.leaf ⟨1,0⟩ ⟨178,30⟩ ⟨2,-7⟩ 4)))
private theorem c_61 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-868352) (376832) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-884736) (376832) (32768) (16384) t_62 = true := combine_splitX3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY3 t_59 t_62
private theorem c_63 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-884736) (360448) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_59 c_62
private def t_64 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_64 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-819200) (360448) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-851968) (360448) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY3 t_58 t_65
private theorem c_66 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-851968) (327680) (65536) (65536) t_66 = true := combine_splitY3 (by decide) c_58 c_65
private def t_67 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨214,24⟩ ⟨1,-4⟩ 5) (.leaf ⟨1,1⟩ ⟨192,-16⟩ ⟨0,-1⟩ 4)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨154,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨216,-16⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨210,26⟩ ⟨2,-4⟩ 4)) (.leaf ⟨1,1⟩ ⟨208,-16⟩ ⟨0,-4⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_67 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-851968) (294912) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨184,44⟩ ⟨4,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨200,-16⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨146,-16⟩ ⟨2,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨148,58⟩ ⟨3,-4⟩ 4)) (.leaf ⟨1,1⟩ ⟨156,0⟩ ⟨1,-1⟩ 4))) (.leaf ⟨1,0⟩ ⟨154,-22⟩ ⟨1,-2⟩ 4))
private theorem c_68 : checkTwoVarTree true (-114688) (966656) (16384) (16384) (-884736) (360448) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨176,8⟩ ⟨0,-7⟩ 4) (.leaf ⟨1,2⟩ ⟨124,0⟩ ⟨1,-2⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨144,32⟩ ⟨2,-8⟩ 5) (.leaf ⟨1,1⟩ ⟨144,38⟩ ⟨2,-3⟩ 5)) (.leaf ⟨1,1⟩ ⟨144,-16⟩ ⟨0,-1⟩ 4))) (.splitY3 (.leaf ⟨1,1⟩ ⟨148,-16⟩ ⟨0,-1⟩ 7) (.splitX3 (.leaf ⟨1,1⟩ ⟨130,0⟩ ⟨0,-1⟩ 7) (.leaf ⟨1,2⟩ ⟨214,-2⟩ ⟨0,-1⟩ 4))))
private theorem c_69 : checkTwoVarTree true (-81920) (966656) (16384) (16384) (-884736) (360448) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-884736) (360448) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitX2 (.leaf ⟨1,1⟩ ⟨160,-88⟩ ⟨0,-2⟩ 6) (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_71 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-819200) (360448) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX3 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-851968) (360448) (65536) (32768) t_72 = true := combine_splitX3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY3 t_67 t_72
private theorem c_73 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-851968) (327680) (65536) (65536) t_73 = true := combine_splitY3 (by decide) c_67 c_72
private def t_74 : TwoVarTree := .splitY2 t_66 t_73
private theorem c_74 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-851968) (327680) (65536) (65536) t_74 = true := combine_splitY2 (by decide) c_66 c_73
private def t_75 : TwoVarTree := (.splitY3 (.leaf ⟨94,30⟩ ⟨-1,-5⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨1,1⟩ ⟨162,90⟩ ⟨3,-5⟩ 3) (.leaf ⟨1,2⟩ ⟨132,34⟩ ⟨1,-1⟩ 6))) (.leaf ⟨136,48⟩ ⟨1,-14⟩ ⟨-2,2⟩ 3)))
private theorem c_75 : checkTwoVarTree true (-49152) (933888) (16384) (16384) (-884736) (294912) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨128,8⟩ ⟨-1,-13⟩ ⟨-2,2⟩ 3) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨-1,-13⟩ ⟨0,0⟩ 4) .skip)) (.splitX2 (.leaf ⟨1,0⟩ ⟨140,6⟩ ⟨0,-3⟩ 3) (.leaf ⟨1,1⟩ ⟨136,12⟩ ⟨0,-3⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_76 : checkTwoVarTree true (-16384) (933888) (16384) (16384) (-884736) (294912) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-884736) (294912) (32768) (32768) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_78 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-819200) (294912) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-851968) (294912) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨218,30⟩ ⟨1,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨172,20⟩ ⟨1,-1⟩ 2) (.leaf ⟨1,2⟩ ⟨148,16⟩ ⟨1,-3⟩ 4)) (.leaf ⟨1,2⟩ ⟨152,-16⟩ ⟨0,-1⟩ 3))) (.leaf ⟨1,2⟩ ⟨170,0⟩ ⟨0,-1⟩ 7))
private theorem c_80 : checkTwoVarTree true (-49152) (966656) (16384) (16384) (-884736) (294912) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨150,0⟩ ⟨0,-1⟩ 6) (.splitX3 (.leaf ⟨1,1⟩ ⟨130,-16⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,2⟩ ⟨190,-6⟩ ⟨0,-2⟩ 3))) (.leaf ⟨1,2⟩ ⟨188,-12⟩ ⟨0,-1⟩ 6))
private theorem c_81 : checkTwoVarTree true (-16384) (966656) (16384) (16384) (-884736) (294912) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-884736) (294912) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_83 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-819200) (294912) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-851968) (294912) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitY2 t_79 t_84
private theorem c_85 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-851968) (294912) (65536) (32768) t_85 = true := combine_splitY2 (by decide) c_79 c_84
private def t_86 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨94,30⟩ ⟨-1,-5⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨156,48⟩ ⟨4,-7⟩ 4)))) (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-1,-13⟩ ⟨0,0⟩ 6)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨116,0⟩ ⟨0,-3⟩ 5))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_86 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-884736) (344064) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨158,14⟩ ⟨1,-2⟩ 5) (.leaf ⟨1,2⟩ ⟨154,18⟩ ⟨1,-2⟩ 5)) (.splitY2 (.splitX3 (.leaf ⟨1,0⟩ ⟨168,8⟩ ⟨0,-7⟩ 5) (.leaf ⟨1,2⟩ ⟨188,-8⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,2⟩ ⟨218,22⟩ ⟨0,-2⟩ 6)))
private theorem c_87 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-884736) (344064) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-884736) (344064) (32768) (16384) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨132,16⟩ ⟨1,-6⟩ 6) (.splitY2 (.leaf ⟨1,1⟩ ⟨126,20⟩ ⟨1,-6⟩ 4) (.leaf ⟨1,1⟩ ⟨134,22⟩ ⟨1,-2⟩ 3))) (.leaf ⟨1,1⟩ ⟨134,0⟩ ⟨0,-1⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨154,48⟩ ⟨2,-4⟩ 5) (.leaf ⟨1,2⟩ ⟨144,32⟩ ⟨0,-6⟩ 6)) (.splitX2 (.leaf ⟨1,2⟩ ⟨138,10⟩ ⟨0,-2⟩ 4) (.leaf ⟨1,2⟩ ⟨114,0⟩ ⟨0,-1⟩ 5)))))
private theorem c_89 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-901120) (376832) (16384) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨120,32⟩ ⟨1,-2⟩ 5) (.splitY3 (.leaf ⟨86,28⟩ ⟨-1,-5⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨116,12⟩ ⟨-1,-13⟩ ⟨0,2⟩ 3)))) (.splitX2 (.leaf ⟨1,1⟩ ⟨120,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,0⟩ ⟨150,10⟩ ⟨2,-3⟩ 3)))
private theorem c_90 : checkTwoVarTree true (-49152) (933888) (16384) (16384) (-868352) (376832) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-1,-13⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨78,28⟩ ⟨-1,-5⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨108,22⟩ ⟨0,-13⟩ ⟨0,2⟩ 2)))) (.leaf ⟨1,1⟩ ⟨178,76⟩ ⟨2,-3⟩ 5))
private theorem c_91 : checkTwoVarTree true (-16384) (933888) (16384) (16384) (-868352) (376832) (16384) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-868352) (376832) (16384) (16384) t_92 = true := combine_splitX2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitX2 (.leaf ⟨1,1⟩ ⟨218,78⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨218,24⟩ ⟨1,-2⟩ 5))
private theorem c_93 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-868352) (376832) (16384) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-868352) (376832) (16384) (16384) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX3 t_89 t_94
private theorem c_95 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-884736) (376832) (32768) (16384) t_95 = true := combine_splitX3 (by decide) c_89 c_94
private def t_96 : TwoVarTree := .splitY3 t_88 t_95
private theorem c_96 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-884736) (360448) (32768) (32768) t_96 = true := combine_splitY3 (by decide) c_88 c_95
private def t_97 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,1⟩ ⟨162,-90⟩ ⟨-2,0⟩ 7) (.splitY2 (.leaf ⟨1,4⟩ ⟨218,-16⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,4⟩ ⟨212,-44⟩ ⟨0,-1⟩ 4))))
private theorem c_97 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-819200) (360448) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX3 t_96 t_97
private theorem c_98 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-851968) (360448) (65536) (32768) t_98 = true := combine_splitX3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitY3 t_85 t_98
private theorem c_99 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-851968) (327680) (65536) (65536) t_99 = true := combine_splitY3 (by decide) c_85 c_98
private def t_100 : TwoVarTree := .splitX2 t_74 t_99
private theorem c_100 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-851968) (327680) (65536) (65536) t_100 = true := combine_splitX2 (by decide) c_74 c_99
private def t_101 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨180,-80⟩ ⟨0,-2⟩ 7) (.leaf ⟨1,1⟩ ⟨180,-84⟩ ⟨0,-2⟩ 7)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨168,-16⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨164,-54⟩ ⟨0,-2⟩ 4)) (.leaf ⟨1,0⟩ ⟨218,-18⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_101 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-851968) (327680) (65536) (65536) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨196,-90⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨204,-90⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_102 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-851968) (327680) (65536) (65536) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-851968) (327680) (65536) (65536) t_103 = true := combine_splitY2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨174,-90⟩ ⟨-2,-2⟩ 8) (.leaf ⟨1,2⟩ ⟨218,-26⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨130,-6⟩ ⟨1,-2⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨218,-24⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨188,-2⟩ ⟨0,-1⟩ 5)) (.leaf ⟨1,2⟩ ⟨218,-42⟩ ⟨0,-1⟩ 4))) (.leaf ⟨128,0⟩ ⟨-1,-13⟩ ⟨0,0⟩ 2)))
private theorem c_104 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-851968) (327680) (65536) (65536) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨160,-84⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_105 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-851968) (327680) (65536) (65536) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitY2 t_104 t_105
private theorem c_106 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-851968) (327680) (65536) (65536) t_106 = true := combine_splitY2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitX2 t_103 t_106
private theorem c_107 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-851968) (327680) (65536) (65536) t_107 = true := combine_splitX2 (by decide) c_103 c_106
private def t_108 : TwoVarTree := .splitY2 t_100 t_107
private theorem c_108 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-851968) (327680) (65536) (65536) t_108 = true := combine_splitY2 (by decide) c_100 c_107
private def t_109 : TwoVarTree := .splitX2 t_53 t_108
private theorem c_109 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-851968) (327680) (65536) (65536) t_109 = true := combine_splitX2 (by decide) c_53 c_108
private def t_110 : TwoVarTree := .splitY2 t_10 t_109
private theorem c_110 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-851968) (327680) (65536) (65536) t_110 = true := combine_splitY2 (by decide) c_10 c_109

def s3_tree_77 : TwoVarTree := t_110
theorem s3_cert_77 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-851968) (327680) (65536) (65536) s3_tree_77 = true := c_110

end DualSmale
