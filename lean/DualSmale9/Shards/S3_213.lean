import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-15,59⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))))) .skip))
private theorem c_0 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-884736) (425984) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨-5,26⟩ ⟨156,14⟩ ⟨1,0⟩ 3) (.leaf ⟨0,4⟩ ⟨168,-16⟩ ⟨1,-2⟩ 4))) .skip)))
private theorem c_1 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-901120) (409600) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨112,14⟩ ⟨5,-178⟩ ⟨0,0⟩ 3)))))
private theorem c_2 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-868352) (409600) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨132,28⟩ ⟨1,-3⟩ 4)) .skip)) (.splitY2 (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨120,20⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨100,18⟩ ⟨1,-3⟩ 5)) (.leaf ⟨20,59⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 4)))
private theorem c_3 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-868352) (409600) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,9⟩ ⟨16,0⟩ ⟨0,0⟩ 5) (.leaf ⟨5,69⟩ ⟨126,-18⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,64⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_4 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-868352) (409600) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-868352) (409600) (16384) (16384) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-868352) (409600) (16384) (16384) t_6 = true := combine_splitY2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitX3 t_1 t_6
private theorem c_7 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-884736) (409600) (32768) (16384) t_7 = true := combine_splitX3 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-901120) (442368) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .skip
private theorem c_9 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-868352) (442368) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨104,26⟩ ⟨1,-3⟩ 5)) (.splitY2 (.leaf ⟨0,6⟩ ⟨172,8⟩ ⟨1,-2⟩ 3) (.leaf ⟨-4,21⟩ ⟨162,22⟩ ⟨1,0⟩ 2)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-7⟩ 3))))))
private theorem c_10 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-868352) (442368) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,2⟩ ⟨140,12⟩ ⟨1,-2⟩ 3) .skip)) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨160,0⟩ ⟨1,-2⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨144,16⟩ ⟨1,-2⟩ 3) (.leaf ⟨-1,31⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,63⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_11 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-868352) (442368) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-868352) (442368) (16384) (16384) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-868352) (442368) (16384) (16384) t_13 = true := combine_splitY2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitX3 t_8 t_13
private theorem c_14 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-884736) (442368) (32768) (16384) t_14 = true := combine_splitX3 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitY3 t_7 t_14
private theorem c_15 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-884736) (425984) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_7 c_14
private def t_16 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,12⟩ ⟨136,4⟩ ⟨1,0⟩ 3))) .skip))
private theorem c_16 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-901120) (409600) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨4,9⟩ ⟨124,-8⟩ ⟨1,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨0,5⟩ ⟨120,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨144,0⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨0,2⟩ ⟨122,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨140,2⟩ ⟨1,-2⟩ 3))))
private theorem c_17 : checkTwoVarTree true (344064) (901120) (16384) (16384) (-901120) (409600) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-9,35⟩ ⟨182,34⟩ ⟨1,1⟩ 3) (.splitY2 (.leaf ⟨1,15⟩ ⟨148,-6⟩ ⟨1,0⟩ 2) (.leaf ⟨1,3⟩ ⟨156,-16⟩ ⟨1,-2⟩ 4))) (.leaf ⟨0,1⟩ ⟨132,64⟩ ⟨1,0⟩ 4))
private theorem c_18 : checkTwoVarTree true (376832) (901120) (16384) (16384) (-901120) (409600) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-901120) (409600) (16384) (16384) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY2 t_16 t_19
private theorem c_20 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-901120) (409600) (16384) (16384) t_20 = true := combine_splitY2 (by decide) c_16 c_19
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨-3,124⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,42⟩ ⟨64,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨-20,87⟩ ⟨144,12⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨104,36⟩ ⟨37,-151⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,87⟩ ⟨136,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨4,28⟩ ⟨176,-24⟩ ⟨1,0⟩ 4)))
private theorem c_21 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-868352) (409600) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨142,8⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨172,0⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,1⟩ ⟨196,32⟩ ⟨1,-2⟩ 6)) (.splitY2 (.leaf ⟨0,1⟩ ⟨202,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨-2,8⟩ ⟨188,72⟩ ⟨1,-1⟩ 3)))
private theorem c_22 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-868352) (409600) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-868352) (409600) (16384) (16384) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX3 t_20 t_23
private theorem c_24 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-884736) (409600) (32768) (16384) t_24 = true := combine_splitX3 (by decide) c_20 c_23
private def t_25 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨144,10⟩ ⟨1,-2⟩ 3)))) .skip) (.splitY2 (.splitY3 (.leaf ⟨2,7⟩ ⟨178,14⟩ ⟨2,-1⟩ 3) .skip) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨200,16⟩ ⟨2,-5⟩ 3)) .skip) (.leaf ⟨0,3⟩ ⟨162,30⟩ ⟨2,-3⟩ 3)) (.leaf ⟨1,7⟩ ⟨144,26⟩ ⟨1,0⟩ 3)))))
private theorem c_25 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-901120) (442368) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,4⟩ ⟨180,4⟩ ⟨2,-3⟩ 5))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,15⟩ ⟨128,-4⟩ ⟨1,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨4,12⟩ ⟨190,14⟩ ⟨2,-1⟩ 2) (.leaf ⟨-1,26⟩ ⟨158,4⟩ ⟨1,0⟩ 2)) (.leaf ⟨3,5⟩ ⟨152,-16⟩ ⟨1,-1⟩ 3))))
private theorem c_26 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-868352) (442368) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨134,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,2⟩ ⟨176,0⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨-5,42⟩ ⟨160,16⟩ ⟨1,1⟩ 3) (.leaf ⟨-6,61⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨144,28⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,33⟩ ⟨138,-28⟩ ⟨0,-1⟩ 3))) (.splitY2 (.leaf ⟨4,9⟩ ⟨150,4⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨216,20⟩ ⟨1,-2⟩ 4)))
private theorem c_27 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-868352) (442368) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-868352) (442368) (16384) (16384) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX3 t_25 t_28
private theorem c_29 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-884736) (442368) (32768) (16384) t_29 = true := combine_splitX3 (by decide) c_25 c_28
private def t_30 : TwoVarTree := .splitY3 t_24 t_29
private theorem c_30 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-884736) (425984) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_24 c_29
private def t_31 : TwoVarTree := .splitX2 t_15 t_30
private theorem c_31 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-884736) (425984) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_15 c_30
private def t_32 : TwoVarTree := .splitY2 t_0 t_31
private theorem c_32 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-884736) (425984) (32768) (32768) t_32 = true := combine_splitY2 (by decide) c_0 c_31
private def t_33 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_33 : checkTwoVarTree true (294912) (802816) (32768) (16384) (-819200) (425984) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-4,-87⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨-21,123⟩ ⟨128,16⟩ ⟨0,0⟩ 4)))) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨1,-85⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨114,0⟩ ⟨1,-104⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨63,0⟩ ⟨0,-64⟩ ⟨0,0⟩ 4) (.leaf ⟨7,0⟩ ⟨0,-8⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨12,111⟩ ⟨128,-16⟩ ⟨0,0⟩ 3)))))
private theorem c_34 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-819200) (425984) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-819200) (425984) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨4,-53⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨64,0⟩ ⟨3,-43⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨114,0⟩ ⟨7,-100⟩ ⟨0,0⟩ 4)))) (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨6,-43⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨11,-84⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨132,0⟩ ⟨16,-127⟩ ⟨0,0⟩ 3)))))
private theorem c_36 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-819200) (425984) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨67,0⟩ ⟨4,-64⟩ ⟨0,0⟩ 8) (.leaf ⟨16,0⟩ ⟨1,-16⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨9,123⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨112,4⟩ ⟨7,-128⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨66,4⟩ ⟨5,-80⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,28⟩ ⟨36,-5⟩ ⟨0,0⟩ 3))))
private theorem c_37 : checkTwoVarTree true (344064) (835584) (16384) (16384) (-819200) (425984) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨28,117⟩ ⟨128,-16⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨112,12⟩ ⟨18,-127⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,61⟩ ⟨76,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨112,-6⟩ ⟨10,-151⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨128,0⟩ ⟨15,-127⟩ ⟨0,0⟩ 4) (.leaf ⟨7,42⟩ ⟨64,-1⟩ ⟨0,0⟩ 3))))
private theorem c_38 : checkTwoVarTree true (376832) (835584) (16384) (16384) (-819200) (425984) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-819200) (425984) (32768) (32768) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY2 t_36 t_39
private theorem c_40 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-819200) (425984) (32768) (32768) t_40 = true := combine_splitY2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitX2 t_35 t_40
private theorem c_41 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-819200) (425984) (32768) (32768) t_41 = true := combine_splitX2 (by decide) c_35 c_40
private def t_42 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨56,-2⟩ ⟨-3,-66⟩ ⟨0,0⟩ 3)) (.leaf ⟨112,0⟩ ⟨-7,-136⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 3)))
private theorem c_42 : checkTwoVarTree true (278528) (860160) (16384) (8192) (-819200) (425984) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨32,79⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨33,83⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨112,0⟩ ⟨-7,-160⟩ ⟨0,0⟩ 3)) (.leaf ⟨-4,57⟩ ⟨90,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨32,81⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)) (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 2)) (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 2)))
private theorem c_43 : checkTwoVarTree true (278528) (876544) (16384) (8192) (-819200) (425984) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (278528) (868352) (16384) (16384) (-819200) (425984) (32768) (32768) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,49⟩ ⟨64,-8⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 .skip (.leaf ⟨48,10⟩ ⟨11,-64⟩ ⟨0,0⟩ 4)) (.leaf ⟨112,0⟩ ⟨-1,-162⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨3,55⟩ ⟨88,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨7,90⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨4,48⟩ ⟨162,-16⟩ ⟨0,-1⟩ 3))))
private theorem c_45 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-819200) (425984) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-819200) (425984) (32768) (32768) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨11,29⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,3⟩ ⟨202,28⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,1⟩ ⟨102,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨21,56⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨2,2⟩ ⟨180,24⟩ ⟨1,-5⟩ 5)) (.leaf ⟨21,57⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 3)) (.leaf ⟨-7,66⟩ ⟨138,8⟩ ⟨0,0⟩ 3)))
private theorem c_47 : checkTwoVarTree true (278528) (892928) (16384) (8192) (-819200) (425984) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨-5,-64⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-7⟩ 5) (.leaf ⟨5,11⟩ ⟨130,-90⟩ ⟨0,-1⟩ 2)) (.leaf ⟨0,3⟩ ⟨214,54⟩ ⟨1,-3⟩ 3)) (.leaf ⟨0,1⟩ ⟨92,16⟩ ⟨0,-1⟩ 3)))
private theorem c_48 : checkTwoVarTree true (278528) (909312) (16384) (8192) (-819200) (425984) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-819200) (425984) (32768) (32768) t_49 = true := combine_splitY2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,65⟩ ⟨126,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨3,63⟩ ⟨120,-16⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,51⟩ ⟨126,-2⟩ ⟨0,0⟩ 4))
private theorem c_50 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-819200) (425984) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-819200) (425984) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY2 t_46 t_51
private theorem c_52 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-819200) (425984) (32768) (32768) t_52 = true := combine_splitY2 (by decide) c_46 c_51
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨48,4⟩ ⟨5,-68⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨11,78⟩ ⟨126,-16⟩ ⟨0,0⟩ 3))) (.leaf ⟨-2,23⟩ ⟨32,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨5,45⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨5,63⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))
private theorem c_53 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-819200) (425984) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-7,65⟩ ⟨144,10⟩ ⟨0,0⟩ 4) (.leaf ⟨3,21⟩ ⟨60,-8⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨2,13⟩ ⟨216,62⟩ ⟨1,0⟩ 3) (.leaf ⟨1,44⟩ ⟨152,0⟩ ⟨0,0⟩ 3)))
private theorem c_54 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-819200) (425984) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-819200) (425984) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX2 t_52 t_55
private theorem c_56 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-819200) (425984) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .splitY2 t_41 t_56
private theorem c_57 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-819200) (425984) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_41 c_56
private def t_58 : TwoVarTree := .splitX3 t_32 t_57
private theorem c_58 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-851968) (425984) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_32 c_57
private def t_59 : TwoVarTree := .skip
private theorem c_59 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-884736) (491520) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨-2,61⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨74,-10⟩ ⟨0,-2⟩ 7))))))) .skip)
private theorem c_60 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-884736) (491520) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨124,56⟩ ⟨1,0⟩ 3))) .skip)))
private theorem c_61 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-901120) (475136) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨2,12⟩ ⟨142,8⟩ ⟨1,0⟩ 2)))) .skip))
private theorem c_62 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-868352) (475136) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨158,0⟩ ⟨1,-3⟩ 6))) (.splitX2 (.leaf ⟨1,1⟩ ⟨164,16⟩ ⟨1,-2⟩ 7) (.leaf ⟨-5,21⟩ ⟨168,18⟩ ⟨1,0⟩ 3)))
private theorem c_63 : checkTwoVarTree true (344064) (901120) (16384) (16384) (-868352) (475136) (16384) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨148,14⟩ ⟨1,-3⟩ 3)) .skip) (.splitY3 (.leaf ⟨0,1⟩ ⟨138,10⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨122,10⟩ ⟨1,-3⟩ 5))) (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨142,4⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨140,4⟩ ⟨1,-2⟩ 3)) (.splitY3 (.leaf ⟨-1,3⟩ ⟨130,68⟩ ⟨1,0⟩ 2) (.leaf ⟨2,5⟩ ⟨136,24⟩ ⟨1,0⟩ 2)))) (.leaf ⟨0,3⟩ ⟨154,26⟩ ⟨1,-1⟩ 3))
private theorem c_64 : checkTwoVarTree true (376832) (901120) (16384) (16384) (-868352) (475136) (16384) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-868352) (475136) (16384) (16384) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY2 t_62 t_65
private theorem c_66 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-868352) (475136) (16384) (16384) t_66 = true := combine_splitY2 (by decide) c_62 c_65
private def t_67 : TwoVarTree := .splitX3 t_61 t_66
private theorem c_67 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-884736) (475136) (32768) (16384) t_67 = true := combine_splitX3 (by decide) c_61 c_66
private def t_68 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-5,21⟩ ⟨152,4⟩ ⟨1,0⟩ 3))) .skip) (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨120,16⟩ ⟨1,-3⟩ 4) .skip) (.leaf ⟨-2,21⟩ ⟨152,-16⟩ ⟨1,0⟩ 2)) (.leaf ⟨1,3⟩ ⟨120,52⟩ ⟨1,0⟩ 3))))))
private theorem c_68 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-884736) (507904) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-884736) (491520) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitX2 t_60 t_69
private theorem c_70 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-884736) (491520) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_60 c_69
private def t_71 : TwoVarTree := .splitY2 t_59 t_70
private theorem c_71 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-884736) (491520) (32768) (32768) t_71 = true := combine_splitY2 (by decide) c_59 c_70
private def t_72 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨64,0⟩ ⟨1,-64⟩ ⟨0,0⟩ 4))))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨16,0⟩ ⟨1,-16⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨16,-127⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨96,16⟩ ⟨31,-143⟩ ⟨0,0⟩ 4))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-7,84⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,-28⟩ ⟨-53,-149⟩ ⟨0,0⟩ 6))))))))
private theorem c_72 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-819200) (491520) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨17,39⟩ ⟨64,0⟩ ⟨0,0⟩ 5) .skip)) (.leaf ⟨-1,110⟩ ⟨146,0⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨1,-128⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,40⟩ ⟨154,-8⟩ ⟨1,0⟩ 2))) (.leaf ⟨2,3⟩ ⟨86,-34⟩ ⟨0,-1⟩ 5))))
private theorem c_73 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-819200) (475136) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-7⟩ 4)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-5,-128⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨0,-1⟩ 6))))) (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,3⟩ ⟨202,90⟩ ⟨2,-1⟩ 6))
private theorem c_74 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-819200) (475136) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,60⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨0,61⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,62⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,1⟩ ⟨72,0⟩ ⟨0,-1⟩ 4)) (.splitX3 (.leaf ⟨1,23⟩ ⟨144,-30⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,1⟩ ⟨118,0⟩ ⟨0,-1⟩ 3)))
private theorem c_75 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-819200) (475136) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-819200) (475136) (32768) (16384) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitY2 t_73 t_76
private theorem c_77 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-819200) (475136) (32768) (16384) t_77 = true := combine_splitY2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨-1,20⟩ ⟨114,-6⟩ ⟨0,-1⟩ 6) (.splitY2 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨154,20⟩ ⟨0,-8⟩ 4)) (.leaf ⟨0,1⟩ ⟨174,36⟩ ⟨0,-8⟩ 6))))) .skip) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨0,3⟩ ⟨150,68⟩ ⟨3,-3⟩ 2) .skip))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨188,2⟩ ⟨0,-5⟩ 4) .skip) (.leaf ⟨0,3⟩ ⟨202,-14⟩ ⟨-1,-7⟩ 7)) (.leaf ⟨1,3⟩ ⟨76,-16⟩ ⟨0,-1⟩ 3)))))
private theorem c_78 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-835584) (507904) (16384) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-9,-128⟩ ⟨0,0⟩ 3)) .skip)) (.leaf ⟨-3,86⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨8,1⟩ ⟨0,-13⟩ ⟨0,0⟩ 6))) (.splitX2 (.leaf ⟨4,89⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-7,60⟩ ⟨152,0⟩ ⟨0,-1⟩ 4))))
private theorem c_79 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-802816) (507904) (16384) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨11,28⟩ ⟨64,0⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨23,59⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-9⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨-2,31⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨32,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 4)) (.leaf ⟨32,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 5)))
private theorem c_80 : checkTwoVarTree true (278528) (892928) (16384) (8192) (-802816) (507904) (16384) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨7,10⟩ ⟨110,-86⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,5⟩ ⟨98,-4⟩ ⟨0,-1⟩ 2)) (.leaf ⟨-3,24⟩ ⟨144,-4⟩ ⟨0,-1⟩ 3))
private theorem c_81 : checkTwoVarTree true (278528) (909312) (16384) (8192) (-802816) (507904) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-802816) (507904) (16384) (16384) t_82 = true := combine_splitY2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitY2 (.leaf ⟨3,64⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,41⟩ ⟨120,-8⟩ ⟨0,0⟩ 3))
private theorem c_83 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-802816) (507904) (16384) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-802816) (507904) (16384) (16384) t_84 = true := combine_splitX2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitY2 t_79 t_84
private theorem c_85 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-802816) (507904) (16384) (16384) t_85 = true := combine_splitY2 (by decide) c_79 c_84
private def t_86 : TwoVarTree := .splitX3 t_78 t_85
private theorem c_86 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-819200) (507904) (32768) (16384) t_86 = true := combine_splitX3 (by decide) c_78 c_85
private def t_87 : TwoVarTree := .splitY3 t_77 t_86
private theorem c_87 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-819200) (491520) (32768) (32768) t_87 = true := combine_splitY3 (by decide) c_77 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,83⟩ ⟨128,-16⟩ ⟨0,0⟩ 4))) (.leaf ⟨3,30⟩ ⟨48,-4⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨-13,86⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨86,20⟩ ⟨1,-1⟩ 3)) (.leaf ⟨-5,64⟩ ⟨134,8⟩ ⟨0,0⟩ 3)))
private theorem c_88 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-819200) (475136) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨96,-8⟩ ⟨-30,-141⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨138,4⟩ ⟨1,-2⟩ 4)) (.leaf ⟨-7,24⟩ ⟨148,48⟩ ⟨1,0⟩ 3)) (.leaf ⟨3,39⟩ ⟨72,-4⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨142,10⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨150,14⟩ ⟨1,-2⟩ 3)) (.leaf ⟨5,51⟩ ⟨122,-6⟩ ⟨0,0⟩ 3)))
private theorem c_89 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-819200) (475136) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-819200) (475136) (32768) (16384) t_90 = true := combine_splitX2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨170,18⟩ ⟨1,-6⟩ 4)))) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨0,3⟩ ⟨142,4⟩ ⟨1,-2⟩ 5) (.splitY2 (.leaf ⟨1,2⟩ ⟨158,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,2⟩ ⟨156,16⟩ ⟨1,-2⟩ 3)))))
private theorem c_91 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-835584) (507904) (16384) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-9,83⟩ ⟨130,0⟩ ⟨0,0⟩ 7) (.leaf ⟨0,5⟩ ⟨156,12⟩ ⟨1,-2⟩ 6)) (.splitX2 (.leaf ⟨-2,44⟩ ⟨136,-8⟩ ⟨0,-1⟩ 3) (.leaf ⟨-3,62⟩ ⟨128,-8⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨158,16⟩ ⟨1,-2⟩ 5) (.leaf ⟨9,65⟩ ⟨130,-14⟩ ⟨0,0⟩ 3)) (.leaf ⟨-11,64⟩ ⟨144,8⟩ ⟨0,0⟩ 4)))
private theorem c_92 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-802816) (507904) (16384) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-819200) (507904) (32768) (16384) t_93 = true := combine_splitX3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitY3 t_90 t_93
private theorem c_94 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-819200) (491520) (32768) (32768) t_94 = true := combine_splitY3 (by decide) c_90 c_93
private def t_95 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨144,36⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,1⟩ ⟨90,0⟩ ⟨0,-1⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-10,59⟩ ⟨130,6⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨0,1⟩ ⟨122,34⟩ ⟨1,-3⟩ 4) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨138,44⟩ ⟨1,-4⟩ 4)))) (.splitY2 (.splitY3 (.leaf ⟨-7,61⟩ ⟨136,-8⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨-5,33⟩ ⟨82,-2⟩ ⟨0,0⟩ 4))) (.leaf ⟨-2,24⟩ ⟨130,-2⟩ ⟨0,-1⟩ 4)))
private theorem c_95 : checkTwoVarTree true (344064) (892928) (16384) (8192) (-819200) (491520) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨86,-8⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨130,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨5,23⟩ ⟨144,-64⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,20⟩ ⟨132,-28⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨104,0⟩ ⟨0,-1⟩ 3)))
private theorem c_96 : checkTwoVarTree true (344064) (909312) (16384) (8192) (-819200) (491520) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (344064) (901120) (16384) (16384) (-819200) (491520) (32768) (32768) t_97 = true := combine_splitY2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,3⟩ ⟨212,32⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨98,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-20,61⟩ ⟨144,24⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨50,-4⟩ ⟨0,-1⟩ 4)) (.leaf ⟨3,4⟩ ⟨106,-64⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 3)))
private theorem c_98 : checkTwoVarTree true (376832) (892928) (16384) (8192) (-819200) (491520) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY3 (.leaf ⟨1,42⟩ ⟨144,-10⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-7⟩ 4) (.leaf ⟨0,1⟩ ⟨216,8⟩ ⟨0,-4⟩ 5)) (.leaf ⟨1,8⟩ ⟨156,0⟩ ⟨0,-1⟩ 2)))
private theorem c_99 : checkTwoVarTree true (376832) (909312) (16384) (8192) (-819200) (491520) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (376832) (901120) (16384) (16384) (-819200) (491520) (32768) (32768) t_100 = true := combine_splitY2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitX2 t_97 t_100
private theorem c_101 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-819200) (491520) (32768) (32768) t_101 = true := combine_splitX2 (by decide) c_97 c_100
private def t_102 : TwoVarTree := .splitY2 t_94 t_101
private theorem c_102 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-819200) (491520) (32768) (32768) t_102 = true := combine_splitY2 (by decide) c_94 c_101
private def t_103 : TwoVarTree := .splitX2 t_87 t_102
private theorem c_103 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-819200) (491520) (32768) (32768) t_103 = true := combine_splitX2 (by decide) c_87 c_102
private def t_104 : TwoVarTree := .splitY2 t_72 t_103
private theorem c_104 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-819200) (491520) (32768) (32768) t_104 = true := combine_splitY2 (by decide) c_72 c_103
private def t_105 : TwoVarTree := .splitX3 t_71 t_104
private theorem c_105 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-851968) (491520) (65536) (32768) t_105 = true := combine_splitX3 (by decide) c_71 c_104
private def t_106 : TwoVarTree := .splitY3 t_58 t_105
private theorem c_106 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-851968) (458752) (65536) (65536) t_106 = true := combine_splitY3 (by decide) c_58 c_105

def s3_tree_213 : TwoVarTree := t_106
theorem s3_cert_213 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-851968) (458752) (65536) (65536) s3_tree_213 = true := c_106

end DualSmale
