import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨12,-9⟩ ⟨0,0⟩ 6)) (.leaf ⟨140,-2⟩ ⟨47,-28⟩ ⟨0,0⟩ 3)))
private theorem c_0 : checkTwoVarTree true (851968) (425984) (65536) (32768) (131072) (851968) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨15,2⟩ ⟨0,0⟩ ⟨0,-1⟩ 2) .skip) (.splitY2 (.splitY3 (.leaf ⟨17,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2) .skip) (.splitY3 (.leaf ⟨64,0⟩ ⟨44,-32⟩ ⟨-1,-4⟩ 1) (.splitX3 (.leaf ⟨72,0⟩ ⟨167,-124⟩ ⟨0,-8⟩ 3) (.leaf ⟨122,0⟩ ⟨183,-131⟩ ⟨-2,-15⟩ 3)))))
private theorem c_1 : checkTwoVarTree true (819200) (409600) (32768) (16384) (32768) (950272) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨132,0⟩ ⟨0,0⟩ ⟨-1,-14⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨25,2⟩ ⟨0,0⟩ ⟨0,-2⟩ 2) .skip) (.splitY3 (.leaf ⟨61,42⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨110,0⟩ ⟨148,-107⟩ ⟨-1,-15⟩ 8) .skip))))
private theorem c_2 : checkTwoVarTree true (819200) (409600) (32768) (16384) (98304) (950272) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (819200) (409600) (32768) (16384) (65536) (950272) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨51,8⟩ ⟨0,0⟩ ⟨0,-5⟩ 3) .skip) (.splitY3 (.leaf ⟨54,0⟩ ⟨101,-79⟩ ⟨0,-4⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨61,44⟩ ⟨136,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨6,3⟩ ⟨40,-4⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.leaf ⟨26,13⟩ ⟨128,-16⟩ ⟨0,0⟩ 1)))) (.leaf ⟨13,7⟩ ⟨64,-8⟩ ⟨0,0⟩ 4)))
private theorem c_4 : checkTwoVarTree true (819200) (442368) (32768) (16384) (32768) (950272) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨120,0⟩ ⟨85,-68⟩ ⟨-1,-14⟩ 3) .skip) (.splitY3 (.leaf ⟨44,33⟩ ⟨142,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨84,0⟩ ⟨131,-91⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨26,27⟩ ⟨154,16⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.leaf ⟨26,13⟩ ⟨128,-16⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨96,0⟩ ⟨166,-109⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨13,9⟩ ⟨78,2⟩ ⟨0,0⟩ 3) (.leaf ⟨13,7⟩ ⟨69,-8⟩ ⟨0,0⟩ 5)))))
private theorem c_5 : checkTwoVarTree true (819200) (442368) (32768) (16384) (98304) (950272) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (819200) (442368) (32768) (16384) (65536) (950272) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (819200) (425984) (32768) (32768) (65536) (950272) (65536) (32768) t_7 = true := combine_splitY2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨24,0⟩ ⟨57,-34⟩ ⟨0,0⟩ 2) (.leaf ⟨32,0⟩ ⟨50,-27⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨18,0⟩ ⟨42,-25⟩ ⟨0,0⟩ 5) (.leaf ⟨96,0⟩ ⟨155,-79⟩ ⟨0,0⟩ 1))) (.splitX3 (.splitX2 (.leaf ⟨27,15⟩ ⟨94,0⟩ ⟨0,0⟩ 2) (.leaf ⟨55,27⟩ ⟨132,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨27,13⟩ ⟨86,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨55,27⟩ ⟨128,0⟩ ⟨0,0⟩ 1))))
private theorem c_8 : checkTwoVarTree true (884736) (425984) (32768) (32768) (65536) (950272) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (851968) (425984) (65536) (32768) (65536) (950272) (65536) (32768) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (819200) (425984) (32768) (32768) (32768) (1015808) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨13,6⟩ ⟨96,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨13,6⟩ ⟨90,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_11 : checkTwoVarTree true (884736) (409600) (32768) (16384) (32768) (1015808) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨144,-16⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨128,-16⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨124,0⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_12 : checkTwoVarTree true (868352) (442368) (16384) (16384) (32768) (1015808) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,6⟩ ⟨86,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨11,4⟩ ⟨212,-62⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨200,-48⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨13,7⟩ ⟨82,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨2,2⟩ ⟨48,15⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨176,-24⟩ ⟨0,0⟩ 2)))))
private theorem c_13 : checkTwoVarTree true (901120) (442368) (16384) (16384) (32768) (1015808) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (884736) (442368) (32768) (16384) (32768) (1015808) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (884736) (425984) (32768) (32768) (32768) (1015808) (32768) (32768) t_15 = true := combine_splitY2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitX2 t_10 t_15
private theorem c_16 : checkTwoVarTree true (851968) (425984) (65536) (32768) (32768) (1015808) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_10 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree true (819200) (425984) (32768) (32768) (98304) (1015808) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨13,6⟩ ⟨128,0⟩ ⟨0,0⟩ 6) .skip) (.splitY3 (.leaf ⟨13,6⟩ ⟨88,0⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_18 : checkTwoVarTree true (884736) (409600) (32768) (16384) (98304) (1015808) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨128,-10⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨140,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨116,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨116,0⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_19 : checkTwoVarTree true (868352) (442368) (16384) (16384) (98304) (1015808) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,6⟩ ⟨84,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨176,-32⟩ ⟨0,0⟩ 2)) .skip)) (.splitY3 (.leaf ⟨13,7⟩ ⟨80,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨160,-16⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨152,-4⟩ ⟨0,0⟩ 2)))))
private theorem c_20 : checkTwoVarTree true (901120) (442368) (16384) (16384) (98304) (1015808) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (884736) (442368) (32768) (16384) (98304) (1015808) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_18 t_21
private theorem c_22 : checkTwoVarTree true (884736) (425984) (32768) (32768) (98304) (1015808) (32768) (32768) t_22 = true := combine_splitY2 (by decide) c_18 c_21
private def t_23 : TwoVarTree := .splitX2 t_17 t_22
private theorem c_23 : checkTwoVarTree true (851968) (425984) (65536) (32768) (98304) (1015808) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_17 c_22
private def t_24 : TwoVarTree := .splitX3 t_16 t_23
private theorem c_24 : checkTwoVarTree true (851968) (425984) (65536) (32768) (65536) (1015808) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_16 c_23
private def t_25 : TwoVarTree := .splitY3 t_9 t_24
private theorem c_25 : checkTwoVarTree true (851968) (425984) (65536) (32768) (65536) (983040) (65536) (65536) t_25 = true := combine_splitY3 (by decide) c_9 c_24
private def t_26 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨62,0⟩ ⟨0,0⟩ ⟨0,-7⟩ 4) .skip) (.splitY3 (.leaf ⟨116,0⟩ ⟨105,-73⟩ ⟨0,-15⟩ 2) .skip)))
private theorem c_26 : checkTwoVarTree true (819200) (409600) (32768) (16384) (163840) (950272) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨101,-79⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨44,41⟩ ⟨160,16⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.splitY3 (.leaf ⟨104,0⟩ ⟨157,-106⟩ ⟨0,-15⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨26,13⟩ ⟨132,-16⟩ ⟨0,0⟩ 2)) .skip)) (.splitY3 (.leaf ⟨96,0⟩ ⟨160,-101⟩ ⟨2,-15⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨13,8⟩ ⟨71,1⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,9⟩ ⟨69,0⟩ ⟨0,0⟩ 2))))))
private theorem c_27 : checkTwoVarTree true (819200) (442368) (32768) (16384) (163840) (950272) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (819200) (425984) (32768) (32768) (163840) (950272) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 (.leaf ⟨128,0⟩ ⟨107,-70⟩ ⟨0,0⟩ 5) (.leaf ⟨46,41⟩ ⟨132,16⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 .skip (.splitX3 (.leaf ⟨66,0⟩ ⟨111,-86⟩ ⟨1,-15⟩ 7) .skip)) (.splitY2 (.leaf ⟨40,0⟩ ⟨65,-46⟩ ⟨0,-6⟩ 4) (.leaf ⟨44,0⟩ ⟨79,-55⟩ ⟨0,-6⟩ 3)))) .skip)
private theorem c_29 : checkTwoVarTree true (819200) (425984) (32768) (32768) (229376) (950272) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (819200) (425984) (32768) (32768) (196608) (950272) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨16,9⟩ ⟨24,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨104,0⟩ ⟨193,-119⟩ ⟨0,-15⟩ 2) (.leaf ⟨36,0⟩ ⟨87,-55⟩ ⟨0,-6⟩ 3))) (.splitY3 (.leaf ⟨40,23⟩ ⟨66,0⟩ ⟨0,0⟩ 1) (.leaf ⟨27,15⟩ ⟨118,2⟩ ⟨0,0⟩ 5))) (.leaf ⟨25,13⟩ ⟨54,0⟩ ⟨0,0⟩ 2))
private theorem c_31 : checkTwoVarTree true (884736) (409600) (32768) (16384) (163840) (950272) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨102,0⟩ ⟨118,-65⟩ ⟨2,-15⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨80,0⟩ ⟨159,-104⟩ ⟨-1,-15⟩ 2)) .skip)) (.splitY3 (.leaf ⟨48,4⟩ ⟨73,-33⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨27,13⟩ ⟨102,-4⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨27,13⟩ ⟨110,-4⟩ ⟨0,0⟩ 2))))) (.splitY2 (.leaf ⟨25,11⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨39,29⟩ ⟨112,18⟩ ⟨0,0⟩ 3)))
private theorem c_32 : checkTwoVarTree true (884736) (409600) (32768) (16384) (229376) (950272) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (884736) (409600) (32768) (16384) (196608) (950272) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨27,17⟩ ⟨98,0⟩ ⟨0,0⟩ 3) (.leaf ⟨27,16⟩ ⟨102,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨55,29⟩ ⟨136,0⟩ ⟨0,0⟩ 2))
private theorem c_34 : checkTwoVarTree true (884736) (442368) (32768) (16384) (163840) (950272) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨96,-16⟩ ⟨117,-95⟩ ⟨1,-15⟩ 2) (.splitX3 (.leaf ⟨27,15⟩ ⟨118,2⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.leaf ⟨27,15⟩ ⟨110,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨90,-16⟩ ⟨115,-97⟩ ⟨1,-15⟩ 2) (.splitX3 (.leaf ⟨27,14⟩ ⟨116,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨13,7⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨27,14⟩ ⟨110,0⟩ ⟨0,0⟩ 2))))) (.leaf ⟨49,24⟩ ⟨140,0⟩ ⟨0,0⟩ 3))
private theorem c_35 : checkTwoVarTree true (884736) (442368) (32768) (16384) (229376) (950272) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (884736) (442368) (32768) (16384) (196608) (950272) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitY2 t_33 t_36
private theorem c_37 : checkTwoVarTree true (884736) (425984) (32768) (32768) (196608) (950272) (65536) (32768) t_37 = true := combine_splitY2 (by decide) c_33 c_36
private def t_38 : TwoVarTree := .splitX2 t_30 t_37
private theorem c_38 : checkTwoVarTree true (851968) (425984) (65536) (32768) (196608) (950272) (65536) (32768) t_38 = true := combine_splitX2 (by decide) c_30 c_37
private def t_39 : TwoVarTree := .skip
private theorem c_39 : checkTwoVarTree true (819200) (425984) (32768) (32768) (163840) (1015808) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨74,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨78,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨13,6⟩ ⟨84,-2⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨13,6⟩ ⟨104,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,6⟩ ⟨74,0⟩ ⟨0,0⟩ 2))) .skip)))
private theorem c_40 : checkTwoVarTree true (884736) (409600) (32768) (16384) (163840) (1015808) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨116,-4⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨132,0⟩ ⟨0,0⟩ 3))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨13,6⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨13,7⟩ ⟨80,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) .skip))))
private theorem c_41 : checkTwoVarTree true (884736) (442368) (32768) (16384) (163840) (1015808) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (884736) (425984) (32768) (32768) (163840) (1015808) (32768) (32768) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (851968) (425984) (65536) (32768) (163840) (1015808) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (819200) (425984) (32768) (32768) (229376) (1015808) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨84,0⟩ ⟨0,0⟩ 2)) .skip) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨78,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨80,0⟩ ⟨0,0⟩ 3))) .skip)))
private theorem c_45 : checkTwoVarTree true (884736) (409600) (32768) (16384) (229376) (1015808) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨13,6⟩ ⟨104,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,6⟩ ⟨72,-2⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨76,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨13,7⟩ ⟨102,0⟩ ⟨0,0⟩ 4) (.leaf ⟨13,7⟩ ⟨74,0⟩ ⟨0,0⟩ 2))) .skip)))
private theorem c_46 : checkTwoVarTree true (884736) (442368) (32768) (16384) (229376) (1015808) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (884736) (425984) (32768) (32768) (229376) (1015808) (32768) (32768) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_44 t_47
private theorem c_48 : checkTwoVarTree true (851968) (425984) (65536) (32768) (229376) (1015808) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitX3 t_43 t_48
private theorem c_49 : checkTwoVarTree true (851968) (425984) (65536) (32768) (196608) (1015808) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_43 c_48
private def t_50 : TwoVarTree := .splitY3 t_38 t_49
private theorem c_50 : checkTwoVarTree true (851968) (425984) (65536) (32768) (196608) (983040) (65536) (65536) t_50 = true := combine_splitY3 (by decide) c_38 c_49
private def t_51 : TwoVarTree := .splitX3 t_25 t_50
private theorem c_51 : checkTwoVarTree true (851968) (425984) (65536) (32768) (131072) (983040) (131072) (65536) t_51 = true := combine_splitX3 (by decide) c_25 c_50
private def t_52 : TwoVarTree := .splitY3 t_0 t_51
private theorem c_52 : checkTwoVarTree true (851968) (425984) (65536) (32768) (131072) (917504) (131072) (131072) t_52 = true := combine_splitY3 (by decide) c_0 c_51
private def t_53 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨80,47⟩ ⟨64,0⟩ ⟨0,0⟩ 2))
private theorem c_53 : checkTwoVarTree true (851968) (491520) (65536) (32768) (65536) (851968) (65536) (65536) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨7,0⟩ ⟨7,-5⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨112,0⟩ ⟨124,-96⟩ ⟨2,-15⟩ 3) (.leaf ⟨77,51⟩ ⟨120,0⟩ ⟨0,0⟩ 1)))) (.splitY3 (.leaf ⟨136,0⟩ ⟨46,-33⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨75,54⟩ ⟨140,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨22,14⟩ ⟨48,-3⟩ ⟨0,0⟩ 1) (.leaf ⟨61,38⟩ ⟨112,0⟩ ⟨0,0⟩ 1)))))
private theorem c_54 : checkTwoVarTree true (819200) (491520) (32768) (32768) (196608) (851968) (65536) (65536) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨106,-71⟩ ⟨0,0⟩ 5)
private theorem c_55 : checkTwoVarTree true (884736) (491520) (32768) (32768) (196608) (851968) (65536) (65536) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (851968) (491520) (65536) (32768) (196608) (851968) (65536) (65536) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX3 t_53 t_56
private theorem c_57 : checkTwoVarTree true (851968) (491520) (65536) (32768) (131072) (851968) (131072) (65536) t_57 = true := combine_splitX3 (by decide) c_53 c_56
private def t_58 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨22,17⟩ ⟨76,0⟩ ⟨0,0⟩ 1) .skip) (.splitY3 (.leaf ⟨44,43⟩ ⟨170,16⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨12,9⟩ ⟨106,6⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨12,9⟩ ⟨98,6⟩ ⟨0,0⟩ 2))))) (.splitY2 (.leaf ⟨13,7⟩ ⟨63,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨26,15⟩ ⟨136,-8⟩ ⟨0,0⟩ 2)))
private theorem c_58 : checkTwoVarTree true (819200) (475136) (32768) (16384) (32768) (950272) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨22,19⟩ ⟨76,4⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨44,25⟩ ⟨144,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨12,7⟩ ⟨86,-4⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨12,7⟩ ⟨88,-4⟩ ⟨0,0⟩ 2))))) (.splitY2 (.splitY3 (.leaf ⟨23,13⟩ ⟨58,-4⟩ ⟨0,0⟩ 1) (.leaf ⟨13,7⟩ ⟨76,-4⟩ ⟨0,0⟩ 4)) (.leaf ⟨26,17⟩ ⟨136,0⟩ ⟨0,0⟩ 3)))
private theorem c_59 : checkTwoVarTree true (819200) (475136) (32768) (16384) (98304) (950272) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (819200) (475136) (32768) (16384) (65536) (950272) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨25,19⟩ ⟨96,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨12,7⟩ ⟨96,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨12,9⟩ ⟨106,4⟩ ⟨0,0⟩ 6))) (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨26,15⟩ ⟨138,-8⟩ ⟨0,0⟩ 2))
private theorem c_61 : checkTwoVarTree true (819200) (507904) (32768) (16384) (32768) (950272) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨25,19⟩ ⟨92,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨12,7⟩ ⟨76,-8⟩ ⟨0,0⟩ 1)) (.splitX2 .skip (.leaf ⟨12,7⟩ ⟨80,-4⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨25,16⟩ ⟨90,-8⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨3,2⟩ ⟨21,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 3)))) (.leaf ⟨26,19⟩ ⟨140,4⟩ ⟨0,0⟩ 4))
private theorem c_62 : checkTwoVarTree true (819200) (507904) (32768) (16384) (98304) (950272) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (819200) (507904) (32768) (16384) (65536) (950272) (65536) (32768) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY2 t_60 t_63
private theorem c_64 : checkTwoVarTree true (819200) (491520) (32768) (32768) (65536) (950272) (65536) (32768) t_64 = true := combine_splitY2 (by decide) c_60 c_63
private def t_65 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨7,12⟩ ⟨140,32⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨7,12⟩ ⟨130,32⟩ ⟨0,0⟩ 2))))) (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨12,7⟩ ⟨160,-24⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨12,7⟩ ⟨156,-16⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨3,2⟩ ⟨42,-4⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨7,9⟩ ⟨134,28⟩ ⟨0,0⟩ 2) (.leaf ⟨3,2⟩ ⟨38,0⟩ ⟨0,0⟩ 2)))))) .skip)
private theorem c_65 : checkTwoVarTree true (819200) (491520) (32768) (32768) (32768) (1015808) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨12,7⟩ ⟨144,-16⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨12,7⟩ ⟨136,-16⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨3,2⟩ ⟨40,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨3,2⟩ ⟨35,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨34,0⟩ ⟨0,0⟩ 2)))))) .skip)
private theorem c_66 : checkTwoVarTree true (819200) (491520) (32768) (32768) (98304) (1015808) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (819200) (491520) (32768) (32768) (65536) (1015808) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY3 t_64 t_67
private theorem c_68 : checkTwoVarTree true (819200) (491520) (32768) (32768) (65536) (983040) (65536) (65536) t_68 = true := combine_splitY3 (by decide) c_64 c_67
private def t_69 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨27,16⟩ ⟨102,2⟩ ⟨0,0⟩ 2) (.leaf ⟨25,13⟩ ⟨68,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨27,16⟩ ⟨100,0⟩ ⟨0,0⟩ 2) (.leaf ⟨25,13⟩ ⟨66,0⟩ ⟨0,0⟩ 1)))
private theorem c_69 : checkTwoVarTree true (884736) (475136) (32768) (16384) (65536) (950272) (65536) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨13,7⟩ ⟨148,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,7⟩ ⟨132,-4⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨13,7⟩ ⟨132,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨13,7⟩ ⟨80,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨2,2⟩ ⟨45,4⟩ ⟨0,0⟩ 4) (.leaf ⟨2,2⟩ ⟨41,7⟩ ⟨0,0⟩ 5))) (.leaf ⟨13,7⟩ ⟨176,-8⟩ ⟨0,0⟩ 7)))
private theorem c_70 : checkTwoVarTree true (884736) (475136) (32768) (16384) (32768) (1015808) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨13,7⟩ ⟨144,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨13,7⟩ ⟨106,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨13,7⟩ ⟨144,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨13,7⟩ ⟨108,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨13,7⟩ ⟨116,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨13,7⟩ ⟨120,0⟩ ⟨0,0⟩ 4)) .skip))
private theorem c_71 : checkTwoVarTree true (868352) (475136) (16384) (16384) (98304) (1015808) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,7⟩ ⟨78,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨2,1⟩ ⟨46,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨13,7⟩ ⟨144,-12⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨144,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨13,7⟩ ⟨76,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,7⟩ ⟨160,-8⟩ ⟨0,0⟩ 4)))
private theorem c_72 : checkTwoVarTree true (901120) (475136) (16384) (16384) (98304) (1015808) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (884736) (475136) (32768) (16384) (98304) (1015808) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX3 t_70 t_73
private theorem c_74 : checkTwoVarTree true (884736) (475136) (32768) (16384) (65536) (1015808) (65536) (32768) t_74 = true := combine_splitX3 (by decide) c_70 c_73
private def t_75 : TwoVarTree := .splitY3 t_69 t_74
private theorem c_75 : checkTwoVarTree true (884736) (475136) (32768) (16384) (65536) (983040) (65536) (65536) t_75 = true := combine_splitY3 (by decide) c_69 c_74
private def t_76 : TwoVarTree := (.splitX3 (.leaf ⟨9,5⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.leaf ⟨27,15⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_76 : checkTwoVarTree true (884736) (507904) (32768) (16384) (65536) (950272) (65536) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨13,7⟩ ⟨124,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨7,5⟩ ⟨212,-28⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨7,5⟩ ⟨192,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨13,8⟩ ⟨114,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨7,5⟩ ⟨192,24⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨7,5⟩ ⟨176,24⟩ ⟨0,0⟩ 2))))) (.splitY2 (.leaf ⟨13,7⟩ ⟨160,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨13,8⟩ ⟨160,0⟩ ⟨0,0⟩ 2)))
private theorem c_77 : checkTwoVarTree true (884736) (507904) (32768) (16384) (32768) (1015808) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨13,7⟩ ⟨120,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨7,5⟩ ⟨184,24⟩ ⟨0,0⟩ 2)) .skip)) (.splitY3 (.leaf ⟨13,8⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨7,5⟩ ⟨160,24⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨7,5⟩ ⟨152,24⟩ ⟨0,0⟩ 2))))) (.splitY2 (.leaf ⟨13,7⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_78 : checkTwoVarTree true (884736) (507904) (32768) (16384) (98304) (1015808) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (884736) (507904) (32768) (16384) (65536) (1015808) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitY3 t_76 t_79
private theorem c_80 : checkTwoVarTree true (884736) (507904) (32768) (16384) (65536) (983040) (65536) (65536) t_80 = true := combine_splitY3 (by decide) c_76 c_79
private def t_81 : TwoVarTree := .splitY2 t_75 t_80
private theorem c_81 : checkTwoVarTree true (884736) (491520) (32768) (32768) (65536) (983040) (65536) (65536) t_81 = true := combine_splitY2 (by decide) c_75 c_80
private def t_82 : TwoVarTree := .splitX2 t_68 t_81
private theorem c_82 : checkTwoVarTree true (851968) (491520) (65536) (32768) (65536) (983040) (65536) (65536) t_82 = true := combine_splitX2 (by decide) c_68 c_81
private def t_83 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨80,0⟩ ⟨155,-119⟩ ⟨0,-15⟩ 4) .skip) (.splitY3 (.leaf ⟨80,0⟩ ⟨163,-126⟩ ⟨0,-15⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨96,0⟩ ⟨171,-108⟩ ⟨1,-15⟩ 2) (.splitX3 (.leaf ⟨13,7⟩ ⟨67,-8⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.leaf ⟨13,8⟩ ⟨69,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨23,15⟩ ⟨66,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨26,15⟩ ⟨138,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨26,15⟩ ⟨140,-8⟩ ⟨0,0⟩ 6)))))
private theorem c_83 : checkTwoVarTree true (819200) (475136) (32768) (16384) (163840) (950272) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨70,0⟩ ⟨125,-103⟩ ⟨0,-15⟩ 2) (.splitX2 .skip (.leaf ⟨118,0⟩ ⟨168,-147⟩ ⟨-1,-32⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨80,0⟩ ⟨150,-127⟩ ⟨0,-15⟩ 2) (.splitX2 .skip (.leaf ⟨25,19⟩ ⟨92,0⟩ ⟨0,0⟩ 1))) .skip))
private theorem c_84 : checkTwoVarTree true (802816) (475136) (16384) (16384) (229376) (950272) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨80,0⟩ ⟨141,-100⟩ ⟨0,-15⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨13,8⟩ ⟨70,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitY3 (.leaf ⟨26,17⟩ ⟨86,2⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨26,15⟩ ⟨132,-6⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨30,19⟩ ⟨136,0⟩ ⟨9,-10⟩ 3)))))
private theorem c_85 : checkTwoVarTree true (835584) (475136) (16384) (16384) (229376) (950272) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (819200) (475136) (32768) (16384) (229376) (950272) (32768) (32768) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitX3 t_83 t_86
private theorem c_87 : checkTwoVarTree true (819200) (475136) (32768) (16384) (196608) (950272) (65536) (32768) t_87 = true := combine_splitX3 (by decide) c_83 c_86
private def t_88 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨25,23⟩ ⟨100,8⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨12,7⟩ ⟨72,-8⟩ ⟨0,0⟩ 2)) .skip)) (.splitY3 (.leaf ⟨25,18⟩ ⟨100,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨20,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨6,4⟩ ⟨41,0⟩ ⟨0,0⟩ 2))))) (.splitY2 (.splitY3 (.leaf ⟨46,31⟩ ⟨140,0⟩ ⟨0,0⟩ 1) (.leaf ⟨12,7⟩ ⟨66,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,8⟩ ⟨66,-4⟩ ⟨0,0⟩ 3)))
private theorem c_88 : checkTwoVarTree true (819200) (507904) (32768) (16384) (163840) (950272) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨25,19⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.leaf ⟨25,19⟩ ⟨100,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨25,18⟩ ⟨108,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨21,0⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_89 : checkTwoVarTree true (802816) (507904) (16384) (16384) (229376) (950272) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨26,17⟩ ⟨88,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨12,7⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨12,9⟩ ⟨78,2⟩ ⟨0,0⟩ 3) (.leaf ⟨12,7⟩ ⟨68,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨13,9⟩ ⟨46,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨3,2⟩ ⟨17,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨3,2⟩ ⟨19,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,4⟩ ⟨33,0⟩ ⟨0,0⟩ 2)))))
private theorem c_90 : checkTwoVarTree true (835584) (507904) (16384) (16384) (229376) (950272) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (819200) (507904) (32768) (16384) (229376) (950272) (32768) (32768) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitX3 t_88 t_91
private theorem c_92 : checkTwoVarTree true (819200) (507904) (32768) (16384) (196608) (950272) (65536) (32768) t_92 = true := combine_splitX3 (by decide) c_88 c_91
private def t_93 : TwoVarTree := .splitY2 t_87 t_92
private theorem c_93 : checkTwoVarTree true (819200) (491520) (32768) (32768) (196608) (950272) (65536) (32768) t_93 = true := combine_splitY2 (by decide) c_87 c_92
private def t_94 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨12,7⟩ ⟨132,-16⟩ ⟨0,0⟩ 3)) .skip) (.splitX3 (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨33,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨33,0⟩ ⟨0,0⟩ 3)))))) .skip) .skip)
private theorem c_94 : checkTwoVarTree true (819200) (491520) (32768) (32768) (196608) (1015808) (65536) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (819200) (491520) (32768) (32768) (196608) (983040) (65536) (65536) t_95 = true := combine_splitY3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨27,16⟩ ⟨106,0⟩ ⟨0,0⟩ 3) (.leaf ⟨14,7⟩ ⟨40,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨53,32⟩ ⟨124,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨27,16⟩ ⟨114,0⟩ ⟨0,0⟩ 2) (.leaf ⟨27,16⟩ ⟨118,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨27,15⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨14,8⟩ ⟨44,1⟩ ⟨0,0⟩ 2)))
private theorem c_96 : checkTwoVarTree true (884736) (475136) (32768) (16384) (196608) (950272) (65536) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨116,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨13,7⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,7⟩ ⟨104,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨13,7⟩ ⟨144,0⟩ ⟨0,0⟩ 4) (.leaf ⟨13,7⟩ ⟨108,0⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_97 : checkTwoVarTree true (868352) (475136) (16384) (16384) (163840) (1015808) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,7⟩ ⟨78,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨116,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨13,7⟩ ⟨76,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨13,7⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_98 : checkTwoVarTree true (901120) (475136) (16384) (16384) (163840) (1015808) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (884736) (475136) (32768) (16384) (163840) (1015808) (32768) (32768) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨124,0⟩ ⟨0,0⟩ 4)) .skip) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨116,0⟩ ⟨0,0⟩ 5))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_100 : checkTwoVarTree true (884736) (475136) (32768) (16384) (229376) (1015808) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (884736) (475136) (32768) (16384) (196608) (1015808) (65536) (32768) t_101 = true := combine_splitX3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitY3 t_96 t_101
private theorem c_102 : checkTwoVarTree true (884736) (475136) (32768) (16384) (196608) (983040) (65536) (65536) t_102 = true := combine_splitY3 (by decide) c_96 c_101
private def t_103 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨27,17⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨28,15⟩ ⟨88,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitY2 (.leaf ⟨27,17⟩ ⟨116,2⟩ ⟨0,0⟩ 3) (.leaf ⟨27,16⟩ ⟨116,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨28,15⟩ ⟨92,0⟩ ⟨0,0⟩ 2)))
private theorem c_103 : checkTwoVarTree true (884736) (507904) (32768) (16384) (196608) (950272) (65536) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨13,7⟩ ⟨108,-4⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨13,7⟩ ⟨128,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨13,7⟩ ⟨104,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.leaf ⟨13,8⟩ ⟨112,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨13,8⟩ ⟨160,-12⟩ ⟨0,0⟩ 2)) .skip))) (.splitY2 (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨13,8⟩ ⟨112,0⟩ ⟨0,0⟩ 3)))
private theorem c_104 : checkTwoVarTree true (884736) (507904) (32768) (16384) (163840) (1015808) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨13,7⟩ ⟨132,0⟩ ⟨0,0⟩ 4) (.leaf ⟨13,7⟩ ⟨104,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨108,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨13,8⟩ ⟨120,0⟩ ⟨0,0⟩ 4) (.leaf ⟨13,8⟩ ⟨104,0⟩ ⟨0,0⟩ 2))) .skip)) (.splitY2 (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,8⟩ ⟨96,0⟩ ⟨0,0⟩ 3)))
private theorem c_105 : checkTwoVarTree true (884736) (507904) (32768) (16384) (229376) (1015808) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX3 t_104 t_105
private theorem c_106 : checkTwoVarTree true (884736) (507904) (32768) (16384) (196608) (1015808) (65536) (32768) t_106 = true := combine_splitX3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitY3 t_103 t_106
private theorem c_107 : checkTwoVarTree true (884736) (507904) (32768) (16384) (196608) (983040) (65536) (65536) t_107 = true := combine_splitY3 (by decide) c_103 c_106
private def t_108 : TwoVarTree := .splitY2 t_102 t_107
private theorem c_108 : checkTwoVarTree true (884736) (491520) (32768) (32768) (196608) (983040) (65536) (65536) t_108 = true := combine_splitY2 (by decide) c_102 c_107
private def t_109 : TwoVarTree := .splitX2 t_95 t_108
private theorem c_109 : checkTwoVarTree true (851968) (491520) (65536) (32768) (196608) (983040) (65536) (65536) t_109 = true := combine_splitX2 (by decide) c_95 c_108
private def t_110 : TwoVarTree := .splitX3 t_82 t_109
private theorem c_110 : checkTwoVarTree true (851968) (491520) (65536) (32768) (131072) (983040) (131072) (65536) t_110 = true := combine_splitX3 (by decide) c_82 c_109
private def t_111 : TwoVarTree := .splitY3 t_57 t_110
private theorem c_111 : checkTwoVarTree true (851968) (491520) (65536) (32768) (131072) (917504) (131072) (131072) t_111 = true := combine_splitY3 (by decide) c_57 c_110
private def t_112 : TwoVarTree := .splitY2 t_52 t_111
private theorem c_112 : checkTwoVarTree true (851968) (458752) (65536) (65536) (131072) (917504) (131072) (131072) t_112 = true := combine_splitY2 (by decide) c_52 c_111
private def t_113 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨117,-51⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨32,0⟩ ⟨2,-1⟩ ⟨0,0⟩ 2) .skip))
private theorem c_113 : checkTwoVarTree true (983040) (425984) (65536) (32768) (131072) (851968) (131072) (65536) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitY3 (.leaf ⟨118,51⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨7,3⟩ ⟨72,0⟩ ⟨0,0⟩ 5) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,3⟩ ⟨23,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,3⟩ ⟨68,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,3⟩ ⟨52,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 2))))
private theorem c_114 : checkTwoVarTree true (950272) (409600) (32768) (16384) (65536) (983040) (65536) (65536) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitY3 (.leaf ⟨87,40⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨7,3⟩ ⟨60,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_115 : checkTwoVarTree true (950272) (442368) (32768) (16384) (65536) (983040) (65536) (65536) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitY2 t_114 t_115
private theorem c_116 : checkTwoVarTree true (950272) (425984) (32768) (32768) (65536) (983040) (65536) (65536) t_116 = true := combine_splitY2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := .skip
private theorem c_117 : checkTwoVarTree true (1015808) (425984) (32768) (32768) (65536) (983040) (65536) (65536) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitX2 t_116 t_117
private theorem c_118 : checkTwoVarTree true (983040) (425984) (65536) (32768) (65536) (983040) (65536) (65536) t_118 = true := combine_splitX2 (by decide) c_116 c_117
private def t_119 : TwoVarTree := (.splitX3 (.leaf ⟨116,51⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨87,37⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_119 : checkTwoVarTree true (950272) (409600) (32768) (16384) (196608) (950272) (65536) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,3⟩ ⟨26,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 2))
private theorem c_120 : checkTwoVarTree true (950272) (409600) (32768) (16384) (163840) (1015808) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,3⟩ ⟨32,0⟩ ⟨0,0⟩ 5) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨28,13⟩ ⟨120,0⟩ ⟨0,0⟩ 3) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 2))
private theorem c_121 : checkTwoVarTree true (950272) (409600) (32768) (16384) (229376) (1015808) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitX3 t_120 t_121
private theorem c_122 : checkTwoVarTree true (950272) (409600) (32768) (16384) (196608) (1015808) (65536) (32768) t_122 = true := combine_splitX3 (by decide) c_120 c_121
private def t_123 : TwoVarTree := .splitY3 t_119 t_122
private theorem c_123 : checkTwoVarTree true (950272) (409600) (32768) (16384) (196608) (983040) (65536) (65536) t_123 = true := combine_splitY3 (by decide) c_119 c_122
private def t_124 : TwoVarTree := (.splitY3 (.leaf ⟨58,27⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨28,13⟩ ⟨120,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,3⟩ ⟨36,-2⟩ ⟨0,0⟩ 3)) (.leaf ⟨14,7⟩ ⟨68,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,3⟩ ⟨112,0⟩ ⟨0,0⟩ 2))))
private theorem c_124 : checkTwoVarTree true (950272) (442368) (32768) (16384) (196608) (983040) (65536) (65536) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitY2 t_123 t_124
private theorem c_125 : checkTwoVarTree true (950272) (425984) (32768) (32768) (196608) (983040) (65536) (65536) t_125 = true := combine_splitY2 (by decide) c_123 c_124
private def t_126 : TwoVarTree := .skip
private theorem c_126 : checkTwoVarTree true (1015808) (425984) (32768) (32768) (196608) (983040) (65536) (65536) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitX2 t_125 t_126
private theorem c_127 : checkTwoVarTree true (983040) (425984) (65536) (32768) (196608) (983040) (65536) (65536) t_127 = true := combine_splitX2 (by decide) c_125 c_126
private def t_128 : TwoVarTree := .splitX3 t_118 t_127
private theorem c_128 : checkTwoVarTree true (983040) (425984) (65536) (32768) (131072) (983040) (131072) (65536) t_128 = true := combine_splitX3 (by decide) c_118 c_127
private def t_129 : TwoVarTree := .splitY3 t_113 t_128
private theorem c_129 : checkTwoVarTree true (983040) (425984) (65536) (32768) (131072) (917504) (131072) (131072) t_129 = true := combine_splitY3 (by decide) c_113 c_128
private def t_130 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨112,-63⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨109,-67⟩ ⟨0,0⟩ 3))
private theorem c_130 : checkTwoVarTree true (983040) (491520) (65536) (32768) (131072) (851968) (131072) (65536) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨14,7⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨14,7⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip))) (.splitY3 (.leaf ⟨12,7⟩ ⟨184,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_131 : checkTwoVarTree true (983040) (491520) (65536) (32768) (65536) (983040) (65536) (65536) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨14,7⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.splitX3 (.splitX2 (.leaf ⟨14,7⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitY2 (.leaf ⟨14,7⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) .skip))) (.splitY3 (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)))) .skip)
private theorem c_132 : checkTwoVarTree true (983040) (491520) (65536) (32768) (196608) (983040) (65536) (65536) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitX3 t_131 t_132
private theorem c_133 : checkTwoVarTree true (983040) (491520) (65536) (32768) (131072) (983040) (131072) (65536) t_133 = true := combine_splitX3 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitY3 t_130 t_133
private theorem c_134 : checkTwoVarTree true (983040) (491520) (65536) (32768) (131072) (917504) (131072) (131072) t_134 = true := combine_splitY3 (by decide) c_130 c_133
private def t_135 : TwoVarTree := .splitY2 t_129 t_134
private theorem c_135 : checkTwoVarTree true (983040) (458752) (65536) (65536) (131072) (917504) (131072) (131072) t_135 = true := combine_splitY2 (by decide) c_129 c_134
private def t_136 : TwoVarTree := .splitX2 t_112 t_135
private theorem c_136 : checkTwoVarTree true (917504) (458752) (131072) (65536) (131072) (917504) (131072) (131072) t_136 = true := combine_splitX2 (by decide) c_112 c_135

def s3_tree_174 : TwoVarTree := t_136
theorem s3_cert_174 : checkTwoVarTree true (917504) (458752) (131072) (65536) (131072) (917504) (131072) (131072) s3_tree_174 = true := c_136

end DualSmale
