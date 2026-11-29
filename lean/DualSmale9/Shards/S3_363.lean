import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨83,55⟩ ⟨140,-8⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨25,18⟩ ⟨82,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨25,20⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,9⟩ ⟨42,0⟩ ⟨0,0⟩ 1)))) (.splitY3 (.leaf ⟨50,39⟩ ⟨104,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨25,19⟩ ⟨96,0⟩ ⟨0,0⟩ 1) (.leaf ⟨25,19⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.splitY2 (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 7) .skip))
private theorem c_0 : checkTwoVarTree true (851968) (622592) (65536) (32768) (327680) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.leaf ⟨50,37⟩ ⟨98,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨44,33⟩ ⟨104,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨51,37⟩ ⟨104,0⟩ ⟨0,0⟩ 2)))
private theorem c_1 : checkTwoVarTree true (819200) (606208) (32768) (16384) (458752) (819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨44,35⟩ ⟨136,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨25,20⟩ ⟨98,0⟩ ⟨0,0⟩ 2) (.leaf ⟨25,18⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨25,19⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨13,9⟩ ⟨48,0⟩ ⟨0,0⟩ 5))
private theorem c_2 : checkTwoVarTree true (819200) (606208) (32768) (16384) (425984) (884736) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨25,20⟩ ⟨78,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨44,35⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨51,40⟩ ⟨68,0⟩ ⟨89,-37⟩ 3))) (.splitX3 (.leaf ⟨25,19⟩ ⟨82,0⟩ ⟨0,0⟩ 2) (.leaf ⟨25,19⟩ ⟨88,0⟩ ⟨0,0⟩ 3)))
private theorem c_3 : checkTwoVarTree true (802816) (606208) (16384) (16384) (491520) (868352) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨51,40⟩ ⟨136,0⟩ ⟨51,-24⟩ 2) .skip) (.leaf ⟨25,18⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨29,23⟩ ⟨52,0⟩ ⟨52,-24⟩ 4) (.splitX3 (.leaf ⟨25,19⟩ ⟨52,0⟩ ⟨51,-24⟩ 5) (.leaf ⟨26,19⟩ ⟨52,0⟩ ⟨51,-24⟩ 3)))) (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨21,17⟩ ⟨28,0⟩ ⟨43,-19⟩ 3) .skip) (.leaf ⟨51,39⟩ ⟨106,0⟩ ⟨87,-37⟩ 5)) (.splitX3 (.splitY2 .skip (.leaf ⟨21,16⟩ ⟨38,0⟩ ⟨47,-21⟩ 3)) .skip)))
private theorem c_4 : checkTwoVarTree true (802816) (606208) (16384) (16384) (491520) (901120) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (802816) (606208) (16384) (16384) (491520) (884736) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,9⟩ ⟨39,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨25,18⟩ ⟨96,0⟩ ⟨0,0⟩ 3) (.leaf ⟨25,18⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨26,19⟩ ⟨84,0⟩ ⟨0,0⟩ 2) (.leaf ⟨25,19⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_6 : checkTwoVarTree true (835584) (606208) (16384) (16384) (491520) (884736) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (819200) (606208) (32768) (16384) (491520) (884736) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_2 t_7
private theorem c_8 : checkTwoVarTree true (819200) (606208) (32768) (16384) (458752) (884736) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .splitY3 t_1 t_8
private theorem c_9 : checkTwoVarTree true (819200) (606208) (32768) (16384) (458752) (851968) (65536) (65536) t_9 = true := combine_splitY3 (by decide) c_1 c_8
private def t_10 : TwoVarTree := (.splitX3 (.leaf ⟨50,39⟩ ⟨112,0⟩ ⟨0,0⟩ 1) (.leaf ⟨45,35⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_10 : checkTwoVarTree true (819200) (638976) (32768) (16384) (458752) (819200) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.leaf ⟨25,19⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_11 : checkTwoVarTree true (819200) (638976) (32768) (16384) (425984) (884736) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨25,21⟩ ⟨96,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨24,19⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨50,40⟩ ⟨76,0⟩ ⟨119,-48⟩ 3) (.leaf ⟨32,73⟩ ⟨88,48⟩ ⟨176,16⟩ 4)))) (.splitY3 (.leaf ⟨5,4⟩ ⟨20,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,5⟩ ⟨30,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨32,0⟩ ⟨0,0⟩ 3))))
private theorem c_12 : checkTwoVarTree true (802816) (638976) (16384) (16384) (491520) (884736) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.leaf ⟨25,19⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_13 : checkTwoVarTree true (835584) (638976) (16384) (16384) (491520) (884736) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (819200) (638976) (32768) (16384) (491520) (884736) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX3 t_11 t_14
private theorem c_15 : checkTwoVarTree true (819200) (638976) (32768) (16384) (458752) (884736) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitY3 t_10 t_15
private theorem c_16 : checkTwoVarTree true (819200) (638976) (32768) (16384) (458752) (851968) (65536) (65536) t_16 = true := combine_splitY3 (by decide) c_10 c_15
private def t_17 : TwoVarTree := .splitY2 t_9 t_16
private theorem c_17 : checkTwoVarTree true (819200) (622592) (32768) (32768) (458752) (851968) (65536) (65536) t_17 = true := combine_splitY2 (by decide) c_9 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip))) .skip)
private theorem c_18 : checkTwoVarTree true (884736) (622592) (32768) (32768) (458752) (851968) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (851968) (622592) (65536) (32768) (458752) (851968) (65536) (65536) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX3 t_0 t_19
private theorem c_20 : checkTwoVarTree true (851968) (622592) (65536) (32768) (393216) (851968) (131072) (65536) t_20 = true := combine_splitX3 (by decide) c_0 c_19
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨25,18⟩ ⟨128,-2⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨12,9⟩ ⟨88,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨16,13⟩ ⟨94,0⟩ ⟨12,-9⟩ 4)))) (.splitY3 (.leaf ⟨25,19⟩ ⟨132,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨12,9⟩ ⟨88,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 7))
private theorem c_21 : checkTwoVarTree true (819200) (606208) (32768) (16384) (294912) (950272) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨5,4⟩ ⟨26,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨26,21⟩ ⟨126,0⟩ ⟨13,-8⟩ 2) (.leaf ⟨26,19⟩ ⟨118,0⟩ ⟨13,-8⟩ 2))) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_22 : checkTwoVarTree true (802816) (606208) (16384) (16384) (360448) (933888) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 .skip (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨12,9⟩ ⟨64,0⟩ ⟨13,-8⟩ 4))))
private theorem c_23 : checkTwoVarTree true (802816) (606208) (16384) (16384) (360448) (966656) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (802816) (606208) (16384) (16384) (360448) (950272) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,9⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨12,9⟩ ⟨80,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_25 : checkTwoVarTree true (835584) (606208) (16384) (16384) (360448) (950272) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (819200) (606208) (32768) (16384) (360448) (950272) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_21 t_26
private theorem c_27 : checkTwoVarTree true (819200) (606208) (32768) (16384) (327680) (950272) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨4,3⟩ ⟨32,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_28 : checkTwoVarTree true (819200) (638976) (32768) (16384) (294912) (950272) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨12,9⟩ ⟨70,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,9⟩ ⟨64,0⟩ ⟨13,-8⟩ 2)))) (.splitY3 (.leaf ⟨4,3⟩ ⟨24,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_29 : checkTwoVarTree true (819200) (638976) (32768) (16384) (360448) (950272) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (819200) (638976) (32768) (16384) (327680) (950272) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY2 t_27 t_30
private theorem c_31 : checkTwoVarTree true (819200) (622592) (32768) (32768) (327680) (950272) (65536) (32768) t_31 = true := combine_splitY2 (by decide) c_27 c_30
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨12,9⟩ ⟨116,0⟩ ⟨0,0⟩ 3)) .skip) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨4,3⟩ ⟨28,0⟩ ⟨4,-3⟩ 6))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_32 : checkTwoVarTree true (819200) (606208) (32768) (16384) (294912) (1015808) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_33 : checkTwoVarTree true (819200) (638976) (32768) (16384) (294912) (1015808) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (819200) (622592) (32768) (32768) (294912) (1015808) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨12,-9⟩ 3) (.leaf ⟨12,9⟩ ⟨68,0⟩ ⟨13,-9⟩ 4)) (.splitY2 .skip (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) .skip)) (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨12,9⟩ ⟨78,0⟩ ⟨13,-8⟩ 2)) (.leaf ⟨12,10⟩ ⟨84,0⟩ ⟨13,-8⟩ 3)) (.splitY2 .skip (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_35 : checkTwoVarTree true (819200) (622592) (32768) (32768) (360448) (1015808) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (819200) (622592) (32768) (32768) (327680) (1015808) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitY3 t_31 t_36
private theorem c_37 : checkTwoVarTree true (819200) (622592) (32768) (32768) (327680) (983040) (65536) (65536) t_37 = true := combine_splitY3 (by decide) c_31 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX3 (.splitX2 (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip))) .skip)
private theorem c_38 : checkTwoVarTree true (884736) (622592) (32768) (32768) (327680) (983040) (65536) (65536) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (851968) (622592) (65536) (32768) (327680) (983040) (65536) (65536) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨26,19⟩ ⟨92,0⟩ ⟨27,-15⟩ 3) .skip) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨25,20⟩ ⟨110,0⟩ ⟨28,-15⟩ 4) (.leaf ⟨26,19⟩ ⟨104,0⟩ ⟨28,-16⟩ 3))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨25,18⟩ ⟨84,0⟩ ⟨28,-15⟩ 2) .skip)) (.splitX2 (.splitY3 (.leaf ⟨15,12⟩ ⟨62,0⟩ ⟨14,-7⟩ 2) .skip) (.leaf ⟨26,19⟩ ⟨102,0⟩ ⟨28,-15⟩ 2)))) (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_40 : checkTwoVarTree true (802816) (606208) (16384) (16384) (425984) (950272) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨25,18⟩ ⟨124,0⟩ ⟨0,0⟩ 2) (.leaf ⟨25,18⟩ ⟨84,0⟩ ⟨28,-16⟩ 5)) (.splitX3 (.leaf ⟨25,19⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨25,19⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitY2 (.leaf ⟨26,19⟩ ⟨108,0⟩ ⟨27,-16⟩ 5) (.leaf ⟨26,19⟩ ⟨112,0⟩ ⟨27,-16⟩ 2)) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨27,-16⟩ 2)) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_41 : checkTwoVarTree true (835584) (606208) (16384) (16384) (425984) (950272) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (819200) (606208) (32768) (16384) (425984) (950272) (32768) (32768) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨25,20⟩ ⟨112,0⟩ ⟨28,-15⟩ 4) (.leaf ⟨4,3⟩ ⟨24,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨15,12⟩ ⟨66,0⟩ ⟨14,-7⟩ 2)) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨25,20⟩ ⟨128,0⟩ ⟨27,-15⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨28,-15⟩ 5)) (.splitY2 .skip (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_43 : checkTwoVarTree true (802816) (638976) (16384) (16384) (425984) (950272) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_44 : checkTwoVarTree true (835584) (638976) (16384) (16384) (425984) (950272) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (819200) (638976) (32768) (16384) (425984) (950272) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY2 t_42 t_45
private theorem c_46 : checkTwoVarTree true (819200) (622592) (32768) (32768) (425984) (950272) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_42 c_45
private def t_47 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨25,19⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨18,13⟩ ⟨48,0⟩ ⟨25,-13⟩ 4) (.leaf ⟨25,19⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨25,20⟩ ⟨66,0⟩ ⟨55,-24⟩ 4) (.splitX2 .skip (.leaf ⟨27,20⟩ ⟨76,0⟩ ⟨86,-39⟩ 4))) .skip) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_47 : checkTwoVarTree true (819200) (622592) (32768) (32768) (475136) (933888) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨52,37⟩ ⟨108,0⟩ ⟨85,-41⟩ 2) .skip) .skip)) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨25,20⟩ ⟨34,0⟩ ⟨77,-33⟩ 5) .skip) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨117,-53⟩ 5) .skip) .skip)))
private theorem c_48 : checkTwoVarTree true (819200) (622592) (32768) (32768) (507904) (933888) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (819200) (622592) (32768) (32768) (491520) (933888) (32768) (16384) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .skip
private theorem c_50 : checkTwoVarTree true (819200) (622592) (32768) (32768) (491520) (966656) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (819200) (622592) (32768) (32768) (491520) (950272) (32768) (32768) t_51 = true := combine_splitY3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX3 t_46 t_51
private theorem c_52 : checkTwoVarTree true (819200) (622592) (32768) (32768) (458752) (950272) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_46 c_51
private def t_53 : TwoVarTree := .skip
private theorem c_53 : checkTwoVarTree true (819200) (622592) (32768) (32768) (458752) (1015808) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (819200) (622592) (32768) (32768) (458752) (983040) (65536) (65536) t_54 = true := combine_splitY3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.splitY3 (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) .skip)) .skip) .skip)
private theorem c_55 : checkTwoVarTree true (884736) (622592) (32768) (32768) (458752) (983040) (65536) (65536) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (851968) (622592) (65536) (32768) (458752) (983040) (65536) (65536) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX3 t_39 t_56
private theorem c_57 : checkTwoVarTree true (851968) (622592) (65536) (32768) (393216) (983040) (131072) (65536) t_57 = true := combine_splitX3 (by decide) c_39 c_56
private def t_58 : TwoVarTree := .splitY3 t_20 t_57
private theorem c_58 : checkTwoVarTree true (851968) (622592) (65536) (32768) (393216) (917504) (131072) (131072) t_58 = true := combine_splitY3 (by decide) c_20 c_57

def s3_tree_363 : TwoVarTree := t_58
theorem s3_cert_363 : checkTwoVarTree true (851968) (622592) (65536) (32768) (393216) (917504) (131072) (131072) s3_tree_363 = true := c_58

end DualSmale
