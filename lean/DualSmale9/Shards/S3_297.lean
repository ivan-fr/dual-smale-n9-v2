import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-98304) (950272) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨-1,4⟩ ⟨52,24⟩ ⟨0,0⟩ 2) .skip)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨3,11⟩ ⟨124,-4⟩ ⟨0,0⟩ 3) .skip))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,11⟩ ⟨140,-4⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨2,11⟩ ⟨126,-6⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,11⟩ ⟨134,-6⟩ ⟨0,0⟩ 6)))))
private theorem c_1 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-114688) (933888) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨72,-4⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨104,-16⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨3,11⟩ ⟨126,0⟩ ⟨0,0⟩ 4) (.leaf ⟨3,12⟩ ⟨164,-12⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,12⟩ ⟨162,-16⟩ ⟨0,0⟩ 4)))))
private theorem c_2 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-81920) (933888) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-98304) (933888) (32768) (16384) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .skip
private theorem c_4 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-98304) (966656) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-98304) (950272) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-98304) (950272) (32768) (32768) t_6 = true := combine_splitX2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-4,11⟩ ⟨164,56⟩ ⟨0,0⟩ 3)) (.leaf ⟨-5,11⟩ ⟨158,72⟩ ⟨0,0⟩ 8)) (.splitX2 (.splitY2 .skip (.leaf ⟨-2,6⟩ ⟨107,36⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨18,1⟩ ⟨0,0⟩ 4))))
private theorem c_7 : checkTwoVarTree true (278528) (868352) (16384) (16384) (-98304) (933888) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨72,-8⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨76,-8⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨3,12⟩ ⟨144,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨-4,11⟩ ⟨148,64⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitX2 (.leaf ⟨-4,11⟩ ⟨168,72⟩ ⟨0,0⟩ 3) (.leaf ⟨0,4⟩ ⟨69,5⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-4,11⟩ ⟨208,80⟩ ⟨0,0⟩ 3) (.leaf ⟨0,4⟩ ⟨85,0⟩ ⟨0,0⟩ 3))))
private theorem c_8 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-98304) (933888) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-98304) (933888) (32768) (16384) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-98304) (966656) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-98304) (950272) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,4⟩ ⟨98,38⟩ ⟨0,0⟩ 6) (.leaf ⟨0,1⟩ ⟨32,1⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.leaf ⟨0,4⟩ ⟨212,12⟩ ⟨3,-2⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨55,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨55,6⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,1⟩ ⟨29,3⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨32,0⟩ ⟨0,0⟩ 3)))))
private theorem c_12 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-98304) (950272) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨50,18⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨73,-7⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨83,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,4⟩ ⟨79,-3⟩ ⟨0,0⟩ 5)))) (.splitY3 (.leaf ⟨0,2⟩ ⟨154,38⟩ ⟨3,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨31,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨35,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 6))))
private theorem c_13 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-98304) (950272) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-98304) (950272) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-98304) (950272) (32768) (32768) t_15 = true := combine_splitY2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,12⟩ ⟨142,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,12⟩ ⟨160,64⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,4⟩ ⟨56,24⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-3,12⟩ ⟨164,60⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨17,3⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_16 : checkTwoVarTree true (344064) (860160) (16384) (8192) (-98304) (950272) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,8⟩ ⟨188,84⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨61,6⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨33,3⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨36,1⟩ ⟨0,0⟩ 3)))))
private theorem c_17 : checkTwoVarTree true (344064) (876544) (16384) (8192) (-98304) (950272) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-98304) (950272) (32768) (32768) t_18 = true := combine_splitY2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨35,6⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨41,6⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,3⟩ ⟨73,14⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,4⟩ ⟨58,24⟩ ⟨0,0⟩ 4)))))
private theorem c_19 : checkTwoVarTree true (376832) (860160) (16384) (8192) (-98304) (950272) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨18,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨37,2⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨1,6⟩ ⟨122,-8⟩ ⟨0,0⟩ 6) (.leaf ⟨0,3⟩ ⟨76,28⟩ ⟨0,0⟩ 3))))
private theorem c_20 : checkTwoVarTree true (376832) (876544) (16384) (8192) (-98304) (950272) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-98304) (950272) (32768) (32768) t_21 = true := combine_splitY2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitX2 t_18 t_21
private theorem c_22 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-98304) (950272) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_18 c_21
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨25,9⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨75,-1⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,6⟩ ⟨146,44⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,3⟩ ⟨76,28⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨29,3⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 6)))
private theorem c_23 : checkTwoVarTree true (344064) (901120) (16384) (16384) (-98304) (950272) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨200,84⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,1⟩ ⟨33,3⟩ ⟨0,0⟩ 5) (.leaf ⟨1,5⟩ ⟨214,56⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,1⟩ ⟨200,56⟩ ⟨0,0⟩ 4))
private theorem c_24 : checkTwoVarTree true (376832) (901120) (16384) (16384) (-98304) (950272) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-98304) (950272) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-98304) (950272) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitX2 t_15 t_26
private theorem c_27 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-98304) (950272) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_15 c_26
private def t_28 : TwoVarTree := .splitY2 t_6 t_27
private theorem c_28 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-98304) (950272) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_6 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-32768) (950272) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨138,-16⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨88,4⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨3,12⟩ ⟨160,-32⟩ ⟨0,0⟩ 5) (.leaf ⟨3,12⟩ ⟨194,-16⟩ ⟨0,0⟩ 3)))))
private theorem c_30 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-49152) (933888) (16384) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-3,12⟩ ⟨154,64⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 5))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨142,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨3,12⟩ ⟨196,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨37,7⟩ ⟨0,0⟩ 3)))))
private theorem c_31 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-16384) (933888) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-32768) (933888) (32768) (16384) t_32 = true := combine_splitX3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .skip
private theorem c_33 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-32768) (966656) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-32768) (950272) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_29 t_34
private theorem c_35 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-32768) (950272) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_29 c_34
private def t_36 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨19,1⟩ ⟨0,0⟩ 4) (.leaf ⟨0,4⟩ ⟨85,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,4⟩ ⟨85,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨55,6⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_36 : checkTwoVarTree true (278528) (868352) (16384) (16384) (-32768) (950272) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-4,11⟩ ⟨156,72⟩ ⟨0,0⟩ 3)) (.leaf ⟨-4,11⟩ ⟨152,72⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 .skip (.leaf ⟨-2,11⟩ ⟨182,72⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨33,4⟩ ⟨0,0⟩ 4))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,3⟩ ⟨73,6⟩ ⟨0,0⟩ 6) (.leaf ⟨0,1⟩ ⟨35,3⟩ ⟨0,0⟩ 5)) .skip))
private theorem c_37 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-32768) (950272) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-32768) (950272) (32768) (32768) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨70,6⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨192,-28⟩ ⟨9,-5⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨34,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨70,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨70,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))))
private theorem c_39 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-32768) (950272) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.leaf ⟨0,4⟩ ⟨148,0⟩ ⟨7,-3⟩ 6) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨55,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨55,6⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,2⟩ ⟨55,4⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨31,3⟩ ⟨0,0⟩ 3))))
private theorem c_40 : checkTwoVarTree true (311296) (892928) (16384) (8192) (-32768) (950272) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨192,-4⟩ ⟨10,-5⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,4⟩ ⟨208,-4⟩ ⟨10,-3⟩ 4)))
private theorem c_41 : checkTwoVarTree true (311296) (909312) (16384) (8192) (-32768) (950272) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-32768) (950272) (32768) (32768) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-32768) (950272) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .splitY2 t_38 t_43
private theorem c_44 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-32768) (950272) (32768) (32768) t_44 = true := combine_splitY2 (by decide) c_38 c_43
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,4⟩ ⟨64,24⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨40,5⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,4⟩ ⟨77,8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,8⟩ ⟨196,68⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.leaf ⟨1,4⟩ ⟨192,72⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,8⟩ ⟨188,44⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.leaf ⟨-1,6⟩ ⟨146,60⟩ ⟨0,0⟩ 7)))))
private theorem c_45 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-32768) (950272) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,4⟩ ⟨148,80⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,2⟩ ⟨136,84⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨68,7⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨20,4⟩ ⟨0,0⟩ 3)))))
private theorem c_46 : checkTwoVarTree true (376832) (860160) (16384) (8192) (-32768) (950272) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.leaf ⟨1,3⟩ ⟨212,8⟩ ⟨4,-2⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-1,6⟩ ⟨146,60⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨65,6⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,2⟩ ⟨57,8⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_47 : checkTwoVarTree true (376832) (876544) (16384) (8192) (-32768) (950272) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-32768) (950272) (32768) (32768) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX2 t_45 t_48
private theorem c_49 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-32768) (950272) (32768) (32768) t_49 = true := combine_splitX2 (by decide) c_45 c_48
private def t_50 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨150,32⟩ ⟨3,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨59,6⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨73,6⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,2⟩ ⟨73,6⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨150,24⟩ ⟨5,-1⟩ 5)))
private theorem c_50 : checkTwoVarTree true (344064) (901120) (16384) (16384) (-32768) (950272) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨2,4⟩ ⟨200,16⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,4⟩ ⟨150,32⟩ ⟨5,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨144,54⟩ ⟨3,-1⟩ 4))
private theorem c_51 : checkTwoVarTree true (376832) (901120) (16384) (16384) (-32768) (950272) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-32768) (950272) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY2 t_49 t_52
private theorem c_53 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-32768) (950272) (32768) (32768) t_53 = true := combine_splitY2 (by decide) c_49 c_52
private def t_54 : TwoVarTree := .splitX2 t_44 t_53
private theorem c_54 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-32768) (950272) (32768) (32768) t_54 = true := combine_splitX2 (by decide) c_44 c_53
private def t_55 : TwoVarTree := .splitY2 t_35 t_54
private theorem c_55 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-32768) (950272) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_35 c_54
private def t_56 : TwoVarTree := .splitX3 t_28 t_55
private theorem c_56 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-65536) (950272) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_28 c_55
private def t_57 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨55,7⟩ ⟨0,0⟩ 6) (.leaf ⟨0,2⟩ ⟨65,6⟩ ⟨0,0⟩ 3))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨30,1⟩ ⟨0,0⟩ 3)))) (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨32,3⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))))) .skip)))
private theorem c_57 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-98304) (1015808) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨31,2⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨73,6⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨33,3⟩ ⟨0,0⟩ 8))) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,3⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))))) .skip)))
private theorem c_58 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-32768) (1015808) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-65536) (1015808) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY3 t_56 t_59
private theorem c_60 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-65536) (983040) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_56 c_59

def s3_tree_297 : TwoVarTree := t_60
theorem s3_cert_297 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-65536) (983040) (65536) (65536) s3_tree_297 = true := c_60

end DualSmale
