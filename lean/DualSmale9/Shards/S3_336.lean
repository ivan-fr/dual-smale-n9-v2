import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (294912) (819200) (32768) (32768) (32768) (950272) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (360448) (802816) (32768) (16384) (32768) (933888) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-3,12⟩ ⟨172,72⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨3,12⟩ ⟨192,-32⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨38,7⟩ ⟨0,0⟩ 3)))))
private theorem c_2 : checkTwoVarTree true (344064) (835584) (16384) (16384) (32768) (933888) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨152,-8⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨168,-22⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitX2 (.leaf ⟨3,12⟩ ⟨218,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨3,6⟩ ⟨158,-28⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,2⟩ ⟨39,7⟩ ⟨0,0⟩ 4) (.leaf ⟨0,3⟩ ⟨79,18⟩ ⟨0,0⟩ 3))))
private theorem c_3 : checkTwoVarTree true (376832) (835584) (16384) (16384) (32768) (933888) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (360448) (835584) (32768) (16384) (32768) (933888) (32768) (16384) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (360448) (819200) (32768) (32768) (32768) (933888) (32768) (16384) t_5 = true := combine_splitY2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .skip
private theorem c_6 : checkTwoVarTree true (360448) (819200) (32768) (32768) (32768) (966656) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (360448) (819200) (32768) (32768) (32768) (950272) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_0 t_7
private theorem c_8 : checkTwoVarTree true (327680) (819200) (65536) (32768) (32768) (950272) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_0 c_7
private def t_9 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,3⟩ ⟨73,6⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨33,3⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨0,8⟩ ⟨200,24⟩ ⟨31,-4⟩ 4) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨5,-2⟩ 2))) (.splitY3 (.leaf ⟨0,8⟩ ⟨200,24⟩ ⟨43,-4⟩ 4) (.splitY2 .skip (.leafQ3 5)))) .skip))
private theorem c_9 : checkTwoVarTree true (278528) (868352) (16384) (16384) (32768) (933888) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨19,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨37,4⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨41,2⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨20,2⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨0,1⟩ ⟨70,6⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5)))
private theorem c_10 : checkTwoVarTree true (311296) (868352) (16384) (16384) (32768) (933888) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (294912) (868352) (32768) (16384) (32768) (933888) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨2,4⟩ ⟨200,-12⟩ ⟨11,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 4))) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨9,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨11,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 2)))
private theorem c_12 : checkTwoVarTree true (294912) (901120) (32768) (16384) (32768) (933888) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (294912) (884736) (32768) (32768) (32768) (933888) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitY2 .skip (.splitY3 (.splitX2 (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨13,-4⟩ 2)) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-4⟩ 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 2)))) (.splitY2 (.leaf ⟨2,4⟩ ⟨204,0⟩ ⟨14,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨10,-3⟩ 3)))))
private theorem c_14 : checkTwoVarTree true (294912) (884736) (32768) (32768) (16384) (966656) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨11,-4⟩ 7)) (.leafQ3 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨15,-4⟩ 4)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨7,-2⟩ 8) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨60,0⟩ ⟨7,-2⟩ 6) .skip)))))
private theorem c_15 : checkTwoVarTree true (294912) (884736) (32768) (32768) (49152) (966656) (16384) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (294912) (884736) (32768) (32768) (32768) (966656) (32768) (16384) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY3 t_13 t_16
private theorem c_17 : checkTwoVarTree true (294912) (884736) (32768) (32768) (32768) (950272) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨42,5⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨63,7⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,2⟩ ⟨41,8⟩ ⟨1,0⟩ 3) (.leaf ⟨1,2⟩ ⟨70,6⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨2,8⟩ ⟨212,16⟩ ⟨14,-5⟩ 3) (.leaf ⟨2,8⟩ ⟨212,24⟩ ⟨23,-5⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨55,7⟩ ⟨0,0⟩ 5)) (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨28,4⟩ ⟨0,0⟩ 5)))))
private theorem c_18 : checkTwoVarTree true (344064) (868352) (16384) (16384) (32768) (950272) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,7⟩ ⟨212,20⟩ ⟨6,-2⟩ 4) (.leaf ⟨2,8⟩ ⟨212,12⟩ ⟨12,-3⟩ 5)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨79,18⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨55,7⟩ ⟨0,0⟩ 3)))))
private theorem c_19 : checkTwoVarTree true (376832) (860160) (16384) (8192) (32768) (950272) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨7,-3⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨70,9⟩ ⟨0,0⟩ 3) (.leaf ⟨2,8⟩ ⟨208,20⟩ ⟨9,-3⟩ 3)) (.splitX2 (.leaf ⟨1,2⟩ ⟨73,6⟩ ⟨0,0⟩ 3) (.leaf ⟨2,8⟩ ⟨200,32⟩ ⟨14,-3⟩ 4))))
private theorem c_20 : checkTwoVarTree true (376832) (876544) (16384) (8192) (32768) (950272) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (376832) (868352) (16384) (16384) (32768) (950272) (32768) (32768) t_21 = true := combine_splitY2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitX2 t_18 t_21
private theorem c_22 : checkTwoVarTree true (360448) (868352) (32768) (16384) (32768) (950272) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_18 c_21
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-5⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨14,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨15,-5⟩ 3))))
private theorem c_23 : checkTwoVarTree true (344064) (901120) (16384) (16384) (32768) (950272) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨2,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨192,-4⟩ ⟨6,-3⟩ 4))
private theorem c_24 : checkTwoVarTree true (376832) (901120) (16384) (16384) (32768) (950272) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (360448) (901120) (32768) (16384) (32768) (950272) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (360448) (884736) (32768) (32768) (32768) (950272) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitX2 t_17 t_26
private theorem c_27 : checkTwoVarTree true (327680) (884736) (65536) (32768) (32768) (950272) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_17 c_26
private def t_28 : TwoVarTree := .splitY2 t_8 t_27
private theorem c_28 : checkTwoVarTree true (327680) (851968) (65536) (65536) (32768) (950272) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_8 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree true (294912) (819200) (32768) (32768) (98304) (933888) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .skip
private theorem c_30 : checkTwoVarTree true (360448) (802816) (32768) (16384) (98304) (933888) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨41,9⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨4,9⟩ ⟨200,-16⟩ ⟨13,-4⟩ 6) (.splitY3 (.leaf ⟨2,8⟩ ⟨176,28⟩ ⟨27,-4⟩ 3) .skip)) .skip)))
private theorem c_31 : checkTwoVarTree true (344064) (835584) (16384) (16384) (98304) (933888) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨180,-16⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨50,-4⟩ ⟨0,0⟩ 4)))) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨41,9⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨67,12⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨3,12⟩ ⟨214,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨0,4⟩ ⟨80,19⟩ ⟨4,0⟩ 3)) (.leaf ⟨1,2⟩ ⟨64,5⟩ ⟨0,0⟩ 4))))
private theorem c_32 : checkTwoVarTree true (376832) (835584) (16384) (16384) (98304) (933888) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (360448) (835584) (32768) (16384) (98304) (933888) (32768) (16384) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (360448) (819200) (32768) (32768) (98304) (933888) (32768) (16384) t_34 = true := combine_splitY2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitX2 t_29 t_34
private theorem c_35 : checkTwoVarTree true (327680) (819200) (65536) (32768) (98304) (933888) (32768) (16384) t_35 = true := combine_splitX2 (by decide) c_29 c_34
private def t_36 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 5)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3) (.splitY2 (.leaf ⟨2,8⟩ ⟨192,16⟩ ⟨23,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3) (.splitY2 .skip (.leafQ3 3)))))
private theorem c_36 : checkTwoVarTree true (294912) (868352) (32768) (16384) (81920) (925696) (16384) (8192) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨176,-8⟩ ⟨11,-4⟩ 2))
private theorem c_37 : checkTwoVarTree true (294912) (901120) (32768) (16384) (81920) (925696) (16384) (8192) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (294912) (884736) (32768) (32768) (81920) (925696) (16384) (8192) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 2)) .skip) (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip))) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3)))
private theorem c_39 : checkTwoVarTree true (294912) (884736) (32768) (32768) (81920) (942080) (16384) (8192) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (294912) (884736) (32768) (32768) (81920) (933888) (16384) (16384) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 5) (.leafQ3 3))) (.leafQ3 4)) (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 4) .skip) (.leafQ3 3))) (.leafQ3 4)))
private theorem c_41 : checkTwoVarTree true (294912) (884736) (32768) (32768) (114688) (933888) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (294912) (884736) (32768) (32768) (98304) (933888) (32768) (16384) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,2⟩ ⟨40,9⟩ ⟨2,0⟩ 4) (.leaf ⟨1,2⟩ ⟨68,6⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,-20⟩ ⟨11,-4⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-3⟩ 2)))
private theorem c_43 : checkTwoVarTree true (360448) (884736) (32768) (32768) (81920) (933888) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 4)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨7,-2⟩ 3))
private theorem c_44 : checkTwoVarTree true (360448) (884736) (32768) (32768) (114688) (925696) (16384) (8192) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨15,-4⟩ 5) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨15,-4⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨15,-4⟩ 5) (.splitY2 .skip (.leafQ3 3)))) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 5))) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_45 : checkTwoVarTree true (360448) (884736) (32768) (32768) (114688) (942080) (16384) (8192) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (360448) (884736) (32768) (32768) (114688) (933888) (16384) (16384) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (360448) (884736) (32768) (32768) (98304) (933888) (32768) (16384) t_47 = true := combine_splitX3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := .splitX2 t_42 t_47
private theorem c_48 : checkTwoVarTree true (327680) (884736) (65536) (32768) (98304) (933888) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_42 c_47
private def t_49 : TwoVarTree := .splitY2 t_35 t_48
private theorem c_49 : checkTwoVarTree true (327680) (851968) (65536) (65536) (98304) (933888) (32768) (16384) t_49 = true := combine_splitY2 (by decide) c_35 c_48
private def t_50 : TwoVarTree := .skip
private theorem c_50 : checkTwoVarTree true (327680) (819200) (65536) (32768) (98304) (966656) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨31,-8⟩ 4) (.leafQ3 3)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨15,-4⟩ 5) .skip) (.leafQ3 3))))) (.splitY3 (.splitY2 .skip (.leafQ3 5)) (.splitY2 .skip (.leafQ3 5))))
private theorem c_51 : checkTwoVarTree true (294912) (884736) (32768) (32768) (98304) (966656) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY2 .skip (.leaf ⟨2,8⟩ ⟨212,24⟩ ⟨22,-5⟩ 3)) (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-2⟩ 2)) .skip)) (.splitY2 (.splitX2 .skip (.leaf ⟨2,8⟩ ⟨200,24⟩ ⟨14,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨14,-5⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 2)))
private theorem c_52 : checkTwoVarTree true (360448) (884736) (32768) (32768) (81920) (958464) (16384) (8192) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨15,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨52,0⟩ ⟨7,-2⟩ 5)) (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨30,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨15,-4⟩ 4))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 5)))
private theorem c_53 : checkTwoVarTree true (360448) (884736) (32768) (32768) (81920) (974848) (16384) (8192) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (360448) (884736) (32768) (32768) (81920) (966656) (16384) (16384) t_54 = true := combine_splitY3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨15,-4⟩ 3)) .skip) .skip) (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3)) (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨31,-9⟩ 2)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨82,0⟩ ⟨15,-4⟩ 3))))) (.splitX2 (.splitX3 (.leafQ3 7) (.leafQ3 3)) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨13,-4⟩ 2)))
private theorem c_55 : checkTwoVarTree true (360448) (884736) (32768) (32768) (114688) (958464) (16384) (8192) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 5)) (.leafQ3 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨31,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨31,-9⟩ 4))))
private theorem c_56 : checkTwoVarTree true (360448) (884736) (32768) (32768) (114688) (974848) (16384) (8192) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (360448) (884736) (32768) (32768) (114688) (966656) (16384) (16384) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX3 t_54 t_57
private theorem c_58 : checkTwoVarTree true (360448) (884736) (32768) (32768) (98304) (966656) (32768) (16384) t_58 = true := combine_splitX3 (by decide) c_54 c_57
private def t_59 : TwoVarTree := .splitX2 t_51 t_58
private theorem c_59 : checkTwoVarTree true (327680) (884736) (65536) (32768) (98304) (966656) (32768) (16384) t_59 = true := combine_splitX2 (by decide) c_51 c_58
private def t_60 : TwoVarTree := .splitY2 t_50 t_59
private theorem c_60 : checkTwoVarTree true (327680) (851968) (65536) (65536) (98304) (966656) (32768) (16384) t_60 = true := combine_splitY2 (by decide) c_50 c_59
private def t_61 : TwoVarTree := .splitY3 t_49 t_60
private theorem c_61 : checkTwoVarTree true (327680) (851968) (65536) (65536) (98304) (950272) (32768) (32768) t_61 = true := combine_splitY3 (by decide) c_49 c_60
private def t_62 : TwoVarTree := .splitX3 t_28 t_61
private theorem c_62 : checkTwoVarTree true (327680) (851968) (65536) (65536) (65536) (950272) (65536) (32768) t_62 = true := combine_splitX3 (by decide) c_28 c_61
private def t_63 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨64,2⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨73,9⟩ ⟨0,0⟩ 5)) .skip) (.splitX3 (.splitX2 (.leaf ⟨0,8⟩ ⟨218,0⟩ ⟨14,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨2,-1⟩ 3)))))) .skip)))
private theorem c_63 : checkTwoVarTree true (327680) (851968) (65536) (65536) (32768) (1015808) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY2 .skip (.splitY3 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨40,0⟩ ⟨7,-2⟩ 2)) .skip) .skip) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨14,-5⟩ 3))) .skip)) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨30,-9⟩ 4) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨30,-9⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨50,0⟩ ⟨15,-4⟩ 4) (.splitY2 .skip (.leafQ3 4)))))) .skip)))) .skip)
private theorem c_64 : checkTwoVarTree true (327680) (851968) (65536) (65536) (98304) (1015808) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (327680) (851968) (65536) (65536) (65536) (1015808) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY3 t_62 t_65
private theorem c_66 : checkTwoVarTree true (327680) (851968) (65536) (65536) (65536) (983040) (65536) (65536) t_66 = true := combine_splitY3 (by decide) c_62 c_65

def s3_tree_336 : TwoVarTree := t_66
theorem s3_cert_336 : checkTwoVarTree true (327680) (851968) (65536) (65536) (65536) (983040) (65536) (65536) s3_tree_336 = true := c_66

end DualSmale
