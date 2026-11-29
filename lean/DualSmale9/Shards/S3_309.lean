import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 4))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨9,10⟩ ⟨176,-32⟩ ⟨1,-7⟩ 3)) (.leaf ⟨11,7⟩ ⟨164,-50⟩ ⟨0,-4⟩ 3)))))) .skip)
private theorem c_0 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-98304) (950272) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨4,5⟩ ⟨72,0⟩ ⟨1,-2⟩ 3)) (.splitX2 .skip (.leaf ⟨9,10⟩ ⟨136,-16⟩ ⟨2,-5⟩ 3)))) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨10,10⟩ ⟨144,-14⟩ ⟨1,-2⟩ 3) (.leaf ⟨5,5⟩ ⟨66,-8⟩ ⟨0,-1⟩ 2)) (.splitX2 (.leaf ⟨7,10⟩ ⟨112,4⟩ ⟨1,-2⟩ 2) (.leaf ⟨10,8⟩ ⟨116,-16⟩ ⟨2,-3⟩ 2))) (.splitX3 (.leaf ⟨10,10⟩ ⟨144,-16⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-3⟩ 4)))) .skip)
private theorem c_1 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-98304) (950272) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,5⟩ ⟨72,8⟩ ⟨0,-1⟩ 3) (.leaf ⟨9,6⟩ ⟨148,-44⟩ ⟨0,-3⟩ 2)) (.leaf ⟨9,10⟩ ⟨164,2⟩ ⟨2,-3⟩ 3)) (.splitX2 (.leaf ⟨11,8⟩ ⟨160,-38⟩ ⟨0,-4⟩ 3) (.leaf ⟨5,3⟩ ⟨66,-22⟩ ⟨0,-1⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨10,4⟩ ⟨176,-80⟩ ⟨0,-3⟩ 8) (.leaf ⟨7,11⟩ ⟨152,8⟩ ⟨2,-3⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨5,7⟩ ⟨128,0⟩ ⟨0,-2⟩ 3)))))
private theorem c_2 : checkTwoVarTree true (606208) (704512) (16384) (16384) (-98304) (950272) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,10⟩ ⟨132,16⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨80,8⟩ ⟨0,-1⟩ 2)) (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨66,0⟩ ⟨0,0⟩ 4)))) (.splitY3 (.leaf ⟨5,5⟩ ⟨82,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨160,8⟩ ⟨2,-3⟩ 4) (.leaf ⟨7,10⟩ ⟨176,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨7,11⟩ ⟨176,16⟩ ⟨2,-3⟩ 2) (.leaf ⟨7,10⟩ ⟨168,24⟩ ⟨0,0⟩ 3)))))
private theorem c_3 : checkTwoVarTree true (638976) (704512) (16384) (16384) (-98304) (950272) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-98304) (950272) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-98304) (950272) (32768) (32768) t_5 = true := combine_splitY2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitX2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-98304) (950272) (32768) (32768) t_6 = true := combine_splitX2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨11,8⟩ ⟨160,-38⟩ ⟨0,-4⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨11,6⟩ ⟨134,-42⟩ ⟨0,-5⟩ 3)))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨6,10⟩ ⟨144,0⟩ ⟨1,-4⟩ 3)) (.leaf ⟨7,5⟩ ⟨108,-26⟩ ⟨0,-2⟩ 3)) (.splitX2 (.leaf ⟨11,20⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨13,15⟩ ⟨194,-36⟩ ⟨0,-1⟩ 3)))))) .skip)
private theorem c_7 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-32768) (950272) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨9,10⟩ ⟨128,-16⟩ ⟨1,-3⟩ 3)) (.splitX2 .skip (.leaf ⟨10,10⟩ ⟨128,-16⟩ ⟨1,-2⟩ 3))) .skip)) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨10,10⟩ ⟨120,-16⟩ ⟨1,-3⟩ 2) (.leaf ⟨10,8⟩ ⟨108,-16⟩ ⟨2,-3⟩ 2)) (.leaf ⟨7,10⟩ ⟨96,6⟩ ⟨2,-3⟩ 4)) .skip) (.splitY3 (.leaf ⟨3,5⟩ ⟨52,10⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨7,10⟩ ⟨128,8⟩ ⟨2,-3⟩ 3))))))
private theorem c_8 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-32768) (950272) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨11,6⟩ ⟨132,-46⟩ ⟨0,-2⟩ 4) (.leaf ⟨7,10⟩ ⟨128,12⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨13,10⟩ ⟨156,-40⟩ ⟨0,-1⟩ 3) (.leaf ⟨7,10⟩ ⟨120,8⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨3,5⟩ ⟨66,12⟩ ⟨0,0⟩ 4) (.leaf ⟨7,10⟩ ⟨128,8⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨4,5⟩ ⟨88,0⟩ ⟨1,-2⟩ 4)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-5⟩ 5)))))
private theorem c_9 : checkTwoVarTree true (606208) (704512) (16384) (16384) (-32768) (950272) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,5⟩ ⟨68,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨3,5⟩ ⟨72,8⟩ ⟨1,-2⟩ 3) (.leaf ⟨3,5⟩ ⟨72,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨3,3⟩ ⟨58,-4⟩ ⟨1,-2⟩ 4) (.leaf ⟨3,5⟩ ⟨68,16⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨5,5⟩ ⟨72,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨7,10⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨5,3⟩ ⟨74,-16⟩ ⟨0,0⟩ 5))))
private theorem c_10 : checkTwoVarTree true (638976) (704512) (16384) (16384) (-32768) (950272) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-32768) (950272) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_8 t_11
private theorem c_12 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-32768) (950272) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .splitX2 t_7 t_12
private theorem c_13 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-32768) (950272) (32768) (32768) t_13 = true := combine_splitX2 (by decide) c_7 c_12
private def t_14 : TwoVarTree := .splitX3 t_6 t_13
private theorem c_14 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-65536) (950272) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_6 c_13
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-3⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨9,21⟩ ⟨156,-2⟩ ⟨0,0⟩ 4)))) .skip) (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨67,0⟩ ⟨0,-2⟩ 5)) (.leaf ⟨6,5⟩ ⟨140,-20⟩ ⟨0,-3⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨11,21⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨9,10⟩ ⟨192,-36⟩ ⟨0,-6⟩ 3)) (.leaf ⟨3,5⟩ ⟨52,-4⟩ ⟨0,0⟩ 4))) .skip))
private theorem c_15 : checkTwoVarTree true (540672) (737280) (16384) (16384) (-98304) (950272) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨4,5⟩ ⟨112,-2⟩ ⟨1,-3⟩ 4) (.leaf ⟨9,10⟩ ⟨190,-16⟩ ⟨1,-4⟩ 2)) (.splitX2 (.leaf ⟨9,10⟩ ⟨186,-4⟩ ⟨1,-4⟩ 3) (.leaf ⟨5,10⟩ ⟨116,4⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_16 : checkTwoVarTree true (573440) (729088) (16384) (8192) (-98304) (950272) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨160,16⟩ ⟨1,-3⟩ 3) (.leaf ⟨5,11⟩ ⟨184,36⟩ ⟨0,0⟩ 2)) (.leaf ⟨10,9⟩ ⟨200,-20⟩ ⟨2,-5⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨5,10⟩ ⟨186,16⟩ ⟨1,-3⟩ 6)) (.splitX2 .skip (.leaf ⟨7,8⟩ ⟨198,0⟩ ⟨1,-4⟩ 4))))
private theorem c_17 : checkTwoVarTree true (573440) (745472) (16384) (8192) (-98304) (950272) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (573440) (737280) (16384) (16384) (-98304) (950272) (32768) (32768) t_18 = true := combine_splitY2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-98304) (950272) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨9,21⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.splitX2 .skip (.leaf ⟨10,21⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨11,21⟩ ⟨166,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨5,10⟩ ⟨92,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,5⟩ ⟨56,-8⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨6,11⟩ ⟨136,-8⟩ ⟨1,-5⟩ 4) (.leaf ⟨7,11⟩ ⟨168,-8⟩ ⟨1,-5⟩ 3)) (.leaf ⟨3,5⟩ ⟨65,-4⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_20 : checkTwoVarTree true (540672) (737280) (16384) (16384) (-32768) (950272) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨9,9⟩ ⟨176,-22⟩ ⟨1,-5⟩ 3) (.leaf ⟨3,5⟩ ⟨72,4⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨5,10⟩ ⟨114,6⟩ ⟨0,0⟩ 4) (.leaf ⟨3,5⟩ ⟨70,8⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.leaf ⟨7,10⟩ ⟨160,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨148,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.leaf ⟨5,11⟩ ⟨148,8⟩ ⟨0,0⟩ 7)))))
private theorem c_21 : checkTwoVarTree true (573440) (737280) (16384) (16384) (-32768) (950272) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-32768) (950272) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX3 t_19 t_22
private theorem c_23 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-65536) (950272) (65536) (32768) t_23 = true := combine_splitX3 (by decide) c_19 c_22
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨7,8⟩ ⟨196,-36⟩ ⟨0,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-42⟩ ⟨0,-5⟩ 3)) (.splitX2 (.leaf ⟨5,10⟩ ⟨108,0⟩ ⟨0,0⟩ 3) (.leaf ⟨6,11⟩ ⟨162,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨0,-5⟩ 6)) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨136,8⟩ ⟨1,-6⟩ 6)) (.leaf ⟨0,0⟩ ⟨172,0⟩ ⟨1,-6⟩ 5)))))
private theorem c_24 : checkTwoVarTree true (540672) (770048) (16384) (16384) (-98304) (950272) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,3⟩ ⟨64,2⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨176,-40⟩ ⟨0,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨144,-2⟩ ⟨1,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-3⟩ 3) (.leaf ⟨3,5⟩ ⟨86,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨10,7⟩ ⟨200,-56⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-3⟩ 4))))
private theorem c_25 : checkTwoVarTree true (573440) (770048) (16384) (16384) (-98304) (950272) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-98304) (950272) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨6,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,5⟩ ⟨64,-10⟩ ⟨0,0⟩ 4))))) (.splitY3 (.leaf ⟨4,3⟩ ⟨80,-32⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨140,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,11⟩ ⟨160,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨156,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨6,11⟩ ⟨190,-8⟩ ⟨0,0⟩ 3)))))
private theorem c_27 : checkTwoVarTree true (540672) (770048) (16384) (16384) (-32768) (950272) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,11⟩ ⟨200,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨3,5⟩ ⟨72,-4⟩ ⟨0,0⟩ 8) (.leaf ⟨6,11⟩ ⟨212,24⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨3,5⟩ ⟨79,0⟩ ⟨0,0⟩ 4) (.leaf ⟨7,9⟩ ⟨200,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨7,8⟩ ⟨200,-20⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,5⟩ ⟨176,-20⟩ ⟨0,0⟩ 4) (.leaf ⟨10,7⟩ ⟨200,-56⟩ ⟨0,0⟩ 3))))
private theorem c_28 : checkTwoVarTree true (573440) (770048) (16384) (16384) (-32768) (950272) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-32768) (950272) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX3 t_26 t_29
private theorem c_30 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-65536) (950272) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitY2 t_23 t_30
private theorem c_31 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-65536) (950272) (65536) (32768) t_31 = true := combine_splitY2 (by decide) c_23 c_30
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,5⟩ ⟨80,16⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨176,-72⟩ ⟨0,-3⟩ 4)) (.splitX2 (.leaf ⟨5,5⟩ ⟨112,-20⟩ ⟨1,-4⟩ 4) (.leaf ⟨7,9⟩ ⟨192,8⟩ ⟨2,-3⟩ 3)))) (.splitY3 (.leaf ⟨9,11⟩ ⟨192,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨168,0⟩ ⟨1,-3⟩ 4) (.leaf ⟨6,11⟩ ⟨184,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-4⟩ 5))))
private theorem c_32 : checkTwoVarTree true (606208) (737280) (16384) (16384) (-98304) (950272) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨10,11⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,10⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 4))
private theorem c_33 : checkTwoVarTree true (638976) (737280) (16384) (16384) (-98304) (950272) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-98304) (950272) (32768) (32768) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,11⟩ ⟨160,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨1,-4⟩ 3)) (.leaf ⟨3,5⟩ ⟨76,4⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 .skip (.leaf ⟨3,5⟩ ⟨68,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,5⟩ ⟨80,16⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨9,11⟩ ⟨168,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,7⟩ ⟨88,56⟩ ⟨0,0⟩ 4))))
private theorem c_35 : checkTwoVarTree true (606208) (737280) (16384) (16384) (-32768) (950272) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.leaf ⟨3,14⟩ ⟨160,76⟩ ⟨0,0⟩ 4) (.leaf ⟨5,12⟩ ⟨176,48⟩ ⟨0,0⟩ 2))
private theorem c_36 : checkTwoVarTree true (638976) (737280) (16384) (16384) (-32768) (950272) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-32768) (950272) (32768) (32768) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX3 t_34 t_37
private theorem c_38 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-65536) (950272) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_34 c_37
private def t_39 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨9,11⟩ ⟨200,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨6,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,7⟩ ⟨200,-24⟩ ⟨0,0⟩ 3)) (.leaf ⟨11,7⟩ ⟨200,-48⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨1,7⟩ ⟨88,56⟩ ⟨0,0⟩ 4) (.leaf ⟨1,7⟩ ⟨96,56⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,7⟩ ⟨184,-48⟩ ⟨0,0⟩ 2)))
private theorem c_39 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-65536) (950272) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-65536) (950272) (65536) (32768) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX2 t_31 t_40
private theorem c_41 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-65536) (950272) (65536) (32768) t_41 = true := combine_splitX2 (by decide) c_31 c_40
private def t_42 : TwoVarTree := .splitY2 t_14 t_41
private theorem c_42 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-65536) (950272) (65536) (32768) t_42 = true := combine_splitY2 (by decide) c_14 c_41
private def t_43 : TwoVarTree := .skip
private theorem c_43 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-98304) (1015808) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-98304) (1015808) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨2,-3⟩ 4))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨160,8⟩ ⟨2,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,-8⟩ ⟨2,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨144,10⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨32,1⟩ ⟨0,0⟩ 3))))) .skip)
private theorem c_45 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-98304) (1015808) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨1,-3⟩ 4)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨160,-34⟩ ⟨1,-4⟩ 4))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨160,-4⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨2,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,22⟩ ⟨3,-5⟩ 4) (.leaf ⟨3,7⟩ ⟨176,48⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_46 : checkTwoVarTree true (606208) (770048) (16384) (16384) (-98304) (1015808) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨2,-3⟩ 5) (.leaf ⟨3,7⟩ ⟨176,48⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.leaf ⟨3,7⟩ ⟨176,48⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨2,-3⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨132,-20⟩ ⟨2,-3⟩ 3)))))
private theorem c_47 : checkTwoVarTree true (638976) (770048) (16384) (16384) (-98304) (1015808) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-98304) (1015808) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY2 t_45 t_48
private theorem c_49 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-98304) (1015808) (32768) (32768) t_49 = true := combine_splitY2 (by decide) c_45 c_48
private def t_50 : TwoVarTree := .splitX2 t_44 t_49
private theorem c_50 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-98304) (1015808) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_44 c_49
private def t_51 : TwoVarTree := .splitY2 t_43 t_50
private theorem c_51 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-98304) (1015808) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_43 c_50
private def t_52 : TwoVarTree := .skip
private theorem c_52 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-32768) (1015808) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨40,4⟩ ⟨0,0⟩ 3))))))) .skip)
private theorem c_53 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-32768) (1015808) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨34,3⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨32,1⟩ ⟨0,0⟩ 4))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨35,5⟩ ⟨0,0⟩ 4) (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨31,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 2))) .skip)))
private theorem c_54 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-32768) (1015808) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨2,3⟩ ⟨61,-2⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨2,3⟩ ⟨64,2⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,2⟩ ⟨58,-5⟩ ⟨0,0⟩ 3) (.leaf ⟨3,7⟩ ⟨176,48⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,7⟩ ⟨200,-24⟩ ⟨0,0⟩ 5)) .skip))
private theorem c_55 : checkTwoVarTree true (606208) (770048) (16384) (16384) (-32768) (1015808) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨7,7⟩ ⟨200,-24⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨192,8⟩ ⟨5,-6⟩ 3)))))
private theorem c_56 : checkTwoVarTree true (638976) (770048) (16384) (16384) (-32768) (1015808) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-32768) (1015808) (32768) (32768) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitY2 t_54 t_57
private theorem c_58 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-32768) (1015808) (32768) (32768) t_58 = true := combine_splitY2 (by decide) c_54 c_57
private def t_59 : TwoVarTree := .splitX2 t_53 t_58
private theorem c_59 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-32768) (1015808) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_53 c_58
private def t_60 : TwoVarTree := .splitY2 t_52 t_59
private theorem c_60 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-32768) (1015808) (32768) (32768) t_60 = true := combine_splitY2 (by decide) c_52 c_59
private def t_61 : TwoVarTree := .splitX3 t_51 t_60
private theorem c_61 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-65536) (1015808) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_51 c_60
private def t_62 : TwoVarTree := .splitY3 t_42 t_61
private theorem c_62 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-65536) (983040) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_42 c_61
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,5⟩ ⟨66,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨128,2⟩ ⟨2,-2⟩ 2)) (.leaf ⟨7,9⟩ ⟨120,2⟩ ⟨2,-3⟩ 3))) (.splitY3 (.leaf ⟨5,5⟩ ⟨68,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨7,9⟩ ⟨144,8⟩ ⟨1,-2⟩ 2) (.leaf ⟨7,10⟩ ⟨144,8⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,10⟩ ⟨134,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,5⟩ ⟨80,-6⟩ ⟨0,0⟩ 2)))))
private theorem c_63 : checkTwoVarTree true (671744) (671744) (16384) (16384) (-98304) (950272) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.leaf ⟨2,7⟩ ⟨72,44⟩ ⟨0,0⟩ 4) (.leaf ⟨2,7⟩ ⟨72,40⟩ ⟨0,0⟩ 2))
private theorem c_64 : checkTwoVarTree true (704512) (671744) (16384) (16384) (-98304) (950272) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-98304) (950272) (32768) (32768) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,5⟩ ⟨55,-2⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨76,0⟩ ⟨1,-1⟩ 2)) (.leaf ⟨10,10⟩ ⟨142,0⟩ ⟨2,-3⟩ 4))) (.splitY3 (.leaf ⟨5,5⟩ ⟨59,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,5⟩ ⟨80,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨5,5⟩ ⟨73,-4⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨5,5⟩ ⟨68,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,5⟩ ⟨68,0⟩ ⟨0,0⟩ 2)))
private theorem c_66 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-32768) (950272) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-65536) (950272) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 .skip (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨26,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨104,42⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨96,42⟩ ⟨0,0⟩ 2))))) .skip) (.splitY3 (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨94,48⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨80,34⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨2,7⟩ ⟨88,36⟩ ⟨0,0⟩ 5) (.leaf ⟨2,7⟩ ⟨82,36⟩ ⟨0,0⟩ 4)))) .skip))
private theorem c_68 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-65536) (1015808) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-65536) (983040) (65536) (65536) t_69 = true := combine_splitY3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨7,10⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨2,7⟩ ⟨88,48⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,7⟩ ⟨80,48⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨5,5⟩ ⟨78,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,10⟩ ⟨144,-14⟩ ⟨0,0⟩ 2)))
private theorem c_70 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-65536) (950272) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨2,2⟩ ⟨59,-5⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-48⟩ ⟨1,-3⟩ 5) (.leaf ⟨2,7⟩ ⟨108,56⟩ ⟨0,0⟩ 3))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨2,7⟩ ⟨104,44⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨2,7⟩ ⟨108,56⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨2,3⟩ ⟨120,32⟩ ⟨0,0⟩ 2))))))
private theorem c_71 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-98304) (1015808) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨7,10⟩ ⟨176,16⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨2,-3⟩ 4))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,5⟩ ⟨88,16⟩ ⟨0,0⟩ 4) (.leaf ⟨2,7⟩ ⟨96,40⟩ ⟨0,0⟩ 2)) (.leaf ⟨2,7⟩ ⟨96,48⟩ ⟨0,0⟩ 7)) .skip))
private theorem c_72 : checkTwoVarTree true (671744) (704512) (16384) (16384) (-32768) (1015808) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,7⟩ ⟨92,48⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨2,7⟩ ⟨92,48⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨2,5⟩ ⟨112,34⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨112,44⟩ ⟨0,0⟩ 2)))))
private theorem c_73 : checkTwoVarTree true (704512) (704512) (16384) (16384) (-32768) (1015808) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-32768) (1015808) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX3 t_71 t_74
private theorem c_75 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-65536) (1015808) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_71 c_74
private def t_76 : TwoVarTree := .splitY3 t_70 t_75
private theorem c_76 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-65536) (983040) (65536) (65536) t_76 = true := combine_splitY3 (by decide) c_70 c_75
private def t_77 : TwoVarTree := .splitY2 t_69 t_76
private theorem c_77 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-65536) (983040) (65536) (65536) t_77 = true := combine_splitY2 (by decide) c_69 c_76
private def t_78 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨11,8⟩ ⟨144,-12⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨11,10⟩ ⟨132,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨120,0⟩ ⟨0,0⟩ 1)))
private theorem c_78 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-65536) (950272) (65536) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,6⟩ ⟨152,16⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨5,6⟩ ⟨176,32⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨3,4⟩ ⟨160,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨5,6⟩ ⟨184,-4⟩ ⟨0,0⟩ 2))))) (.splitY2 (.splitY3 (.leaf ⟨5,6⟩ ⟨160,32⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨184,-6⟩ ⟨0,0⟩ 5)) (.leaf ⟨5,6⟩ ⟨176,16⟩ ⟨0,0⟩ 3)))
private theorem c_79 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-98304) (1015808) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,10⟩ ⟨148,52⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨5,10⟩ ⟨160,48⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨5,6⟩ ⟨176,8⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨5,6⟩ ⟨176,16⟩ ⟨0,0⟩ 2))))) (.splitY2 (.splitY3 (.leaf ⟨7,8⟩ ⟨144,32⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,6⟩ ⟨178,16⟩ ⟨0,0⟩ 3) (.leaf ⟨5,6⟩ ⟨176,24⟩ ⟨0,0⟩ 3))) (.leaf ⟨5,6⟩ ⟨176,32⟩ ⟨0,0⟩ 3)))
private theorem c_80 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-32768) (1015808) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-65536) (1015808) (65536) (32768) t_81 = true := combine_splitX3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitY3 t_78 t_81
private theorem c_82 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-65536) (983040) (65536) (65536) t_82 = true := combine_splitY3 (by decide) c_78 c_81
private def t_83 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨11,10⟩ ⟨160,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,10⟩ ⟨144,0⟩ ⟨0,0⟩ 3))
private theorem c_83 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-65536) (950272) (65536) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,6⟩ ⟨176,32⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨176,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨2,3⟩ ⟨112,32⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,6⟩ ⟨176,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,10⟩ ⟨160,32⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨176,16⟩ ⟨0,0⟩ 6)) (.leaf ⟨2,7⟩ ⟨112,56⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,6⟩ ⟨176,32⟩ ⟨0,0⟩ 3)))
private theorem c_84 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-65536) (1015808) (65536) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-65536) (983040) (65536) (65536) t_85 = true := combine_splitY3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitY2 t_82 t_85
private theorem c_86 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-65536) (983040) (65536) (65536) t_86 = true := combine_splitY2 (by decide) c_82 c_85
private def t_87 : TwoVarTree := .splitX2 t_77 t_86
private theorem c_87 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-65536) (983040) (65536) (65536) t_87 = true := combine_splitX2 (by decide) c_77 c_86
private def t_88 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨5,10⟩ ⟨160,48⟩ ⟨0,0⟩ 3) (.leaf ⟨12,7⟩ ⟨184,-40⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨10,11⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,11⟩ ⟨160,-8⟩ ⟨0,0⟩ 2)))
private theorem c_88 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-65536) (950272) (65536) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨2,7⟩ ⟨120,56⟩ ⟨0,0⟩ 7) (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨2,3⟩ ⟨136,32⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨2,5⟩ ⟨136,40⟩ ⟨0,0⟩ 3))))) (.splitY2 (.splitY3 (.leaf ⟨2,7⟩ ⟨112,56⟩ ⟨0,0⟩ 2) (.leaf ⟨2,5⟩ ⟨128,40⟩ ⟨0,0⟩ 4)) (.leaf ⟨4,7⟩ ⟨176,40⟩ ⟨0,0⟩ 3)))
private theorem c_89 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-98304) (1015808) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨2,5⟩ ⟨128,48⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨3,6⟩ ⟨176,40⟩ ⟨0,0⟩ 3))))) (.splitY2 (.leaf ⟨2,5⟩ ⟨112,40⟩ ⟨0,0⟩ 5) (.leaf ⟨4,7⟩ ⟨176,40⟩ ⟨0,0⟩ 3)))
private theorem c_90 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-32768) (1015808) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX3 t_89 t_90
private theorem c_91 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-65536) (1015808) (65536) (32768) t_91 = true := combine_splitX3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitY3 t_88 t_91
private theorem c_92 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-65536) (983040) (65536) (65536) t_92 = true := combine_splitY3 (by decide) c_88 c_91
private def t_93 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨7,3⟩ ⟨184,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨10,11⟩ ⟨176,0⟩ ⟨0,0⟩ 5))
private theorem c_93 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-65536) (950272) (65536) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,3⟩ ⟨176,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨4,7⟩ ⟨176,28⟩ ⟨0,0⟩ 4)) (.leaf ⟨4,5⟩ ⟨176,24⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,5⟩ ⟨176,32⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨3,7⟩ ⟨176,56⟩ ⟨0,0⟩ 8) (.leaf ⟨7,3⟩ ⟨184,-68⟩ ⟨0,0⟩ 3)) (.leaf ⟨8,7⟩ ⟨200,-24⟩ ⟨0,0⟩ 3)))
private theorem c_94 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-65536) (1015808) (65536) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-65536) (983040) (65536) (65536) t_95 = true := combine_splitY3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitY2 t_92 t_95
private theorem c_96 : checkTwoVarTree true (688128) (753664) (32768) (32768) (-65536) (983040) (65536) (65536) t_96 = true := combine_splitY2 (by decide) c_92 c_95
private def t_97 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨4,7⟩ ⟨176,40⟩ ⟨0,0⟩ 3) (.leaf ⟨9,7⟩ ⟨200,-24⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨8,3⟩ ⟨176,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨9,7⟩ ⟨200,-24⟩ ⟨0,0⟩ 2))))
private theorem c_97 : checkTwoVarTree true (753664) (737280) (32768) (16384) (-65536) (983040) (65536) (65536) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY3 (.leaf ⟨11,11⟩ ⟨200,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨6,3⟩ ⟨176,-68⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨6,3⟩ ⟨176,-68⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_98 : checkTwoVarTree true (753664) (770048) (32768) (16384) (-65536) (983040) (65536) (65536) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (753664) (753664) (32768) (32768) (-65536) (983040) (65536) (65536) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitX2 t_96 t_99
private theorem c_100 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-65536) (983040) (65536) (65536) t_100 = true := combine_splitX2 (by decide) c_96 c_99
private def t_101 : TwoVarTree := .splitY2 t_87 t_100
private theorem c_101 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-65536) (983040) (65536) (65536) t_101 = true := combine_splitY2 (by decide) c_87 c_100
private def t_102 : TwoVarTree := .splitX2 t_62 t_101
private theorem c_102 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-65536) (983040) (65536) (65536) t_102 = true := combine_splitX2 (by decide) c_62 c_101

def s3_tree_309 : TwoVarTree := t_102
theorem s3_cert_309 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-65536) (983040) (65536) (65536) s3_tree_309 = true := c_102

end DualSmale
