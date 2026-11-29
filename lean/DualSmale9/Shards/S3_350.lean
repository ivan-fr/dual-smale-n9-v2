import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨84,4⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨82,8⟩ ⟨0,0⟩ 3)))))) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨80,8⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨15,19⟩ ⟨160,8⟩ ⟨0,0⟩ 3)))))) .skip)))) .skip)
private theorem c_0 : checkTwoVarTree true (589824) (589824) (65536) (65536) (65536) (983040) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨22,17⟩ ⟨136,-16⟩ ⟨1,-2⟩ 3) (.leaf ⟨22,17⟩ ⟨136,-16⟩ ⟨0,0⟩ 4)) (.leaf ⟨11,9⟩ ⟨73,-8⟩ ⟨0,0⟩ 3)))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨22,21⟩ ⟨142,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX3 (.leaf ⟨11,9⟩ ⟨69,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨11,9⟩ ⟨67,-8⟩ ⟨0,0⟩ 5))))) .skip))
private theorem c_1 : checkTwoVarTree true (688128) (557056) (32768) (32768) (65536) (950272) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨23,24⟩ ⟨140,8⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨23,21⟩ ⟨138,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨6,5⟩ ⟨31,1⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨11,8⟩ ⟨116,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,8⟩ ⟨106,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨24,21⟩ ⟨124,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨11,8⟩ ⟨116,0⟩ ⟨0,0⟩ 5) (.leaf ⟨11,8⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))))
private theorem c_2 : checkTwoVarTree true (753664) (540672) (32768) (16384) (32768) (950272) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨23,16⟩ ⟨110,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨23,16⟩ ⟨108,-16⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨23,25⟩ ⟨140,8⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨12,8⟩ ⟨55,-4⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨11,8⟩ ⟨100,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitY3 (.leaf ⟨24,21⟩ ⟨124,4⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨11,8⟩ ⟨96,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,8⟩ ⟨92,0⟩ ⟨0,0⟩ 2))))))
private theorem c_3 : checkTwoVarTree true (753664) (540672) (32768) (16384) (98304) (950272) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (753664) (540672) (32768) (16384) (65536) (950272) (65536) (32768) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨23,17⟩ ⟨128,-16⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨23,16⟩ ⟨136,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,8⟩ ⟨98,-16⟩ ⟨0,0⟩ 5) (.splitX2 .skip (.leaf ⟨11,12⟩ ⟨112,8⟩ ⟨0,0⟩ 2))))) (.splitY2 (.leaf ⟨11,8⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨11,10⟩ ⟨94,0⟩ ⟨0,0⟩ 2)))
private theorem c_5 : checkTwoVarTree true (753664) (573440) (32768) (16384) (32768) (950272) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨23,23⟩ ⟨144,8⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨23,22⟩ ⟨144,2⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨11,12⟩ ⟨108,8⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,12⟩ ⟨102,4⟩ ⟨0,0⟩ 2))))) (.splitY2 (.splitY3 (.leaf ⟨24,21⟩ ⟨124,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨11,8⟩ ⟨84,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨92,2⟩ ⟨0,0⟩ 3))) (.leaf ⟨11,10⟩ ⟨90,2⟩ ⟨0,0⟩ 7)))
private theorem c_6 : checkTwoVarTree true (753664) (573440) (32768) (16384) (98304) (950272) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (753664) (573440) (32768) (16384) (65536) (950272) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (753664) (557056) (32768) (32768) (65536) (950272) (65536) (32768) t_8 = true := combine_splitY2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitX2 t_1 t_8
private theorem c_9 : checkTwoVarTree true (720896) (557056) (65536) (32768) (65536) (950272) (65536) (32768) t_9 = true := combine_splitX2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.leaf ⟨7,9⟩ ⟨64,0⟩ ⟨0,0⟩ 7) (.leaf ⟨7,9⟩ ⟨64,0⟩ ⟨0,0⟩ 6)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨10,9⟩ ⟨76,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨10,9⟩ ⟨80,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨11,13⟩ ⟨132,4⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,11⟩ ⟨122,0⟩ ⟨0,0⟩ 2))))))
private theorem c_10 : checkTwoVarTree true (688128) (606208) (32768) (16384) (32768) (950272) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨10,9⟩ ⟨76,-8⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨10,9⟩ ⟨80,0⟩ ⟨0,0⟩ 2)))) .skip) (.splitY2 (.splitY3 (.leaf ⟨10,9⟩ ⟨72,0⟩ ⟨0,0⟩ 7) .skip) (.splitY3 (.leaf ⟨10,9⟩ ⟨76,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨11,11⟩ ⟨118,2⟩ ⟨0,0⟩ 2)) .skip))))
private theorem c_11 : checkTwoVarTree true (688128) (606208) (32768) (16384) (98304) (950272) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (688128) (606208) (32768) (16384) (65536) (950272) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨10,9⟩ ⟨90,-4⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨10,9⟩ ⟨94,-4⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨8,9⟩ ⟨108,2⟩ ⟨0,0⟩ 3)) .skip))) (.splitY2 (.splitY3 (.leaf ⟨10,9⟩ ⟨84,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨10,9⟩ ⟨120,0⟩ ⟨0,0⟩ 4) (.leaf ⟨10,11⟩ ⟨116,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨10,9⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_13 : checkTwoVarTree true (688128) (638976) (32768) (16384) (32768) (950272) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨10,9⟩ ⟨88,0⟩ ⟨0,0⟩ 3) (.leaf ⟨10,9⟩ ⟨84,-4⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨10,9⟩ ⟨92,0⟩ ⟨0,0⟩ 3) .skip))
private theorem c_14 : checkTwoVarTree true (671744) (638976) (16384) (16384) (98304) (950272) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨10,9⟩ ⟨78,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨11,11⟩ ⟨120,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,11⟩ ⟨118,2⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨10,9⟩ ⟨82,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨10,9⟩ ⟨110,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨112,0⟩ ⟨0,0⟩ 3))))
private theorem c_15 : checkTwoVarTree true (704512) (638976) (16384) (16384) (98304) (950272) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (688128) (638976) (32768) (16384) (98304) (950272) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX3 t_13 t_16
private theorem c_17 : checkTwoVarTree true (688128) (638976) (32768) (16384) (65536) (950272) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .splitY2 t_12 t_17
private theorem c_18 : checkTwoVarTree true (688128) (622592) (32768) (32768) (65536) (950272) (65536) (32768) t_18 = true := combine_splitY2 (by decide) c_12 c_17
private def t_19 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨11,11⟩ ⟨76,0⟩ ⟨0,0⟩ 1) (.leaf ⟨11,11⟩ ⟨116,2⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨10,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨11,9⟩ ⟨96,0⟩ ⟨0,0⟩ 3))
private theorem c_19 : checkTwoVarTree true (753664) (606208) (32768) (16384) (32768) (950272) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨23,18⟩ ⟨138,-12⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,11⟩ ⟨106,0⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨11,11⟩ ⟨102,2⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨11,9⟩ ⟨68,-6⟩ ⟨0,0⟩ 1) (.leaf ⟨11,11⟩ ⟨110,2⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨11,9⟩ ⟨88,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,9⟩ ⟨90,0⟩ ⟨0,0⟩ 2)))
private theorem c_20 : checkTwoVarTree true (753664) (606208) (32768) (16384) (98304) (950272) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (753664) (606208) (32768) (16384) (65536) (950272) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨11,9⟩ ⟨100,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨11,9⟩ ⟨104,0⟩ ⟨0,0⟩ 4) (.leaf ⟨11,11⟩ ⟨108,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,9⟩ ⟨94,0⟩ ⟨0,0⟩ 2)))
private theorem c_22 : checkTwoVarTree true (753664) (638976) (32768) (16384) (65536) (950272) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (753664) (622592) (32768) (32768) (65536) (950272) (65536) (32768) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_18 t_23
private theorem c_24 : checkTwoVarTree true (720896) (622592) (65536) (32768) (65536) (950272) (65536) (32768) t_24 = true := combine_splitX2 (by decide) c_18 c_23
private def t_25 : TwoVarTree := .splitY2 t_9 t_24
private theorem c_25 : checkTwoVarTree true (720896) (589824) (65536) (65536) (65536) (950272) (65536) (32768) t_25 = true := combine_splitY2 (by decide) c_9 c_24
private def t_26 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨6,9⟩ ⟨140,32⟩ ⟨0,0⟩ 2)) .skip)))) .skip))
private theorem c_26 : checkTwoVarTree true (720896) (557056) (65536) (32768) (32768) (1015808) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .skip
private theorem c_27 : checkTwoVarTree true (688128) (622592) (32768) (32768) (32768) (1015808) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨6,9⟩ ⟨124,32⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨144,-16⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨5,13⟩ ⟨136,56⟩ ⟨0,0⟩ 2) (.leaf ⟨11,9⟩ ⟨144,-16⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_28 : checkTwoVarTree true (753664) (606208) (32768) (16384) (32768) (1015808) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨5,9⟩ ⟨118,36⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨5,9⟩ ⟨112,36⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨5,10⟩ ⟨132,48⟩ ⟨0,0⟩ 3) (.leaf ⟨5,6⟩ ⟨94,16⟩ ⟨0,0⟩ 6)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨11,9⟩ ⟨152,-12⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨11,9⟩ ⟨144,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨5,6⟩ ⟨152,16⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨5,6⟩ ⟨176,40⟩ ⟨0,0⟩ 2))))))
private theorem c_29 : checkTwoVarTree true (753664) (638976) (32768) (16384) (32768) (1015808) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (753664) (622592) (32768) (32768) (32768) (1015808) (32768) (32768) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX2 t_27 t_30
private theorem c_31 : checkTwoVarTree true (720896) (622592) (65536) (32768) (32768) (1015808) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_27 c_30
private def t_32 : TwoVarTree := .splitY2 t_26 t_31
private theorem c_32 : checkTwoVarTree true (720896) (589824) (65536) (65536) (32768) (1015808) (32768) (32768) t_32 = true := combine_splitY2 (by decide) c_26 c_31
private def t_33 : TwoVarTree := .skip
private theorem c_33 : checkTwoVarTree true (720896) (557056) (65536) (32768) (98304) (1015808) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .skip
private theorem c_34 : checkTwoVarTree true (688128) (622592) (32768) (32768) (98304) (1015808) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨136,-14⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨148,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨11,9⟩ ⟨136,-16⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨11,9⟩ ⟨132,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨11,9⟩ ⟨140,0⟩ ⟨0,0⟩ 2))) .skip)))
private theorem c_35 : checkTwoVarTree true (753664) (606208) (32768) (16384) (98304) (1015808) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨5,13⟩ ⟨128,50⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨5,13⟩ ⟨120,42⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,10⟩ ⟨116,40⟩ ⟨0,0⟩ 2) (.leaf ⟨5,14⟩ ⟨136,60⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨140,-14⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_36 : checkTwoVarTree true (737280) (638976) (16384) (16384) (98304) (1015808) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,9⟩ ⟨136,-12⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨11,9⟩ ⟨136,-12⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨5,6⟩ ⟨128,24⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨5,6⟩ ⟨144,32⟩ ⟨0,0⟩ 2)))))
private theorem c_37 : checkTwoVarTree true (770048) (638976) (16384) (16384) (98304) (1015808) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (753664) (638976) (32768) (16384) (98304) (1015808) (32768) (32768) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_35 t_38
private theorem c_39 : checkTwoVarTree true (753664) (622592) (32768) (32768) (98304) (1015808) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitX2 t_34 t_39
private theorem c_40 : checkTwoVarTree true (720896) (622592) (65536) (32768) (98304) (1015808) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_34 c_39
private def t_41 : TwoVarTree := .splitY2 t_33 t_40
private theorem c_41 : checkTwoVarTree true (720896) (589824) (65536) (65536) (98304) (1015808) (32768) (32768) t_41 = true := combine_splitY2 (by decide) c_33 c_40
private def t_42 : TwoVarTree := .splitX3 t_32 t_41
private theorem c_42 : checkTwoVarTree true (720896) (589824) (65536) (65536) (65536) (1015808) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_32 c_41
private def t_43 : TwoVarTree := .splitY3 t_25 t_42
private theorem c_43 : checkTwoVarTree true (720896) (589824) (65536) (65536) (65536) (983040) (65536) (65536) t_43 = true := combine_splitY3 (by decide) c_25 c_42
private def t_44 : TwoVarTree := .splitX2 t_0 t_43
private theorem c_44 : checkTwoVarTree true (655360) (589824) (131072) (65536) (65536) (983040) (65536) (65536) t_44 = true := combine_splitX2 (by decide) c_0 c_43

def s3_tree_350 : TwoVarTree := t_44
theorem s3_cert_350 : checkTwoVarTree true (655360) (589824) (131072) (65536) (65536) (983040) (65536) (65536) s3_tree_350 = true := c_44

end DualSmale
