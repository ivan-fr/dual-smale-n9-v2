import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨4,5⟩ ⟨64,4⟩ ⟨1,-1⟩ 3)))))) .skip)))) .skip)
private theorem c_0 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-196608) (983040) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-229376) (950272) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨6,7⟩ ⟨72,-8⟩ ⟨0,0⟩ 7) .skip) (.splitY3 (.leaf ⟨3,4⟩ ⟨40,0⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_2 : checkTwoVarTree true (753664) (540672) (32768) (16384) (-229376) (950272) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨15,20⟩ ⟨158,-12⟩ ⟨0,-2⟩ 4) (.splitX2 .skip (.leaf ⟨4,4⟩ ⟨67,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨7,8⟩ ⟨112,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨7,8⟩ ⟨94,0⟩ ⟨0,0⟩ 6)) .skip))
private theorem c_3 : checkTwoVarTree true (737280) (573440) (16384) (16384) (-229376) (950272) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨6,11⟩ ⟨120,32⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨2,3⟩ ⟨56,-4⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨6,13⟩ ⟨130,48⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨2,3⟩ ⟨60,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,3⟩ ⟨56,-1⟩ ⟨0,0⟩ 6))))
private theorem c_4 : checkTwoVarTree true (770048) (573440) (16384) (16384) (-229376) (950272) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (753664) (573440) (32768) (16384) (-229376) (950272) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (753664) (557056) (32768) (32768) (-229376) (950272) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitX2 t_1 t_6
private theorem c_7 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-229376) (950272) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 .skip (.leaf ⟨6,11⟩ ⟨98,16⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨5,9⟩ ⟨100,17⟩ ⟨0,-1⟩ 3) (.leaf ⟨12,14⟩ ⟨162,0⟩ ⟨1,-2⟩ 2))))
private theorem c_8 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-229376) (933888) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨8,20⟩ ⟨198,48⟩ ⟨1,-2⟩ 5)) (.splitX3 (.leaf ⟨7,17⟩ ⟨200,50⟩ ⟨1,-2⟩ 3) (.leaf ⟨4,9⟩ ⟨100,28⟩ ⟨1,-1⟩ 3))) (.splitY2 (.leaf ⟨7,9⟩ ⟨112,0⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨7,9⟩ ⟨128,8⟩ ⟨1,-1⟩ 2) (.leaf ⟨7,10⟩ ⟨128,16⟩ ⟨0,0⟩ 3))))
private theorem c_9 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-229376) (933888) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-229376) (933888) (32768) (16384) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨8,10⟩ ⟨214,-6⟩ ⟨1,-1⟩ 2))))))
private theorem c_11 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-229376) (966656) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-229376) (950272) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,10⟩ ⟨120,16⟩ ⟨0,-1⟩ 3) .skip) (.splitY3 (.leaf ⟨8,9⟩ ⟨124,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨5,13⟩ ⟨156,16⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨3,6⟩ ⟨112,16⟩ ⟨0,0⟩ 3)))))
private theorem c_13 : checkTwoVarTree true (737280) (606208) (16384) (16384) (-229376) (950272) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,9⟩ ⟨132,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,2⟩ ⟨48,4⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,7⟩ ⟨120,32⟩ ⟨0,0⟩ 3))) (.leaf ⟨3,7⟩ ⟨120,34⟩ ⟨0,0⟩ 4))
private theorem c_14 : checkTwoVarTree true (770048) (606208) (16384) (16384) (-229376) (950272) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-229376) (950272) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,13⟩ ⟨140,60⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨5,9⟩ ⟨176,8⟩ ⟨1,-1⟩ 4) (.splitX2 (.leaf ⟨5,9⟩ ⟨128,10⟩ ⟨1,-1⟩ 2) (.leaf ⟨5,5⟩ ⟨144,-10⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨5,6⟩ ⟨96,16⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,9⟩ ⟨144,4⟩ ⟨0,0⟩ 6) (.leaf ⟨5,10⟩ ⟨184,48⟩ ⟨0,0⟩ 3)))) (.leaf ⟨5,14⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_16 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-229376) (950272) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-229376) (950272) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX2 t_12 t_17
private theorem c_18 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-229376) (950272) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_12 c_17
private def t_19 : TwoVarTree := .splitY2 t_7 t_18
private theorem c_19 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-229376) (950272) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_7 c_18
private def t_20 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨15,20⟩ ⟨172,16⟩ ⟨1,-2⟩ 3))))) .skip)
private theorem c_20 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-163840) (950272) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨48,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨19,21⟩ ⟨168,-8⟩ ⟨1,-2⟩ 2) (.leaf ⟨10,11⟩ ⟨100,8⟩ ⟨0,-1⟩ 3)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨11,10⟩ ⟨134,6⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨11,8⟩ ⟨118,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨6,9⟩ ⟨94,2⟩ ⟨0,0⟩ 2))))))
private theorem c_21 : checkTwoVarTree true (753664) (540672) (32768) (16384) (-163840) (950272) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨9,13⟩ ⟨108,16⟩ ⟨0,-1⟩ 3) .skip) (.splitY3 (.leaf ⟨11,11⟩ ⟨134,6⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨11,10⟩ ⟨108,2⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨2,3⟩ ⟨54,4⟩ ⟨0,0⟩ 2)) (.leaf ⟨9,13⟩ ⟨136,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨6,13⟩ ⟨140,32⟩ ⟨0,0⟩ 5)))
private theorem c_22 : checkTwoVarTree true (753664) (573440) (32768) (16384) (-163840) (950272) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (753664) (557056) (32768) (32768) (-163840) (950272) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-163840) (950272) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.leaf ⟨10,11⟩ ⟨132,4⟩ ⟨1,-1⟩ 3)))) (.splitY2 (.splitX3 (.leaf ⟨14,12⟩ ⟨148,-18⟩ ⟨1,-2⟩ 2) (.leaf ⟨10,11⟩ ⟨114,2⟩ ⟨1,-1⟩ 2)) (.leaf ⟨10,11⟩ ⟨126,0⟩ ⟨1,-1⟩ 3))) .skip)
private theorem c_25 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-163840) (950272) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨13,18⟩ ⟨196,10⟩ ⟨2,-3⟩ 3) (.leaf ⟨7,9⟩ ⟨108,16⟩ ⟨1,-1⟩ 4)) (.splitX3 (.leaf ⟨5,9⟩ ⟨98,16⟩ ⟨1,-1⟩ 3) (.leaf ⟨10,10⟩ ⟨138,0⟩ ⟨1,-1⟩ 3))) .skip)
private theorem c_26 : checkTwoVarTree true (671744) (638976) (16384) (16384) (-163840) (950272) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,11⟩ ⟨112,16⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨7,9⟩ ⟨128,0⟩ ⟨1,-1⟩ 5))) (.splitY3 (.leaf ⟨10,11⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨7,9⟩ ⟨148,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨2,9⟩ ⟨100,56⟩ ⟨1,-1⟩ 2))))
private theorem c_27 : checkTwoVarTree true (704512) (638976) (16384) (16384) (-163840) (950272) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-163840) (950272) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY2 t_25 t_28
private theorem c_29 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-163840) (950272) (32768) (32768) t_29 = true := combine_splitY2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,9⟩ ⟨120,-8⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨3,6⟩ ⟨88,16⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨7,14⟩ ⟨148,24⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨11,11⟩ ⟨130,2⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨6,9⟩ ⟨116,0⟩ ⟨0,0⟩ 4) (.leaf ⟨3,7⟩ ⟨102,32⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,9⟩ ⟨128,32⟩ ⟨0,0⟩ 4))))
private theorem c_30 : checkTwoVarTree true (737280) (606208) (16384) (16384) (-163840) (950272) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.leaf ⟨5,9⟩ ⟨120,32⟩ ⟨0,0⟩ 3) (.leaf ⟨5,9⟩ ⟨128,48⟩ ⟨0,0⟩ 2))
private theorem c_31 : checkTwoVarTree true (770048) (606208) (16384) (16384) (-163840) (950272) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-163840) (950272) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨5,11⟩ ⟨148,50⟩ ⟨0,0⟩ 7) (.leaf ⟨5,10⟩ ⟨144,52⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,6⟩ ⟨112,24⟩ ⟨0,0⟩ 2))
private theorem c_33 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-163840) (950272) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-163840) (950272) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_29 t_34
private theorem c_35 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-163840) (950272) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_29 c_34
private def t_36 : TwoVarTree := .splitY2 t_24 t_35
private theorem c_36 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-163840) (950272) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_24 c_35
private def t_37 : TwoVarTree := .splitX3 t_19 t_36
private theorem c_37 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-196608) (950272) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_19 c_36
private def t_38 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨164,0⟩ ⟨0,0⟩ 3))) .skip))) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,7⟩ ⟨200,16⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨176,24⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨2,5⟩ ⟨156,-8⟩ ⟨0,0⟩ 6) (.leaf ⟨1,2⟩ ⟨68,4⟩ ⟨0,0⟩ 3)) .skip))))))
private theorem c_38 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-229376) (1015808) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨3,7⟩ ⟨184,8⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨144,24⟩ ⟨0,0⟩ 2)) (.leaf ⟨2,7⟩ ⟨128,32⟩ ⟨0,0⟩ 5)) .skip))) (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨2,5⟩ ⟨120,16⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨2,5⟩ ⟨116,32⟩ ⟨0,0⟩ 3))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨1,4⟩ ⟨60,16⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨5,6⟩ ⟨192,0⟩ ⟨0,0⟩ 3) .skip))))))
private theorem c_39 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-163840) (1015808) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-196608) (1015808) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY3 t_37 t_40
private theorem c_41 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-196608) (983040) (65536) (65536) t_41 = true := combine_splitY3 (by decide) c_37 c_40
private def t_42 : TwoVarTree := .splitX2 t_0 t_41
private theorem c_42 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-196608) (983040) (65536) (65536) t_42 = true := combine_splitX2 (by decide) c_0 c_41
private def t_43 : TwoVarTree := .skip
private theorem c_43 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-229376) (950272) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,10⟩ ⟨136,28⟩ ⟨1,-2⟩ 3))) (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨13,10⟩ ⟨192,-40⟩ ⟨1,-3⟩ 2)) (.leaf ⟨10,10⟩ ⟨188,-2⟩ ⟨1,-3⟩ 3))))
private theorem c_44 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-229376) (933888) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨7,12⟩ ⟨204,24⟩ ⟨2,-3⟩ 2))) (.splitX3 (.splitX2 .skip (.leaf ⟨6,10⟩ ⟨212,16⟩ ⟨3,-3⟩ 3)) (.splitX2 (.leaf ⟨8,6⟩ ⟨176,-40⟩ ⟨1,-4⟩ 3) (.leaf ⟨3,5⟩ ⟨96,8⟩ ⟨0,-1⟩ 2)))) (.splitY2 (.splitX3 (.leaf ⟨8,12⟩ ⟨200,0⟩ ⟨2,-3⟩ 3) (.leaf ⟨3,5⟩ ⟨80,8⟩ ⟨0,-1⟩ 2)) (.leaf ⟨5,8⟩ ⟨160,24⟩ ⟨2,-2⟩ 4)))
private theorem c_45 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-229376) (933888) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-229376) (933888) (32768) (16384) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,10⟩ ⟨192,32⟩ ⟨2,-3⟩ 4)))))
private theorem c_47 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-229376) (966656) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-229376) (950272) (32768) (32768) t_48 = true := combine_splitY3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX2 t_43 t_48
private theorem c_49 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-229376) (950272) (32768) (32768) t_49 = true := combine_splitX2 (by decide) c_43 c_48
private def t_50 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨7,6⟩ ⟨184,-32⟩ ⟨1,-4⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨3,6⟩ ⟨152,16⟩ ⟨2,-3⟩ 3) (.leaf ⟨3,4⟩ ⟨158,0⟩ ⟨2,-3⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨80,0⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,2⟩ ⟨76,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨5,10⟩ ⟨186,8⟩ ⟨1,-2⟩ 3)))))
private theorem c_50 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-229376) (933888) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨2,4⟩ ⟨128,16⟩ ⟨2,-3⟩ 3)) (.splitX2 (.leaf ⟨3,3⟩ ⟨160,-20⟩ ⟨1,-5⟩ 5) (.leaf ⟨5,4⟩ ⟨192,-46⟩ ⟨1,-6⟩ 3))) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,3⟩ ⟨176,-32⟩ ⟨1,-5⟩ 3) (.leaf ⟨2,5⟩ ⟨140,-8⟩ ⟨1,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨56,-16⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨1,-3⟩ 3) (.leaf ⟨5,3⟩ ⟨176,-56⟩ ⟨0,-3⟩ 2))))
private theorem c_51 : checkTwoVarTree true (540672) (770048) (16384) (16384) (-229376) (933888) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨6,5⟩ ⟨184,-16⟩ ⟨2,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 6))
private theorem c_52 : checkTwoVarTree true (573440) (770048) (16384) (16384) (-229376) (933888) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-229376) (933888) (32768) (16384) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY2 t_50 t_53
private theorem c_54 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-229376) (933888) (32768) (16384) t_54 = true := combine_splitY2 (by decide) c_50 c_53
private def t_55 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨4,3⟩ ⟨176,-16⟩ ⟨2,-4⟩ 3))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨3,5⟩ ⟨140,-16⟩ ⟨0,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨88,-48⟩ ⟨0,-3⟩ 4))))))
private theorem c_55 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-229376) (966656) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-229376) (950272) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨7,6⟩ ⟨176,-16⟩ ⟨1,-3⟩ 3) (.leaf ⟨3,5⟩ ⟨96,8⟩ ⟨1,-2⟩ 2)) .skip) (.splitY3 (.leaf ⟨3,5⟩ ⟨112,0⟩ ⟨1,-2⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨136,8⟩ ⟨1,-2⟩ 3)) (.leaf ⟨7,6⟩ ⟨202,-20⟩ ⟨2,-5⟩ 7))))
private theorem c_57 : checkTwoVarTree true (606208) (737280) (16384) (16384) (-229376) (950272) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,10⟩ ⟨156,-4⟩ ⟨0,0⟩ 8) (.splitX3 (.leaf ⟨6,9⟩ ⟨218,34⟩ ⟨3,-4⟩ 3) (.leaf ⟨7,7⟩ ⟨202,-16⟩ ⟨3,-4⟩ 5))) (.splitY3 (.leaf ⟨1,1⟩ ⟨32,1⟩ ⟨0,0⟩ 3) (.leaf ⟨1,3⟩ ⟨96,32⟩ ⟨1,-1⟩ 5)))
private theorem c_58 : checkTwoVarTree true (638976) (737280) (16384) (16384) (-229376) (950272) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-229376) (950272) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨160,-32⟩ ⟨1,-2⟩ 6) (.splitX3 (.leaf ⟨5,6⟩ ⟨200,-8⟩ ⟨2,-4⟩ 4) (.splitX2 (.leaf ⟨5,5⟩ ⟨176,-32⟩ ⟨2,-5⟩ 2) (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨1,-2⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨160,-48⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨1,2⟩ ⟨144,0⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨144,-24⟩ ⟨1,-2⟩ 4))))
private theorem c_60 : checkTwoVarTree true (606208) (770048) (16384) (16384) (-229376) (950272) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,7⟩ ⟨176,48⟩ ⟨0,0⟩ 2) (.leaf ⟨6,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨160,-48⟩ ⟨1,-2⟩ 5))
private theorem c_61 : checkTwoVarTree true (638976) (770048) (16384) (16384) (-229376) (950272) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-229376) (950272) (32768) (32768) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY2 t_59 t_62
private theorem c_63 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-229376) (950272) (32768) (32768) t_63 = true := combine_splitY2 (by decide) c_59 c_62
private def t_64 : TwoVarTree := .splitX2 t_56 t_63
private theorem c_64 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-229376) (950272) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_56 c_63
private def t_65 : TwoVarTree := .splitY2 t_49 t_64
private theorem c_65 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-229376) (950272) (32768) (32768) t_65 = true := combine_splitY2 (by decide) c_49 c_64
private def t_66 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨6,11⟩ ⟨184,8⟩ ⟨1,-3⟩ 5)))))) .skip)
private theorem c_66 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-163840) (950272) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨86,-8⟩ ⟨1,-2⟩ 3)))) (.splitY2 (.splitX3 (.leaf ⟨13,12⟩ ⟨192,-32⟩ ⟨2,-4⟩ 5) (.splitX2 (.leaf ⟨9,10⟩ ⟨148,-8⟩ ⟨1,-2⟩ 3) (.leaf ⟨10,10⟩ ⟨144,-16⟩ ⟨1,-2⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨8,10⟩ ⟨152,-4⟩ ⟨1,-3⟩ 2) (.leaf ⟨6,9⟩ ⟨124,16⟩ ⟨1,-2⟩ 2)) (.leaf ⟨10,10⟩ ⟨160,-12⟩ ⟨1,-2⟩ 4))))
private theorem c_67 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-163840) (933888) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨4,6⟩ ⟨96,4⟩ ⟨1,-2⟩ 2)) (.splitX2 (.leaf ⟨11,6⟩ ⟨180,-64⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨128,-4⟩ ⟨1,-2⟩ 4))) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,3⟩ ⟨64,0⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨3,5⟩ ⟨88,8⟩ ⟨0,-1⟩ 2)) (.leaf ⟨3,5⟩ ⟨80,8⟩ ⟨0,-1⟩ 3)))
private theorem c_68 : checkTwoVarTree true (606208) (704512) (16384) (16384) (-163840) (933888) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.leaf ⟨3,5⟩ ⟨72,8⟩ ⟨0,-1⟩ 3) (.leaf ⟨7,10⟩ ⟨160,16⟩ ⟨0,0⟩ 4))
private theorem c_69 : checkTwoVarTree true (638976) (704512) (16384) (16384) (-163840) (933888) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-163840) (933888) (32768) (16384) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY2 t_67 t_70
private theorem c_71 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-163840) (933888) (32768) (16384) t_71 = true := combine_splitY2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,7⟩ ⟨128,16⟩ ⟨2,-3⟩ 3)))) (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨80,8⟩ ⟨1,-2⟩ 2)) (.leaf ⟨7,10⟩ ⟨188,16⟩ ⟨2,-3⟩ 4)))))
private theorem c_72 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-163840) (966656) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-163840) (950272) (32768) (32768) t_73 = true := combine_splitY3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX2 t_66 t_73
private theorem c_74 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-163840) (950272) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_66 c_73
private def t_75 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨144,-2⟩ ⟨-1,-2⟩ 4))) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 5))))
private theorem c_75 : checkTwoVarTree true (540672) (737280) (16384) (16384) (-163840) (933888) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨5,8⟩ ⟨154,-8⟩ ⟨2,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-48⟩ ⟨1,-5⟩ 4)) (.splitX2 (.leaf ⟨6,11⟩ ⟨144,-16⟩ ⟨1,-3⟩ 4) (.leaf ⟨7,8⟩ ⟨176,12⟩ ⟨1,-3⟩ 3))) (.splitX3 (.leaf ⟨7,8⟩ ⟨200,-12⟩ ⟨2,-5⟩ 8) (.splitX2 (.leaf ⟨7,10⟩ ⟨204,8⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨176,-16⟩ ⟨1,-3⟩ 3))))
private theorem c_76 : checkTwoVarTree true (573440) (737280) (16384) (16384) (-163840) (933888) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-163840) (933888) (32768) (16384) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .skip
private theorem c_78 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-163840) (966656) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-163840) (950272) (32768) (32768) t_79 = true := combine_splitY3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 5) (.leaf ⟨5,4⟩ ⟨148,-50⟩ ⟨0,-4⟩ 3)) (.splitX2 (.leaf ⟨7,10⟩ ⟨206,-32⟩ ⟨0,-4⟩ 4) (.leaf ⟨5,4⟩ ⟨160,-46⟩ ⟨0,-4⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨0,-1⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨5,6⟩ ⟨192,-32⟩ ⟨0,-4⟩ 5)))))
private theorem c_80 : checkTwoVarTree true (540672) (770048) (16384) (16384) (-163840) (950272) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨176,-80⟩ ⟨0,-3⟩ 7) (.leaf ⟨6,11⟩ ⟨192,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨3,3⟩ ⟨164,-14⟩ ⟨2,-5⟩ 3)) (.splitX2 (.leaf ⟨4,11⟩ ⟨192,0⟩ ⟨3,-6⟩ 6) (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨1,-3⟩ 4))))
private theorem c_81 : checkTwoVarTree true (573440) (761856) (16384) (8192) (-163840) (950272) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY3 (.leaf ⟨2,2⟩ ⟨61,-3⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨160,-34⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨160,-72⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨0,-1⟩ 4)))
private theorem c_82 : checkTwoVarTree true (573440) (778240) (16384) (8192) (-163840) (950272) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (573440) (770048) (16384) (16384) (-163840) (950272) (32768) (32768) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX2 t_80 t_83
private theorem c_84 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-163840) (950272) (32768) (32768) t_84 = true := combine_splitX2 (by decide) c_80 c_83
private def t_85 : TwoVarTree := .splitY2 t_79 t_84
private theorem c_85 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-163840) (950272) (32768) (32768) t_85 = true := combine_splitY2 (by decide) c_79 c_84
private def t_86 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,5⟩ ⟨96,8⟩ ⟨0,-1⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨7,4⟩ ⟨164,-60⟩ ⟨1,-5⟩ 3)) (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨96,0⟩ ⟨1,-3⟩ 2)))) (.splitY3 (.leaf ⟨6,11⟩ ⟨200,32⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨3,5⟩ ⟨120,0⟩ ⟨1,-3⟩ 3) (.leaf ⟨3,3⟩ ⟨112,-6⟩ ⟨1,-3⟩ 4))))
private theorem c_86 : checkTwoVarTree true (606208) (737280) (16384) (16384) (-163840) (950272) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,12⟩ ⟨176,48⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨2,0⟩ ⟨42,-34⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨144,-32⟩ ⟨1,-2⟩ 2)) (.leaf ⟨0,0⟩ ⟨176,-84⟩ ⟨0,-3⟩ 4))) (.leaf ⟨7,10⟩ ⟨128,0⟩ ⟨0,0⟩ 8))
private theorem c_87 : checkTwoVarTree true (638976) (737280) (16384) (16384) (-163840) (950272) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-163840) (950272) (32768) (32768) t_88 = true := combine_splitX2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨11,7⟩ ⟨208,-60⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-3⟩ 3))) (.splitY3 (.leaf ⟨6,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨32,1⟩ ⟨0,0⟩ 7))) (.leaf ⟨3,7⟩ ⟨176,48⟩ ⟨0,0⟩ 7))
private theorem c_89 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-163840) (950272) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-163840) (950272) (32768) (32768) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitX2 t_85 t_90
private theorem c_91 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-163840) (950272) (32768) (32768) t_91 = true := combine_splitX2 (by decide) c_85 c_90
private def t_92 : TwoVarTree := .splitY2 t_74 t_91
private theorem c_92 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-163840) (950272) (32768) (32768) t_92 = true := combine_splitY2 (by decide) c_74 c_91
private def t_93 : TwoVarTree := .splitX3 t_65 t_92
private theorem c_93 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-196608) (950272) (65536) (32768) t_93 = true := combine_splitX3 (by decide) c_65 c_92
private def t_94 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨2,5⟩ ⟨204,16⟩ ⟨2,-3⟩ 5) (.leaf ⟨1,2⟩ ⟨112,0⟩ ⟨1,-2⟩ 2)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨96,0⟩ ⟨1,-2⟩ 2))) (.splitY2 (.splitX2 .skip (.leaf ⟨3,3⟩ ⟨200,-16⟩ ⟨3,-4⟩ 2)) (.leaf ⟨1,2⟩ ⟨144,0⟩ ⟨1,-2⟩ 3))))) .skip)))
private theorem c_94 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-229376) (1015808) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .skip
private theorem c_95 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-163840) (1015808) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .skip
private theorem c_96 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-163840) (1015808) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitY2 .skip (.splitX3 (.leaf ⟨3,5⟩ ⟨160,16⟩ ⟨3,-4⟩ 7) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨160,-84⟩ ⟨0,-3⟩ 4))))) .skip)
private theorem c_97 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-163840) (1015808) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨138,-16⟩ ⟨2,-5⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨1,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,-32⟩ ⟨1,-3⟩ 3))) .skip)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨3,5⟩ ⟨144,16⟩ ⟨1,-2⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨144,-40⟩ ⟨1,-3⟩ 3) (.leaf ⟨2,2⟩ ⟨64,1⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨3,7⟩ ⟨176,56⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_98 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-163840) (1015808) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-163840) (1015808) (32768) (32768) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitX2 t_96 t_99
private theorem c_100 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-163840) (1015808) (32768) (32768) t_100 = true := combine_splitX2 (by decide) c_96 c_99
private def t_101 : TwoVarTree := .splitY2 t_95 t_100
private theorem c_101 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-163840) (1015808) (32768) (32768) t_101 = true := combine_splitY2 (by decide) c_95 c_100
private def t_102 : TwoVarTree := .splitX3 t_94 t_101
private theorem c_102 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-196608) (1015808) (65536) (32768) t_102 = true := combine_splitX3 (by decide) c_94 c_101
private def t_103 : TwoVarTree := .splitY3 t_93 t_102
private theorem c_103 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-196608) (983040) (65536) (65536) t_103 = true := combine_splitY3 (by decide) c_93 c_102
private def t_104 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨7,9⟩ ⟨140,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨4,9⟩ ⟨106,32⟩ ⟨1,-1⟩ 2)) .skip) (.splitY3 (.leaf ⟨7,9⟩ ⟨144,2⟩ ⟨1,-1⟩ 4) (.splitX3 .skip (.leaf ⟨8,12⟩ ⟨214,14⟩ ⟨2,-3⟩ 3))))
private theorem c_104 : checkTwoVarTree true (671744) (671744) (16384) (16384) (-229376) (950272) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,9⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨3,5⟩ ⟨112,10⟩ ⟨1,-1⟩ 5) (.leaf ⟨6,13⟩ ⟨200,40⟩ ⟨2,-1⟩ 3))) (.splitY3 (.leaf ⟨2,7⟩ ⟨80,40⟩ ⟨0,0⟩ 2) (.leaf ⟨3,10⟩ ⟨200,72⟩ ⟨1,-1⟩ 3)))
private theorem c_105 : checkTwoVarTree true (704512) (671744) (16384) (16384) (-229376) (950272) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX2 t_104 t_105
private theorem c_106 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-229376) (950272) (32768) (32768) t_106 = true := combine_splitX2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨10,10⟩ ⟨144,-12⟩ ⟨1,-1⟩ 5) (.splitX3 .skip (.leaf ⟨7,9⟩ ⟨140,0⟩ ⟨1,-2⟩ 6))) (.splitY3 (.leaf ⟨7,8⟩ ⟨128,8⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨7,9⟩ ⟨160,0⟩ ⟨1,-2⟩ 3) (.leaf ⟨7,9⟩ ⟨144,0⟩ ⟨1,-2⟩ 3))))
private theorem c_107 : checkTwoVarTree true (671744) (671744) (16384) (16384) (-163840) (950272) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,10⟩ ⟨144,-8⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨2,9⟩ ⟨108,56⟩ ⟨1,-1⟩ 2) (.leaf ⟨2,7⟩ ⟨80,36⟩ ⟨0,0⟩ 4))) (.leaf ⟨2,7⟩ ⟨88,44⟩ ⟨0,0⟩ 5))
private theorem c_108 : checkTwoVarTree true (704512) (671744) (16384) (16384) (-163840) (950272) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-163840) (950272) (32768) (32768) t_109 = true := combine_splitX2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitX3 t_106 t_109
private theorem c_110 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-196608) (950272) (65536) (32768) t_110 = true := combine_splitX3 (by decide) c_106 c_109
private def t_111 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,10⟩ ⟨154,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨6,9⟩ ⟨200,16⟩ ⟨2,-3⟩ 3) (.leaf ⟨7,10⟩ ⟨184,4⟩ ⟨2,-3⟩ 2))) (.splitY3 (.leaf ⟨2,7⟩ ⟨96,48⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨3,7⟩ ⟨200,48⟩ ⟨2,-1⟩ 5) (.leaf ⟨2,3⟩ ⟨96,16⟩ ⟨1,-1⟩ 2))))
private theorem c_111 : checkTwoVarTree true (671744) (704512) (16384) (16384) (-229376) (950272) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,7⟩ ⟨82,40⟩ ⟨0,0⟩ 2) (.leaf ⟨7,10⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨2,7⟩ ⟨112,52⟩ ⟨0,0⟩ 3))
private theorem c_112 : checkTwoVarTree true (704512) (704512) (16384) (16384) (-229376) (950272) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-229376) (950272) (32768) (32768) t_113 = true := combine_splitX2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,5⟩ ⟨84,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨6,9⟩ ⟨176,16⟩ ⟨3,-3⟩ 2) (.leaf ⟨7,10⟩ ⟨168,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,10⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨7,10⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨2,7⟩ ⟨92,48⟩ ⟨0,0⟩ 4))
private theorem c_114 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-163840) (950272) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX3 t_113 t_114
private theorem c_115 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-196608) (950272) (65536) (32768) t_115 = true := combine_splitX3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .splitY2 t_110 t_115
private theorem c_116 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-196608) (950272) (65536) (32768) t_116 = true := combine_splitY2 (by decide) c_110 c_115
private def t_117 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨3,4⟩ ⟨104,0⟩ ⟨1,-2⟩ 2)) (.splitX2 .skip (.leaf ⟨3,4⟩ ⟨96,2⟩ ⟨0,0⟩ 3))))) .skip))
private theorem c_117 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-196608) (1015808) (65536) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨3,6⟩ ⟨160,16⟩ ⟨1,-2⟩ 6)) .skip) (.splitY3 (.splitX3 (.leaf ⟨3,6⟩ ⟨176,10⟩ ⟨1,-1⟩ 4) (.leaf ⟨3,7⟩ ⟨144,24⟩ ⟨1,-2⟩ 2)) .skip)))
private theorem c_118 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-229376) (1015808) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 (.leaf ⟨3,5⟩ ⟨112,8⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,2⟩ ⟨96,0⟩ ⟨1,-2⟩ 4))) .skip) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨6,7⟩ ⟨202,-28⟩ ⟨3,-4⟩ 3) (.splitX2 (.leaf ⟨1,4⟩ ⟨57,16⟩ ⟨0,0⟩ 3) (.leaf ⟨2,5⟩ ⟨112,40⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨2,7⟩ ⟨120,52⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_119 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-163840) (1015808) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-196608) (1015808) (65536) (32768) t_120 = true := combine_splitX3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitY2 t_117 t_120
private theorem c_121 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-196608) (1015808) (65536) (32768) t_121 = true := combine_splitY2 (by decide) c_117 c_120
private def t_122 : TwoVarTree := .splitY3 t_116 t_121
private theorem c_122 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-196608) (983040) (65536) (65536) t_122 = true := combine_splitY3 (by decide) c_116 c_121
private def t_123 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,10⟩ ⟨172,40⟩ ⟨0,0⟩ 4) (.leaf ⟨5,6⟩ ⟨176,32⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,6⟩ ⟨160,32⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨5,8⟩ ⟨128,24⟩ ⟨0,0⟩ 3) (.leaf ⟨5,6⟩ ⟨144,32⟩ ⟨0,0⟩ 2)))
private theorem c_123 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-196608) (950272) (65536) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨46,0⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨1,5⟩ ⟨144,38⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,5⟩ ⟨160,32⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,5⟩ ⟨128,48⟩ ⟨0,0⟩ 8)) .skip)) (.splitY2 (.leaf ⟨2,5⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,5⟩ ⟨144,60⟩ ⟨0,0⟩ 3)))
private theorem c_124 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-229376) (1015808) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,8⟩ ⟨156,28⟩ ⟨0,0⟩ 4) (.leaf ⟨2,5⟩ ⟨124,32⟩ ⟨0,0⟩ 2)) (.leaf ⟨2,5⟩ ⟨104,32⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.leaf ⟨1,1⟩ ⟨36,-2⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.leaf ⟨2,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,6⟩ ⟨184,-8⟩ ⟨0,0⟩ 3)))
private theorem c_125 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-163840) (1015808) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX3 t_124 t_125
private theorem c_126 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-196608) (1015808) (65536) (32768) t_126 = true := combine_splitX3 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitY3 t_123 t_126
private theorem c_127 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-196608) (983040) (65536) (65536) t_127 = true := combine_splitY3 (by decide) c_123 c_126
private def t_128 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨5,6⟩ ⟨176,32⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨2,7⟩ ⟨80,48⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))
private theorem c_128 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-196608) (950272) (65536) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,4⟩ ⟨176,-16⟩ ⟨0,0⟩ 6) .skip) (.leaf ⟨3,4⟩ ⟨184,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,6⟩ ⟨176,-14⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨64,3⟩ ⟨0,0⟩ 6) (.leaf ⟨2,3⟩ ⟨120,24⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,6⟩ ⟨176,8⟩ ⟨0,0⟩ 3)))
private theorem c_129 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-196608) (1015808) (65536) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitY3 t_128 t_129
private theorem c_130 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-196608) (983040) (65536) (65536) t_130 = true := combine_splitY3 (by decide) c_128 c_129
private def t_131 : TwoVarTree := .splitY2 t_127 t_130
private theorem c_131 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-196608) (983040) (65536) (65536) t_131 = true := combine_splitY2 (by decide) c_127 c_130
private def t_132 : TwoVarTree := .splitX2 t_122 t_131
private theorem c_132 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-196608) (983040) (65536) (65536) t_132 = true := combine_splitX2 (by decide) c_122 c_131
private def t_133 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,3⟩ ⟨144,48⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨160,-32⟩ ⟨1,-2⟩ 3))) (.leaf ⟨0,0⟩ ⟨160,-48⟩ ⟨1,-2⟩ 4)) (.leaf ⟨4,7⟩ ⟨176,48⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 4) (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 2)) (.leaf ⟨12,7⟩ ⟨200,-48⟩ ⟨0,0⟩ 2)))
private theorem c_133 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-196608) (950272) (65536) (32768) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨2,5⟩ ⟨160,48⟩ ⟨3,-2⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,3⟩ ⟨136,32⟩ ⟨2,-1⟩ 6) (.leaf ⟨3,3⟩ ⟨200,-16⟩ ⟨3,-4⟩ 3)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨144,48⟩ ⟨1,-1⟩ 5) .skip) (.leaf ⟨1,3⟩ ⟨144,56⟩ ⟨0,0⟩ 4)))
private theorem c_134 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-229376) (1015808) (32768) (32768) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨112,0⟩ ⟨1,-2⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨66,-8⟩ ⟨1,-2⟩ 5) (.leaf ⟨2,5⟩ ⟨120,36⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,2⟩ ⟨65,-3⟩ ⟨1,-1⟩ 2) (.leaf ⟨2,3⟩ ⟨136,40⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_135 : checkTwoVarTree true (671744) (737280) (16384) (16384) (-163840) (1015808) (32768) (32768) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,5⟩ ⟨128,52⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,3⟩ ⟨128,48⟩ ⟨0,0⟩ 5) (.leaf ⟨1,3⟩ ⟨128,48⟩ ⟨0,0⟩ 4))) (.leaf ⟨4,7⟩ ⟨176,24⟩ ⟨0,0⟩ 3))
private theorem c_136 : checkTwoVarTree true (704512) (737280) (16384) (16384) (-163840) (1015808) (32768) (32768) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := .splitX2 t_135 t_136
private theorem c_137 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-163840) (1015808) (32768) (32768) t_137 = true := combine_splitX2 (by decide) c_135 c_136
private def t_138 : TwoVarTree := .splitX3 t_134 t_137
private theorem c_138 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-196608) (1015808) (65536) (32768) t_138 = true := combine_splitX3 (by decide) c_134 c_137
private def t_139 : TwoVarTree := .splitY3 t_133 t_138
private theorem c_139 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-196608) (983040) (65536) (65536) t_139 = true := combine_splitY3 (by decide) c_133 c_138
private def t_140 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨3,7⟩ ⟨176,56⟩ ⟨0,0⟩ 3) (.leaf ⟨4,7⟩ ⟨176,40⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,3⟩ ⟨184,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_140 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-196608) (950272) (65536) (32768) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨3,3⟩ ⟨212,-16⟩ ⟨3,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨1,-1⟩ 5)) .skip) (.leaf ⟨4,5⟩ ⟨200,8⟩ ⟨0,0⟩ 4)) (.leaf ⟨4,5⟩ ⟨184,8⟩ ⟨0,0⟩ 3))
private theorem c_141 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-229376) (1015808) (32768) (32768) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,7⟩ ⟨176,32⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨2,3⟩ ⟨128,16⟩ ⟨0,0⟩ 6) (.leaf ⟨4,5⟩ ⟨184,20⟩ ⟨0,0⟩ 4))) (.leaf ⟨4,5⟩ ⟨184,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,5⟩ ⟨176,28⟩ ⟨0,0⟩ 3))
private theorem c_142 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-163840) (1015808) (32768) (32768) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := .splitX3 t_141 t_142
private theorem c_143 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-196608) (1015808) (65536) (32768) t_143 = true := combine_splitX3 (by decide) c_141 c_142
private def t_144 : TwoVarTree := .splitY3 t_140 t_143
private theorem c_144 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-196608) (983040) (65536) (65536) t_144 = true := combine_splitY3 (by decide) c_140 c_143
private def t_145 : TwoVarTree := .splitY2 t_139 t_144
private theorem c_145 : checkTwoVarTree true (688128) (753664) (32768) (32768) (-196608) (983040) (65536) (65536) t_145 = true := combine_splitY2 (by decide) c_139 c_144
private def t_146 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨8,3⟩ ⟨176,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨8,3⟩ ⟨176,-68⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨4,5⟩ ⟨186,14⟩ ⟨0,0⟩ 4) (.leaf ⟨5,5⟩ ⟨192,16⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨4,5⟩ ⟨184,32⟩ ⟨0,0⟩ 4) (.leaf ⟨3,3⟩ ⟨200,-8⟩ ⟨0,0⟩ 2))))
private theorem c_146 : checkTwoVarTree true (753664) (737280) (32768) (16384) (-196608) (983040) (65536) (65536) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := (.splitY3 (.leaf ⟨6,3⟩ ⟨184,-64⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨184,12⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨4,3⟩ ⟨200,-8⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_147 : checkTwoVarTree true (753664) (770048) (32768) (16384) (-196608) (983040) (65536) (65536) t_147 = true := by decide +kernel
private def t_148 : TwoVarTree := .splitY2 t_146 t_147
private theorem c_148 : checkTwoVarTree true (753664) (753664) (32768) (32768) (-196608) (983040) (65536) (65536) t_148 = true := combine_splitY2 (by decide) c_146 c_147
private def t_149 : TwoVarTree := .splitX2 t_145 t_148
private theorem c_149 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-196608) (983040) (65536) (65536) t_149 = true := combine_splitX2 (by decide) c_145 c_148
private def t_150 : TwoVarTree := .splitY2 t_132 t_149
private theorem c_150 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-196608) (983040) (65536) (65536) t_150 = true := combine_splitY2 (by decide) c_132 c_149
private def t_151 : TwoVarTree := .splitX2 t_103 t_150
private theorem c_151 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-196608) (983040) (65536) (65536) t_151 = true := combine_splitX2 (by decide) c_103 c_150
private def t_152 : TwoVarTree := .splitY2 t_42 t_151
private theorem c_152 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-196608) (983040) (65536) (65536) t_152 = true := combine_splitY2 (by decide) c_42 c_151

def s3_tree_307 : TwoVarTree := t_152
theorem s3_cert_307 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-196608) (983040) (65536) (65536) s3_tree_307 = true := c_152

end DualSmale
