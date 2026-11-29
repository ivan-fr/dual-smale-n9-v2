import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨13,20⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨11,20⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨14,11⟩ ⟨174,-48⟩ ⟨1,-3⟩ 4))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨13,20⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨11,21⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨3,5⟩ ⟨60,4⟩ ⟨0,0⟩ 4)))))) .skip)
private theorem c_0 : checkTwoVarTree true (557056) (688128) (32768) (32768) (32768) (950272) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨52,8⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨50,8⟩ ⟨0,0⟩ 4)))) .skip) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨6,9⟩ ⟨88,12⟩ ⟨0,0⟩ 3) (.leaf ⟨5,5⟩ ⟨56,-2⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,9⟩ ⟨88,2⟩ ⟨0,0⟩ 3) (.leaf ⟨5,5⟩ ⟨54,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.leaf ⟨1,1⟩ ⟨12,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨7,10⟩ ⟨128,16⟩ ⟨0,0⟩ 6)) .skip))))
private theorem c_1 : checkTwoVarTree true (622592) (671744) (32768) (16384) (32768) (950272) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨14,8⟩ ⟨146,-58⟩ ⟨0,-1⟩ 3) (.leaf ⟨7,10⟩ ⟨114,8⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,10⟩ ⟨112,2⟩ ⟨0,0⟩ 4) (.leaf ⟨9,10⟩ ⟨124,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.leaf ⟨9,10⟩ ⟨136,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨7,10⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitX2 .skip (.leaf ⟨7,10⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))))
private theorem c_2 : checkTwoVarTree true (606208) (704512) (16384) (16384) (32768) (950272) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,5⟩ ⟨62,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨7,10⟩ ⟨140,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 .skip (.leaf ⟨7,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,5⟩ ⟨76,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,5⟩ ⟨80,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 4))))
private theorem c_3 : checkTwoVarTree true (638976) (704512) (16384) (16384) (32768) (950272) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (622592) (704512) (32768) (16384) (32768) (950272) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (622592) (688128) (32768) (32768) (32768) (950272) (32768) (32768) t_5 = true := combine_splitY2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitX2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (589824) (688128) (65536) (32768) (32768) (950272) (32768) (32768) t_6 = true := combine_splitX2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨3,5⟩ ⟨51,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,5⟩ ⟨58,8⟩ ⟨0,0⟩ 4))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨56,8⟩ ⟨0,0⟩ 5)))))) .skip)
private theorem c_7 : checkTwoVarTree true (557056) (688128) (32768) (32768) (98304) (950272) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨48,8⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨46,8⟩ ⟨0,0⟩ 4)))) .skip) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨7,9⟩ ⟨84,6⟩ ⟨0,0⟩ 7) (.splitX2 (.leaf ⟨7,9⟩ ⟨84,6⟩ ⟨0,0⟩ 3) (.leaf ⟨5,5⟩ ⟨51,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.leaf ⟨9,10⟩ ⟨104,0⟩ ⟨0,0⟩ 4) .skip)))
private theorem c_8 : checkTwoVarTree true (622592) (671744) (32768) (16384) (98304) (950272) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨7,10⟩ ⟨112,8⟩ ⟨0,0⟩ 4) (.leaf ⟨9,10⟩ ⟨118,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,10⟩ ⟨110,16⟩ ⟨0,0⟩ 5) (.leaf ⟨9,10⟩ ⟨112,-4⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.leaf ⟨9,10⟩ ⟨124,0⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨7,10⟩ ⟨144,16⟩ ⟨0,0⟩ 3))) .skip)))
private theorem c_9 : checkTwoVarTree true (606208) (704512) (16384) (16384) (98304) (950272) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,5⟩ ⟨58,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨71,-4⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨71,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨1,1⟩ ⟨12,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,5⟩ ⟨78,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,5⟩ ⟨76,0⟩ ⟨0,0⟩ 4))))
private theorem c_10 : checkTwoVarTree true (638976) (704512) (16384) (16384) (98304) (950272) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (622592) (704512) (32768) (16384) (98304) (950272) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_8 t_11
private theorem c_12 : checkTwoVarTree true (622592) (688128) (32768) (32768) (98304) (950272) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .splitX2 t_7 t_12
private theorem c_13 : checkTwoVarTree true (589824) (688128) (65536) (32768) (98304) (950272) (32768) (32768) t_13 = true := combine_splitX2 (by decide) c_7 c_12
private def t_14 : TwoVarTree := .splitX3 t_6 t_13
private theorem c_14 : checkTwoVarTree true (589824) (688128) (65536) (32768) (65536) (950272) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_6 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨10,21⟩ ⟨176,0⟩ ⟨0,0⟩ 5) (.leaf ⟨5,10⟩ ⟨104,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,10⟩ ⟨112,8⟩ ⟨0,0⟩ 3))))
private theorem c_15 : checkTwoVarTree true (540672) (729088) (16384) (8192) (32768) (933888) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,5⟩ ⟨49,-3⟩ ⟨0,0⟩ 4) (.leaf ⟨5,10⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,5⟩ ⟨72,4⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨3,5⟩ ⟨52,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨3,5⟩ ⟨62,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,5⟩ ⟨72,8⟩ ⟨0,0⟩ 3)))
private theorem c_16 : checkTwoVarTree true (540672) (745472) (16384) (8192) (32768) (933888) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (540672) (737280) (16384) (16384) (32768) (933888) (32768) (16384) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree true (540672) (737280) (16384) (16384) (32768) (966656) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (540672) (737280) (16384) (16384) (32768) (950272) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,10⟩ ⟨126,16⟩ ⟨0,0⟩ 3) (.leaf ⟨3,5⟩ ⟨66,8⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨5,10⟩ ⟨128,32⟩ ⟨0,0⟩ 4) (.leaf ⟨9,11⟩ ⟨152,-8⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.leaf ⟨9,11⟩ ⟨176,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨5,11⟩ ⟨164,16⟩ ⟨0,0⟩ 5)) (.splitX2 .skip (.leaf ⟨6,11⟩ ⟨176,32⟩ ⟨0,0⟩ 8)))))
private theorem c_20 : checkTwoVarTree true (573440) (737280) (16384) (16384) (32768) (950272) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (557056) (737280) (32768) (16384) (32768) (950272) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,10⟩ ⟨116,12⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,10⟩ ⟨118,10⟩ ⟨0,0⟩ 5)))) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,5⟩ ⟨54,0⟩ ⟨0,0⟩ 5) (.leaf ⟨3,5⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,5⟩ ⟨70,8⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 .skip (.leaf ⟨3,5⟩ ⟨66,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,5⟩ ⟨66,4⟩ ⟨0,0⟩ 3))))
private theorem c_22 : checkTwoVarTree true (540672) (737280) (16384) (16384) (98304) (933888) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨5,10⟩ ⟨120,24⟩ ⟨0,0⟩ 4) (.leaf ⟨9,11⟩ ⟨148,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨3,5⟩ ⟨62,8⟩ ⟨0,0⟩ 4) (.leaf ⟨9,11⟩ ⟨144,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨9,11⟩ ⟨156,0⟩ ⟨0,0⟩ 4))
private theorem c_23 : checkTwoVarTree true (573440) (737280) (16384) (16384) (98304) (933888) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (557056) (737280) (32768) (16384) (98304) (933888) (32768) (16384) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨6,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨6,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))))
private theorem c_25 : checkTwoVarTree true (557056) (737280) (32768) (16384) (98304) (966656) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (557056) (737280) (32768) (16384) (98304) (950272) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_21 t_26
private theorem c_27 : checkTwoVarTree true (557056) (737280) (32768) (16384) (65536) (950272) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨6,11⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨6,11⟩ ⟨152,-4⟩ ⟨0,0⟩ 4))) .skip)) (.splitY3 (.leaf ⟨2,3⟩ ⟨50,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨168,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨6,11⟩ ⟨212,12⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨180,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,3⟩ ⟨68,4⟩ ⟨0,0⟩ 3)))))
private theorem c_28 : checkTwoVarTree true (540672) (770048) (16384) (16384) (32768) (950272) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,11⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨6,11⟩ ⟨184,16⟩ ⟨0,0⟩ 4) (.leaf ⟨1,7⟩ ⟨96,56⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨6,11⟩ ⟨192,24⟩ ⟨0,0⟩ 4) (.leaf ⟨1,7⟩ ⟨92,52⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨9,9⟩ ⟨176,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨1,7⟩ ⟨104,56⟩ ⟨0,0⟩ 4)))
private theorem c_29 : checkTwoVarTree true (573440) (770048) (16384) (16384) (32768) (950272) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (557056) (770048) (32768) (16384) (32768) (950272) (32768) (32768) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨8,11⟩ ⟨176,0⟩ ⟨0,0⟩ 5) (.leaf ⟨8,11⟩ ⟨164,-4⟩ ⟨0,0⟩ 5)) .skip) (.splitY3 (.leaf ⟨8,11⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨186,24⟩ ⟨0,0⟩ 3)) (.leaf ⟨6,11⟩ ⟨200,24⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨6,11⟩ ⟨188,16⟩ ⟨0,0⟩ 3)))))
private theorem c_31 : checkTwoVarTree true (540672) (770048) (16384) (16384) (98304) (950272) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.leaf ⟨9,11⟩ ⟨160,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨6,11⟩ ⟨184,24⟩ ⟨0,0⟩ 4) (.leaf ⟨1,7⟩ ⟨84,48⟩ ⟨2,0⟩ 3)) (.splitX2 (.leaf ⟨6,11⟩ ⟨172,24⟩ ⟨0,0⟩ 5) (.leaf ⟨1,7⟩ ⟨80,50⟩ ⟨2,0⟩ 3))))
private theorem c_32 : checkTwoVarTree true (573440) (761856) (16384) (8192) (98304) (950272) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.leaf ⟨9,11⟩ ⟨160,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,7⟩ ⟨92,48⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,7⟩ ⟨88,48⟩ ⟨2,0⟩ 3) (.leaf ⟨1,7⟩ ⟨84,48⟩ ⟨0,0⟩ 2))))
private theorem c_33 : checkTwoVarTree true (573440) (778240) (16384) (8192) (98304) (950272) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (573440) (770048) (16384) (16384) (98304) (950272) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_31 t_34
private theorem c_35 : checkTwoVarTree true (557056) (770048) (32768) (16384) (98304) (950272) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .splitX3 t_30 t_35
private theorem c_36 : checkTwoVarTree true (557056) (770048) (32768) (16384) (65536) (950272) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_30 c_35
private def t_37 : TwoVarTree := .splitY2 t_27 t_36
private theorem c_37 : checkTwoVarTree true (557056) (753664) (32768) (32768) (65536) (950272) (65536) (32768) t_37 = true := combine_splitY2 (by decide) c_27 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,11⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨3,5⟩ ⟨68,0⟩ ⟨0,0⟩ 7) (.leaf ⟨7,10⟩ ⟨156,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨3,5⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨9,11⟩ ⟨176,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨9,11⟩ ⟨152,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,11⟩ ⟨184,-16⟩ ⟨0,0⟩ 5)))
private theorem c_38 : checkTwoVarTree true (606208) (737280) (16384) (16384) (32768) (950272) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.leaf ⟨10,9⟩ ⟨160,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨3,14⟩ ⟨148,72⟩ ⟨0,0⟩ 2))
private theorem c_39 : checkTwoVarTree true (638976) (737280) (16384) (16384) (32768) (950272) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (622592) (737280) (32768) (16384) (32768) (950272) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,11⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨3,5⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨9,9⟩ ⟨160,-12⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨9,11⟩ ⟨160,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨9,11⟩ ⟨140,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨9,11⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.leaf ⟨9,11⟩ ⟨172,0⟩ ⟨0,0⟩ 4))))
private theorem c_41 : checkTwoVarTree true (606208) (737280) (16384) (16384) (98304) (950272) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨160,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨10,11⟩ ⟨160,-4⟩ ⟨0,0⟩ 2))
private theorem c_42 : checkTwoVarTree true (638976) (737280) (16384) (16384) (98304) (950272) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (622592) (737280) (32768) (16384) (98304) (950272) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX3 t_40 t_43
private theorem c_44 : checkTwoVarTree true (622592) (737280) (32768) (16384) (65536) (950272) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_40 c_43
private def t_45 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨9,11⟩ ⟨184,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨1,7⟩ ⟨84,48⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,7⟩ ⟨184,-48⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨9,11⟩ ⟨176,0⟩ ⟨0,0⟩ 4) (.leaf ⟨9,11⟩ ⟨176,-8⟩ ⟨0,0⟩ 2)) (.leaf ⟨10,11⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))
private theorem c_45 : checkTwoVarTree true (622592) (770048) (32768) (16384) (65536) (950272) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (622592) (753664) (32768) (32768) (65536) (950272) (65536) (32768) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX2 t_37 t_46
private theorem c_47 : checkTwoVarTree true (589824) (753664) (65536) (32768) (65536) (950272) (65536) (32768) t_47 = true := combine_splitX2 (by decide) c_37 c_46
private def t_48 : TwoVarTree := .splitY2 t_14 t_47
private theorem c_48 : checkTwoVarTree true (589824) (720896) (65536) (65536) (65536) (950272) (65536) (32768) t_48 = true := combine_splitY2 (by decide) c_14 c_47
private def t_49 : TwoVarTree := .skip
private theorem c_49 : checkTwoVarTree true (589824) (688128) (65536) (32768) (32768) (1015808) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,2⟩ ⟨57,-5⟩ ⟨0,0⟩ 3)))))) .skip) .skip)
private theorem c_50 : checkTwoVarTree true (557056) (753664) (32768) (32768) (32768) (1015808) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨3,10⟩ ⟨140,56⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨3,10⟩ ⟨140,56⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨156,-56⟩ ⟨1,-3⟩ 6) (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,10⟩ ⟨176,48⟩ ⟨0,0⟩ 5)) .skip)))
private theorem c_51 : checkTwoVarTree true (622592) (737280) (32768) (16384) (32768) (1015808) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨3,10⟩ ⟨176,60⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨5,10⟩ ⟨176,60⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨7,7⟩ ⟨200,-24⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,7⟩ ⟨104,64⟩ ⟨2,0⟩ 4) (.leaf ⟨1,7⟩ ⟨104,56⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_52 : checkTwoVarTree true (606208) (770048) (16384) (16384) (32768) (1015808) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨9,9⟩ ⟨200,-24⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))))
private theorem c_53 : checkTwoVarTree true (638976) (770048) (16384) (16384) (32768) (1015808) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (622592) (770048) (32768) (16384) (32768) (1015808) (32768) (32768) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY2 t_51 t_54
private theorem c_55 : checkTwoVarTree true (622592) (753664) (32768) (32768) (32768) (1015808) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_51 c_54
private def t_56 : TwoVarTree := .splitX2 t_50 t_55
private theorem c_56 : checkTwoVarTree true (589824) (753664) (65536) (32768) (32768) (1015808) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_50 c_55
private def t_57 : TwoVarTree := .splitY2 t_49 t_56
private theorem c_57 : checkTwoVarTree true (589824) (720896) (65536) (65536) (32768) (1015808) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_49 c_56
private def t_58 : TwoVarTree := .skip
private theorem c_58 : checkTwoVarTree true (589824) (688128) (65536) (32768) (98304) (1015808) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .skip
private theorem c_59 : checkTwoVarTree true (557056) (753664) (32768) (32768) (98304) (1015808) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨3,10⟩ ⟨140,56⟩ ⟨0,0⟩ 3)) .skip) (.splitX3 (.leaf ⟨5,12⟩ ⟨176,60⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨3,10⟩ ⟨140,56⟩ ⟨0,0⟩ 3) (.leaf ⟨5,12⟩ ⟨172,44⟩ ⟨0,0⟩ 2))))) .skip)
private theorem c_60 : checkTwoVarTree true (622592) (737280) (32768) (16384) (98304) (1015808) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨5,10⟩ ⟨176,60⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨5,10⟩ ⟨176,60⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,7⟩ ⟨104,56⟩ ⟨2,0⟩ 4) (.leaf ⟨1,7⟩ ⟨92,56⟩ ⟨4,0⟩ 3)) (.splitX2 (.leaf ⟨1,7⟩ ⟨96,56⟩ ⟨2,0⟩ 4) (.leaf ⟨1,7⟩ ⟨92,56⟩ ⟨4,0⟩ 3))) .skip))
private theorem c_61 : checkTwoVarTree true (606208) (770048) (16384) (16384) (98304) (1015808) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,12⟩ ⟨176,60⟩ ⟨0,0⟩ 6) .skip) (.splitY3 (.leaf ⟨11,7⟩ ⟨192,-48⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨120,-32⟩ ⟨3,-3⟩ 4)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨192,-16⟩ ⟨7,-5⟩ 4)))))
private theorem c_62 : checkTwoVarTree true (638976) (770048) (16384) (16384) (98304) (1015808) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (622592) (770048) (32768) (16384) (98304) (1015808) (32768) (32768) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY2 t_60 t_63
private theorem c_64 : checkTwoVarTree true (622592) (753664) (32768) (32768) (98304) (1015808) (32768) (32768) t_64 = true := combine_splitY2 (by decide) c_60 c_63
private def t_65 : TwoVarTree := .splitX2 t_59 t_64
private theorem c_65 : checkTwoVarTree true (589824) (753664) (65536) (32768) (98304) (1015808) (32768) (32768) t_65 = true := combine_splitX2 (by decide) c_59 c_64
private def t_66 : TwoVarTree := .splitY2 t_58 t_65
private theorem c_66 : checkTwoVarTree true (589824) (720896) (65536) (65536) (98304) (1015808) (32768) (32768) t_66 = true := combine_splitY2 (by decide) c_58 c_65
private def t_67 : TwoVarTree := .splitX3 t_57 t_66
private theorem c_67 : checkTwoVarTree true (589824) (720896) (65536) (65536) (65536) (1015808) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_57 c_66
private def t_68 : TwoVarTree := .splitY3 t_48 t_67
private theorem c_68 : checkTwoVarTree true (589824) (720896) (65536) (65536) (65536) (983040) (65536) (65536) t_68 = true := combine_splitY3 (by decide) c_48 c_67
private def t_69 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,5⟩ ⟨51,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,5⟩ ⟨64,-4⟩ ⟨1,-2⟩ 4) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨13,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨5,5⟩ ⟨53,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,5⟩ ⟨72,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,5⟩ ⟨67,-2⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨1,1⟩ ⟨12,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,5⟩ ⟨62,0⟩ ⟨0,0⟩ 2)))
private theorem c_69 : checkTwoVarTree true (688128) (671744) (32768) (16384) (32768) (950272) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,5⟩ ⟨48,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨63,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨61,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨1,1⟩ ⟨10,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,5⟩ ⟨66,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))) (.splitY2 (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,5⟩ ⟨58,0⟩ ⟨0,0⟩ 2)))
private theorem c_70 : checkTwoVarTree true (688128) (671744) (32768) (16384) (98304) (950272) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (688128) (671744) (32768) (16384) (65536) (950272) (65536) (32768) t_71 = true := combine_splitX3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨80,44⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨72,32⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨2,7⟩ ⟨80,40⟩ ⟨0,0⟩ 3) (.leaf ⟨2,7⟩ ⟨80,48⟩ ⟨0,0⟩ 3)) .skip))) (.splitY3 (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨70,40⟩ ⟨2,0⟩ 3)) .skip) (.splitX3 (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨72,40⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨68,40⟩ ⟨2,0⟩ 2))))) .skip))
private theorem c_72 : checkTwoVarTree true (688128) (671744) (32768) (16384) (65536) (1015808) (65536) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (688128) (671744) (32768) (16384) (65536) (983040) (65536) (65536) t_73 = true := combine_splitY3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨14,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,5⟩ ⟨72,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,10⟩ ⟨140,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,5⟩ ⟨52,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,5⟩ ⟨68,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,5⟩ ⟨68,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨12,0⟩ ⟨0,0⟩ 3)))
private theorem c_74 : checkTwoVarTree true (688128) (704512) (32768) (16384) (65536) (950272) (65536) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨88,48⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨80,40⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨2,7⟩ ⟨92,48⟩ ⟨0,0⟩ 5) (.leaf ⟨2,7⟩ ⟨88,48⟩ ⟨0,0⟩ 5)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨2,7⟩ ⟨80,40⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨2,7⟩ ⟨80,40⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨2,5⟩ ⟨104,36⟩ ⟨0,0⟩ 7) (.splitX2 .skip (.leaf ⟨2,5⟩ ⟨96,32⟩ ⟨0,0⟩ 2))))))
private theorem c_75 : checkTwoVarTree true (688128) (704512) (32768) (16384) (32768) (1015808) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨3,14⟩ ⟨156,84⟩ ⟨4,0⟩ 3)) (.leaf ⟨2,7⟩ ⟨80,40⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨76,40⟩ ⟨2,0⟩ 3))) .skip)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨2,7⟩ ⟨76,44⟩ ⟨0,0⟩ 2) (.leaf ⟨2,7⟩ ⟨72,40⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨2,7⟩ ⟨80,48⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨96,48⟩ ⟨0,0⟩ 2)) .skip))))
private theorem c_76 : checkTwoVarTree true (688128) (704512) (32768) (16384) (98304) (1015808) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX3 t_75 t_76
private theorem c_77 : checkTwoVarTree true (688128) (704512) (32768) (16384) (65536) (1015808) (65536) (32768) t_77 = true := combine_splitX3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitY3 t_74 t_77
private theorem c_78 : checkTwoVarTree true (688128) (704512) (32768) (16384) (65536) (983040) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_74 c_77
private def t_79 : TwoVarTree := .splitY2 t_73 t_78
private theorem c_79 : checkTwoVarTree true (688128) (688128) (32768) (32768) (65536) (983040) (65536) (65536) t_79 = true := combine_splitY2 (by decide) c_73 c_78
private def t_80 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨11,10⟩ ⟨120,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨108,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨11,10⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨100,0⟩ ⟨0,0⟩ 1)))
private theorem c_80 : checkTwoVarTree true (753664) (671744) (32768) (16384) (65536) (950272) (65536) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,10⟩ ⟨132,48⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨2,7⟩ ⟨76,44⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨5,6⟩ ⟨176,16⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,8⟩ ⟨176,32⟩ ⟨0,0⟩ 5)))) (.splitY2 (.splitY3 (.leaf ⟨11,8⟩ ⟨144,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨160,24⟩ ⟨0,0⟩ 7)) (.leaf ⟨5,8⟩ ⟨176,40⟩ ⟨0,0⟩ 3)))
private theorem c_81 : checkTwoVarTree true (753664) (671744) (32768) (16384) (32768) (1015808) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨5,8⟩ ⟨96,20⟩ ⟨0,0⟩ 2) (.leaf ⟨5,14⟩ ⟨136,64⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨2,7⟩ ⟨68,40⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨5,6⟩ ⟨176,32⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨7,8⟩ ⟨162,32⟩ ⟨0,0⟩ 2)))))
private theorem c_82 : checkTwoVarTree true (737280) (671744) (16384) (16384) (98304) (1015808) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,10⟩ ⟨152,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,6⟩ ⟨160,32⟩ ⟨0,0⟩ 3) (.leaf ⟨5,6⟩ ⟨160,32⟩ ⟨0,0⟩ 2))) (.leaf ⟨5,6⟩ ⟨160,32⟩ ⟨0,0⟩ 3))
private theorem c_83 : checkTwoVarTree true (770048) (671744) (16384) (16384) (98304) (1015808) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (753664) (671744) (32768) (16384) (98304) (1015808) (32768) (32768) t_84 = true := combine_splitX2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitX3 t_81 t_84
private theorem c_85 : checkTwoVarTree true (753664) (671744) (32768) (16384) (65536) (1015808) (65536) (32768) t_85 = true := combine_splitX3 (by decide) c_81 c_84
private def t_86 : TwoVarTree := .splitY3 t_80 t_85
private theorem c_86 : checkTwoVarTree true (753664) (671744) (32768) (16384) (65536) (983040) (65536) (65536) t_86 = true := combine_splitY3 (by decide) c_80 c_85
private def t_87 : TwoVarTree := (.splitX3 (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨11,10⟩ ⟨120,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 1)))
private theorem c_87 : checkTwoVarTree true (753664) (704512) (32768) (16384) (65536) (950272) (65536) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,6⟩ ⟨152,24⟩ ⟨0,0⟩ 2) (.leaf ⟨5,8⟩ ⟨176,32⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,7⟩ ⟨96,48⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,6⟩ ⟨176,40⟩ ⟨0,0⟩ 3))
private theorem c_88 : checkTwoVarTree true (753664) (704512) (32768) (16384) (32768) (1015808) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,7⟩ ⟨72,44⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨7,10⟩ ⟨176,32⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨7,8⟩ ⟨160,32⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨2,7⟩ ⟨80,48⟩ ⟨0,0⟩ 2) (.leaf ⟨2,7⟩ ⟨88,48⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨5,6⟩ ⟨160,32⟩ ⟨0,0⟩ 2) (.leaf ⟨13,7⟩ ⟨184,-40⟩ ⟨0,0⟩ 2)))
private theorem c_89 : checkTwoVarTree true (753664) (704512) (32768) (16384) (98304) (1015808) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX3 t_88 t_89
private theorem c_90 : checkTwoVarTree true (753664) (704512) (32768) (16384) (65536) (1015808) (65536) (32768) t_90 = true := combine_splitX3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitY3 t_87 t_90
private theorem c_91 : checkTwoVarTree true (753664) (704512) (32768) (16384) (65536) (983040) (65536) (65536) t_91 = true := combine_splitY3 (by decide) c_87 c_90
private def t_92 : TwoVarTree := .splitY2 t_86 t_91
private theorem c_92 : checkTwoVarTree true (753664) (688128) (32768) (32768) (65536) (983040) (65536) (65536) t_92 = true := combine_splitY2 (by decide) c_86 c_91
private def t_93 : TwoVarTree := .splitX2 t_79 t_92
private theorem c_93 : checkTwoVarTree true (720896) (688128) (65536) (32768) (65536) (983040) (65536) (65536) t_93 = true := combine_splitX2 (by decide) c_79 c_92
private def t_94 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨10,11⟩ ⟨160,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,11⟩ ⟨144,-8⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨10,11⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,11⟩ ⟨144,0⟩ ⟨0,0⟩ 2)))
private theorem c_94 : checkTwoVarTree true (688128) (737280) (32768) (16384) (65536) (950272) (65536) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨5,-6⟩ 4))))) (.splitY2 (.splitY3 (.leaf ⟨2,7⟩ ⟨88,48⟩ ⟨0,0⟩ 2) (.leaf ⟨2,7⟩ ⟨112,56⟩ ⟨0,0⟩ 3)) (.leaf ⟨8,7⟩ ⟨200,-24⟩ ⟨0,0⟩ 3)))
private theorem c_95 : checkTwoVarTree true (688128) (737280) (32768) (16384) (32768) (1015808) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨5,10⟩ ⟨140,56⟩ ⟨0,0⟩ 3) (.leaf ⟨3,10⟩ ⟨132,56⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨5,12⟩ ⟨160,48⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨108,-20⟩ ⟨3,-3⟩ 5)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨88,-16⟩ ⟨3,-3⟩ 6)))))
private theorem c_96 : checkTwoVarTree true (671744) (737280) (16384) (16384) (98304) (1015808) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,7⟩ ⟨80,48⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨184,-32⟩ ⟨5,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨184,-40⟩ ⟨5,-6⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨96,-32⟩ ⟨3,-5⟩ 3)))) (.leaf ⟨10,9⟩ ⟨200,-24⟩ ⟨0,0⟩ 3))
private theorem c_97 : checkTwoVarTree true (704512) (737280) (16384) (16384) (98304) (1015808) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX2 t_96 t_97
private theorem c_98 : checkTwoVarTree true (688128) (737280) (32768) (16384) (98304) (1015808) (32768) (32768) t_98 = true := combine_splitX2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitX3 t_95 t_98
private theorem c_99 : checkTwoVarTree true (688128) (737280) (32768) (16384) (65536) (1015808) (65536) (32768) t_99 = true := combine_splitX3 (by decide) c_95 c_98
private def t_100 : TwoVarTree := .splitY3 t_94 t_99
private theorem c_100 : checkTwoVarTree true (688128) (737280) (32768) (16384) (65536) (983040) (65536) (65536) t_100 = true := combine_splitY3 (by decide) c_94 c_99
private def t_101 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨10,11⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨10,11⟩ ⟨160,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_101 : checkTwoVarTree true (688128) (770048) (32768) (16384) (65536) (950272) (65536) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,3⟩ ⟨176,-68⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨5,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨5,-6⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨130,-26⟩ ⟨3,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨116,-24⟩ ⟨3,-3⟩ 3)))) (.leaf ⟨7,3⟩ ⟨184,-68⟩ ⟨0,0⟩ 3)) (.leaf ⟨8,7⟩ ⟨200,-24⟩ ⟨0,0⟩ 3))
private theorem c_102 : checkTwoVarTree true (688128) (770048) (32768) (16384) (32768) (1015808) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,3⟩ ⟨176,-68⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,-28⟩ ⟨3,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨104,-24⟩ ⟨3,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,-24⟩ ⟨6,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨80,-16⟩ ⟨3,-3⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨184,-32⟩ ⟨7,-6⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨112,-56⟩ ⟨3,-7⟩ 7) (.leaf ⟨0,0⟩ ⟨160,-24⟩ ⟨7,-6⟩ 5))))
private theorem c_103 : checkTwoVarTree true (671744) (770048) (16384) (16384) (98304) (1015808) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨12,7⟩ ⟨184,-48⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨0,0⟩ ⟨96,-36⟩ ⟨3,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨88,-48⟩ ⟨3,-7⟩ 4))) (.leaf ⟨0,0⟩ ⟨104,-56⟩ ⟨3,-5⟩ 7))
private theorem c_104 : checkTwoVarTree true (704512) (770048) (16384) (16384) (98304) (1015808) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (688128) (770048) (32768) (16384) (98304) (1015808) (32768) (32768) t_105 = true := combine_splitX2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitX3 t_102 t_105
private theorem c_106 : checkTwoVarTree true (688128) (770048) (32768) (16384) (65536) (1015808) (65536) (32768) t_106 = true := combine_splitX3 (by decide) c_102 c_105
private def t_107 : TwoVarTree := .splitY3 t_101 t_106
private theorem c_107 : checkTwoVarTree true (688128) (770048) (32768) (16384) (65536) (983040) (65536) (65536) t_107 = true := combine_splitY3 (by decide) c_101 c_106
private def t_108 : TwoVarTree := .splitY2 t_100 t_107
private theorem c_108 : checkTwoVarTree true (688128) (753664) (32768) (32768) (65536) (983040) (65536) (65536) t_108 = true := combine_splitY2 (by decide) c_100 c_107
private def t_109 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,11⟩ ⟨160,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨8,3⟩ ⟨176,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨9,7⟩ ⟨200,-24⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨8,3⟩ ⟨176,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨11,7⟩ ⟨184,-40⟩ ⟨0,0⟩ 2))))
private theorem c_109 : checkTwoVarTree true (753664) (737280) (32768) (16384) (65536) (983040) (65536) (65536) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitY3 (.leaf ⟨11,11⟩ ⟨200,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨6,3⟩ ⟨176,-68⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨104,-56⟩ ⟨3,-5⟩ 6) .skip)))
private theorem c_110 : checkTwoVarTree true (753664) (770048) (32768) (16384) (65536) (983040) (65536) (65536) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (753664) (753664) (32768) (32768) (65536) (983040) (65536) (65536) t_111 = true := combine_splitY2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitX2 t_108 t_111
private theorem c_112 : checkTwoVarTree true (720896) (753664) (65536) (32768) (65536) (983040) (65536) (65536) t_112 = true := combine_splitX2 (by decide) c_108 c_111
private def t_113 : TwoVarTree := .splitY2 t_93 t_112
private theorem c_113 : checkTwoVarTree true (720896) (720896) (65536) (65536) (65536) (983040) (65536) (65536) t_113 = true := combine_splitY2 (by decide) c_93 c_112
private def t_114 : TwoVarTree := .splitX2 t_68 t_113
private theorem c_114 : checkTwoVarTree true (655360) (720896) (131072) (65536) (65536) (983040) (65536) (65536) t_114 = true := combine_splitX2 (by decide) c_68 c_113

def s3_tree_351 : TwoVarTree := t_114
theorem s3_cert_351 : checkTwoVarTree true (655360) (720896) (131072) (65536) (65536) (983040) (65536) (65536) s3_tree_351 = true := c_114

end DualSmale
