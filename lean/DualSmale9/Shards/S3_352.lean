import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨15,19⟩ ⟨160,12⟩ ⟨0,0⟩ 3))))) .skip) .skip))) .skip) .skip)
private theorem c_0 : checkTwoVarTree true (589824) (589824) (65536) (65536) (196608) (983040) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨11,11⟩ ⟨72,0⟩ ⟨0,0⟩ 2)) .skip)))) .skip)
private theorem c_1 : checkTwoVarTree true (688128) (557056) (32768) (32768) (163840) (950272) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨23,20⟩ ⟨120,0⟩ ⟨0,0⟩ 2)) .skip) .skip) (.splitY3 (.splitX3 (.leaf ⟨23,17⟩ ⟨112,-16⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨23,21⟩ ⟨124,0⟩ ⟨0,0⟩ 2))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨12,9⟩ ⟨55,-4⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨24,23⟩ ⟨120,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨11,8⟩ ⟨92,0⟩ ⟨0,0⟩ 2)) .skip))))
private theorem c_2 : checkTwoVarTree true (753664) (540672) (32768) (16384) (163840) (950272) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨23,25⟩ ⟨140,8⟩ ⟨0,0⟩ 2) (.leaf ⟨23,23⟩ ⟨132,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨23,22⟩ ⟨142,0⟩ ⟨0,0⟩ 3) .skip))
private theorem c_3 : checkTwoVarTree true (737280) (573440) (16384) (16384) (163840) (950272) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,7⟩ ⟨42,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨11,8⟩ ⟨84,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨11,8⟩ ⟨84,-4⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,10⟩ ⟨84,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨12,11⟩ ⟨66,1⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,10⟩ ⟨90,2⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨11,10⟩ ⟨94,2⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨84,0⟩ ⟨0,0⟩ 1)))))
private theorem c_4 : checkTwoVarTree true (770048) (573440) (16384) (16384) (163840) (950272) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (753664) (573440) (32768) (16384) (163840) (950272) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (753664) (557056) (32768) (32768) (163840) (950272) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitX2 t_1 t_6
private theorem c_7 : checkTwoVarTree true (720896) (557056) (65536) (32768) (163840) (950272) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree true (688128) (557056) (32768) (32768) (229376) (950272) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨6,5⟩ ⟨29,0⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨12,10⟩ ⟨57,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨8,7⟩ ⟨40,0⟩ ⟨0,0⟩ 2) (.leaf ⟨24,17⟩ ⟨116,-8⟩ ⟨0,0⟩ 5)))) .skip)
private theorem c_9 : checkTwoVarTree true (753664) (540672) (32768) (16384) (229376) (950272) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨23,17⟩ ⟨116,-16⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨23,15⟩ ⟨118,-16⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨23,22⟩ ⟨140,0⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨27,22⟩ ⟨140,0⟩ ⟨12,-10⟩ 4))) .skip))
private theorem c_10 : checkTwoVarTree true (737280) (573440) (16384) (16384) (229376) (950272) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨24,17⟩ ⟨124,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨11,10⟩ ⟨86,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitY3 (.leaf ⟨12,11⟩ ⟨68,1⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨11,10⟩ ⟨86,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,10⟩ ⟨88,0⟩ ⟨0,0⟩ 2)))))
private theorem c_11 : checkTwoVarTree true (770048) (573440) (16384) (16384) (229376) (950272) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (753664) (573440) (32768) (16384) (229376) (950272) (32768) (32768) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (753664) (557056) (32768) (32768) (229376) (950272) (32768) (32768) t_13 = true := combine_splitY2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitX2 t_8 t_13
private theorem c_14 : checkTwoVarTree true (720896) (557056) (65536) (32768) (229376) (950272) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitX3 t_7 t_14
private theorem c_15 : checkTwoVarTree true (720896) (557056) (65536) (32768) (196608) (950272) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_7 c_14
private def t_16 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨10,11⟩ ⟨82,2⟩ ⟨0,0⟩ 2)) .skip)) .skip) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨11,9⟩ ⟨71,-6⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨67,-7⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨10,9⟩ ⟨72,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,9⟩ ⟨72,0⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_16 : checkTwoVarTree true (688128) (606208) (32768) (16384) (163840) (950272) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨10,11⟩ ⟨90,0⟩ ⟨0,0⟩ 3) (.leaf ⟨10,9⟩ ⟨80,-2⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨10,9⟩ ⟨80,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨10,9⟩ ⟨86,-2⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨10,9⟩ ⟨88,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,9⟩ ⟨84,0⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_17 : checkTwoVarTree true (671744) (638976) (16384) (16384) (163840) (950272) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨10,9⟩ ⟨76,-2⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨108,-4⟩ ⟨0,0⟩ 2)) .skip)) (.splitY3 (.leaf ⟨10,9⟩ ⟨80,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨10,9⟩ ⟨108,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,11⟩ ⟨116,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨108,-6⟩ ⟨0,0⟩ 2)))))
private theorem c_18 : checkTwoVarTree true (704512) (638976) (16384) (16384) (163840) (950272) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (688128) (638976) (32768) (16384) (163840) (950272) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY2 t_16 t_19
private theorem c_20 : checkTwoVarTree true (688128) (622592) (32768) (32768) (163840) (950272) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_16 c_19
private def t_21 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨67,-8⟩ ⟨0,0⟩ 2)) .skip) (.splitX3 (.splitX2 (.leaf ⟨10,11⟩ ⟨76,2⟩ ⟨0,0⟩ 2) (.leaf ⟨11,11⟩ ⟨78,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,11⟩ ⟨78,0⟩ ⟨0,0⟩ 2)))))
private theorem c_21 : checkTwoVarTree true (688128) (606208) (32768) (16384) (229376) (933888) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨10,9⟩ ⟨80,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX3 (.splitX2 (.leaf ⟨10,9⟩ ⟨88,0⟩ ⟨0,0⟩ 3) (.leaf ⟨10,9⟩ ⟨84,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨10,9⟩ ⟨84,0⟩ ⟨0,0⟩ 2))))
private theorem c_22 : checkTwoVarTree true (671744) (638976) (16384) (16384) (229376) (933888) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨10,11⟩ ⟨76,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨10,9⟩ ⟨76,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,11⟩ ⟨82,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨10,11⟩ ⟨80,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨80,0⟩ ⟨0,0⟩ 2)))
private theorem c_23 : checkTwoVarTree true (704512) (638976) (16384) (16384) (229376) (933888) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (688128) (638976) (32768) (16384) (229376) (933888) (32768) (16384) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (688128) (622592) (32768) (32768) (229376) (933888) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨108,-4⟩ ⟨0,0⟩ 2))))) .skip)
private theorem c_26 : checkTwoVarTree true (688128) (622592) (32768) (32768) (229376) (966656) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (688128) (622592) (32768) (32768) (229376) (950272) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX3 t_20 t_27
private theorem c_28 : checkTwoVarTree true (688128) (622592) (32768) (32768) (196608) (950272) (65536) (32768) t_28 = true := combine_splitX3 (by decide) c_20 c_27
private def t_29 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨23,18⟩ ⟨132,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨11,11⟩ ⟨98,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,11⟩ ⟨98,2⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨11,9⟩ ⟨70,-4⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,11⟩ ⟨104,2⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨11,11⟩ ⟨104,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,11⟩ ⟨100,2⟩ ⟨0,0⟩ 2)))))
private theorem c_29 : checkTwoVarTree true (737280) (606208) (16384) (16384) (163840) (950272) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨12,11⟩ ⟨68,0⟩ ⟨0,0⟩ 1) (.leaf ⟨11,9⟩ ⟨90,-2⟩ ⟨0,0⟩ 4)) (.leaf ⟨11,9⟩ ⟨88,0⟩ ⟨0,0⟩ 4))
private theorem c_30 : checkTwoVarTree true (770048) (606208) (16384) (16384) (163840) (950272) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (753664) (606208) (32768) (16384) (163840) (950272) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨23,22⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨23,20⟩ ⟨144,0⟩ ⟨0,0⟩ 5)) .skip) (.splitY3 (.leaf ⟨11,9⟩ ⟨70,-4⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨11,11⟩ ⟨98,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,11⟩ ⟨98,0⟩ ⟨0,0⟩ 3)))))
private theorem c_32 : checkTwoVarTree true (737280) (606208) (16384) (16384) (229376) (950272) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨12,9⟩ ⟨67,-2⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨11,9⟩ ⟨94,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,9⟩ ⟨88,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨11,9⟩ ⟨66,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,9⟩ ⟨92,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_33 : checkTwoVarTree true (770048) (606208) (16384) (16384) (229376) (950272) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (753664) (606208) (32768) (16384) (229376) (950272) (32768) (32768) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX3 t_31 t_34
private theorem c_35 : checkTwoVarTree true (753664) (606208) (32768) (16384) (196608) (950272) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_31 c_34
private def t_36 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨11,11⟩ ⟨76,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,9⟩ ⟨104,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,11⟩ ⟨104,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨11,9⟩ ⟨90,0⟩ ⟨0,0⟩ 6))
private theorem c_36 : checkTwoVarTree true (753664) (638976) (32768) (16384) (163840) (950272) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,9⟩ ⟨76,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨11,9⟩ ⟨102,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨11,11⟩ ⟨100,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,11⟩ ⟨100,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨11,11⟩ ⟨80,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,11⟩ ⟨104,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨11,13⟩ ⟨116,8⟩ ⟨0,0⟩ 2) (.leaf ⟨11,11⟩ ⟨102,0⟩ ⟨0,0⟩ 2)))))
private theorem c_37 : checkTwoVarTree true (737280) (638976) (16384) (16384) (229376) (950272) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,9⟩ ⟨68,0⟩ ⟨0,0⟩ 1) (.leaf ⟨11,9⟩ ⟨96,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨11,9⟩ ⟨92,0⟩ ⟨0,0⟩ 3))
private theorem c_38 : checkTwoVarTree true (770048) (638976) (16384) (16384) (229376) (950272) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (753664) (638976) (32768) (16384) (229376) (950272) (32768) (32768) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX3 t_36 t_39
private theorem c_40 : checkTwoVarTree true (753664) (638976) (32768) (16384) (196608) (950272) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitY2 t_35 t_40
private theorem c_41 : checkTwoVarTree true (753664) (622592) (32768) (32768) (196608) (950272) (65536) (32768) t_41 = true := combine_splitY2 (by decide) c_35 c_40
private def t_42 : TwoVarTree := .splitX2 t_28 t_41
private theorem c_42 : checkTwoVarTree true (720896) (622592) (65536) (32768) (196608) (950272) (65536) (32768) t_42 = true := combine_splitX2 (by decide) c_28 c_41
private def t_43 : TwoVarTree := .splitY2 t_15 t_42
private theorem c_43 : checkTwoVarTree true (720896) (589824) (65536) (65536) (196608) (950272) (65536) (32768) t_43 = true := combine_splitY2 (by decide) c_15 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (720896) (557056) (65536) (32768) (163840) (1015808) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .skip
private theorem c_45 : checkTwoVarTree true (688128) (622592) (32768) (32768) (163840) (1015808) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) .skip) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨136,0⟩ ⟨0,0⟩ 2))) .skip)))
private theorem c_46 : checkTwoVarTree true (753664) (606208) (32768) (16384) (163840) (1015808) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨136,-14⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨136,-8⟩ ⟨0,0⟩ 3))) .skip)) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨11,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,9⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨11,9⟩ ⟨140,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,9⟩ ⟨132,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨11,9⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,9⟩ ⟨136,0⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_47 : checkTwoVarTree true (753664) (638976) (32768) (16384) (163840) (1015808) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (753664) (622592) (32768) (32768) (163840) (1015808) (32768) (32768) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX2 t_45 t_48
private theorem c_49 : checkTwoVarTree true (720896) (622592) (65536) (32768) (163840) (1015808) (32768) (32768) t_49 = true := combine_splitX2 (by decide) c_45 c_48
private def t_50 : TwoVarTree := .splitY2 t_44 t_49
private theorem c_50 : checkTwoVarTree true (720896) (589824) (65536) (65536) (163840) (1015808) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_44 c_49
private def t_51 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨132,0⟩ ⟨0,0⟩ 7)))) .skip) .skip) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨11,9⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨11,9⟩ ⟨136,0⟩ ⟨0,0⟩ 4) (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) .skip))))))
private theorem c_51 : checkTwoVarTree true (720896) (589824) (65536) (65536) (229376) (1015808) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (720896) (589824) (65536) (65536) (196608) (1015808) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY3 t_43 t_52
private theorem c_53 : checkTwoVarTree true (720896) (589824) (65536) (65536) (196608) (983040) (65536) (65536) t_53 = true := combine_splitY3 (by decide) c_43 c_52
private def t_54 : TwoVarTree := .splitX2 t_0 t_53
private theorem c_54 : checkTwoVarTree true (655360) (589824) (131072) (65536) (196608) (983040) (65536) (65536) t_54 = true := combine_splitX2 (by decide) c_0 c_53

def s3_tree_352 : TwoVarTree := t_54
theorem s3_cert_352 : checkTwoVarTree true (655360) (589824) (131072) (65536) (196608) (983040) (65536) (65536) s3_tree_352 = true := c_54

end DualSmale
