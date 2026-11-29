import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,5⟩ ⟨55,8⟩ ⟨0,0⟩ 3)))))) .skip) .skip)
private theorem c_0 : checkTwoVarTree true (557056) (688128) (32768) (32768) (163840) (950272) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨45,7⟩ ⟨0,0⟩ 5)) .skip)) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨7,9⟩ ⟨84,8⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨10,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨48,-2⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨9,10⟩ ⟨100,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨9,10⟩ ⟨100,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,5⟩ ⟨51,0⟩ ⟨0,0⟩ 2))))) .skip)
private theorem c_1 : checkTwoVarTree true (622592) (671744) (32768) (16384) (163840) (950272) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨7,10⟩ ⟨106,12⟩ ⟨0,0⟩ 3)) (.leaf ⟨9,10⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨9,10⟩ ⟨108,-4⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨9,10⟩ ⟨120,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨9,10⟩ ⟨120,0⟩ ⟨0,0⟩ 3) (.leaf ⟨9,10⟩ ⟨112,-2⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_2 : checkTwoVarTree true (606208) (704512) (16384) (16384) (163840) (950272) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨9,10⟩ ⟨102,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,10⟩ ⟨100,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨69,0⟩ ⟨0,0⟩ 3)) .skip)) (.splitY3 (.leaf ⟨5,5⟩ ⟨56,-4⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨9,10⟩ ⟨138,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,5⟩ ⟨72,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨69,0⟩ ⟨0,0⟩ 2)))))
private theorem c_3 : checkTwoVarTree true (638976) (704512) (16384) (16384) (163840) (950272) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (622592) (704512) (32768) (16384) (163840) (950272) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (622592) (688128) (32768) (32768) (163840) (950272) (32768) (32768) t_5 = true := combine_splitY2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitX2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (589824) (688128) (65536) (32768) (163840) (950272) (32768) (32768) t_6 = true := combine_splitX2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨3,5⟩ ⟨66,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,5⟩ ⟨64,4⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,5⟩ ⟨63,8⟩ ⟨0,0⟩ 3)))))
private theorem c_7 : checkTwoVarTree true (540672) (737280) (16384) (16384) (163840) (933888) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨3,5⟩ ⟨60,8⟩ ⟨0,0⟩ 7) (.leaf ⟨9,11⟩ ⟨136,-4⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 .skip (.leaf ⟨3,5⟩ ⟨58,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨9,11⟩ ⟨136,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨9,11⟩ ⟨144,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨9,11⟩ ⟨144,0⟩ ⟨0,0⟩ 7)))
private theorem c_8 : checkTwoVarTree true (573440) (737280) (16384) (16384) (163840) (933888) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (557056) (737280) (32768) (16384) (163840) (933888) (32768) (16384) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (557056) (737280) (32768) (16384) (163840) (966656) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (557056) (737280) (32768) (16384) (163840) (950272) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨6,11⟩ ⟨152,16⟩ ⟨0,0⟩ 3) (.leaf ⟨8,11⟩ ⟨156,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨6,11⟩ ⟨144,16⟩ ⟨0,0⟩ 4) (.leaf ⟨8,11⟩ ⟨144,-16⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨8,11⟩ ⟨160,-8⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨8,15⟩ ⟨192,8⟩ ⟨16,-6⟩ 6) (.leaf ⟨8,11⟩ ⟨156,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 .skip (.leaf ⟨6,11⟩ ⟨180,16⟩ ⟨0,0⟩ 4)) .skip)))
private theorem c_12 : checkTwoVarTree true (540672) (770048) (16384) (16384) (163840) (950272) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.leaf ⟨9,11⟩ ⟨146,-14⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨6,11⟩ ⟨168,32⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,7⟩ ⟨80,48⟩ ⟨2,0⟩ 4)) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,7⟩ ⟨72,44⟩ ⟨4,0⟩ 3)))))
private theorem c_13 : checkTwoVarTree true (573440) (761856) (16384) (8192) (163840) (950272) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,7⟩ ⟨84,48⟩ ⟨4,0⟩ 4) (.leaf ⟨1,7⟩ ⟨80,48⟩ ⟨4,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨1,7⟩ ⟨80,44⟩ ⟨4,0⟩ 4) (.leaf ⟨1,7⟩ ⟨80,28⟩ ⟨7,-1⟩ 4)) (.leaf ⟨3,7⟩ ⟨86,18⟩ ⟨7,-1⟩ 5))))
private theorem c_14 : checkTwoVarTree true (573440) (778240) (16384) (8192) (163840) (950272) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (573440) (770048) (16384) (16384) (163840) (950272) (32768) (32768) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (557056) (770048) (32768) (16384) (163840) (950272) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := .splitY2 t_11 t_16
private theorem c_17 : checkTwoVarTree true (557056) (753664) (32768) (32768) (163840) (950272) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_11 c_16
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,11⟩ ⟨124,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨9,11⟩ ⟨156,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨9,11⟩ ⟨148,-8⟩ ⟨0,0⟩ 3))))
private theorem c_18 : checkTwoVarTree true (606208) (729088) (16384) (8192) (163840) (950272) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.leaf ⟨9,11⟩ ⟨132,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨9,11⟩ ⟨168,0⟩ ⟨0,0⟩ 3) (.leaf ⟨9,11⟩ ⟨160,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨9,11⟩ ⟨164,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨9,11⟩ ⟨156,0⟩ ⟨0,0⟩ 2))))
private theorem c_19 : checkTwoVarTree true (606208) (745472) (16384) (8192) (163840) (950272) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (606208) (737280) (16384) (16384) (163840) (950272) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨10,11⟩ ⟨122,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨10,11⟩ ⟨156,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨9,11⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨144,-8⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨160,0⟩ ⟨0,0⟩ 3)))
private theorem c_21 : checkTwoVarTree true (638976) (737280) (16384) (16384) (163840) (950272) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (622592) (737280) (32768) (16384) (163840) (950272) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,11⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨9,11⟩ ⟨168,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨9,15⟩ ⟨192,24⟩ ⟨13,-4⟩ 6) (.leaf ⟨9,11⟩ ⟨160,0⟩ ⟨13,-8⟩ 4)))) (.splitY3 (.leaf ⟨9,11⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨9,11⟩ ⟨160,0⟩ ⟨13,-8⟩ 6) (.leaf ⟨9,11⟩ ⟨160,0⟩ ⟨13,-7⟩ 4))))
private theorem c_23 : checkTwoVarTree true (606208) (770048) (16384) (16384) (163840) (950272) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.leaf ⟨10,11⟩ ⟨160,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_24 : checkTwoVarTree true (638976) (770048) (16384) (16384) (163840) (950272) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (622592) (770048) (32768) (16384) (163840) (950272) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (622592) (753664) (32768) (32768) (163840) (950272) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitX2 t_17 t_26
private theorem c_27 : checkTwoVarTree true (589824) (753664) (65536) (32768) (163840) (950272) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_17 c_26
private def t_28 : TwoVarTree := .splitY2 t_6 t_27
private theorem c_28 : checkTwoVarTree true (589824) (720896) (65536) (65536) (163840) (950272) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_6 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree true (557056) (688128) (32768) (32768) (229376) (950272) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨48,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX3 (.splitX2 (.leaf ⟨9,10⟩ ⟨98,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨10,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨10,0⟩ ⟨0,0⟩ 3)))))
private theorem c_30 : checkTwoVarTree true (622592) (671744) (32768) (16384) (229376) (933888) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨9,10⟩ ⟨108,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX3 (.splitX2 (.leaf ⟨9,10⟩ ⟨116,0⟩ ⟨0,0⟩ 3) (.leaf ⟨9,10⟩ ⟨110,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨9,10⟩ ⟨108,0⟩ ⟨0,0⟩ 3))))
private theorem c_31 : checkTwoVarTree true (606208) (704512) (16384) (16384) (229376) (933888) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨9,10⟩ ⟨102,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,5⟩ ⟨52,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨9,10⟩ ⟨100,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,5⟩ ⟨52,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨9,10⟩ ⟨102,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,10⟩ ⟨102,0⟩ ⟨0,0⟩ 3)))
private theorem c_32 : checkTwoVarTree true (638976) (704512) (16384) (16384) (229376) (933888) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (622592) (704512) (32768) (16384) (229376) (933888) (32768) (16384) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (622592) (688128) (32768) (32768) (229376) (933888) (32768) (16384) t_34 = true := combine_splitY2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨68,0⟩ ⟨0,0⟩ 3))))) .skip)
private theorem c_35 : checkTwoVarTree true (622592) (688128) (32768) (32768) (229376) (966656) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (622592) (688128) (32768) (32768) (229376) (950272) (32768) (32768) t_36 = true := combine_splitY3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX2 t_29 t_36
private theorem c_37 : checkTwoVarTree true (589824) (688128) (65536) (32768) (229376) (950272) (32768) (32768) t_37 = true := combine_splitX2 (by decide) c_29 c_36
private def t_38 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨9,11⟩ ⟨128,-8⟩ ⟨0,0⟩ 3)) .skip) (.splitX3 (.splitX2 (.leaf ⟨9,11⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.leaf ⟨9,11⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 .skip (.leaf ⟨9,11⟩ ⟨142,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨9,11⟩ ⟨134,0⟩ ⟨0,0⟩ 2)))))
private theorem c_38 : checkTwoVarTree true (557056) (737280) (32768) (16384) (229376) (933888) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨8,11⟩ ⟨156,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨8,11⟩ ⟨144,-4⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨8,11⟩ ⟨144,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨8,11⟩ ⟨160,0⟩ ⟨0,0⟩ 3) (.leaf ⟨8,11⟩ ⟨136,0⟩ ⟨14,-6⟩ 3)) (.splitX2 (.leaf ⟨8,11⟩ ⟨156,0⟩ ⟨0,0⟩ 3) (.leaf ⟨8,11⟩ ⟨128,0⟩ ⟨18,-6⟩ 6))))
private theorem c_39 : checkTwoVarTree true (540672) (770048) (16384) (16384) (229376) (933888) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨9,11⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨9,11⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,11⟩ ⟨122,0⟩ ⟨14,-6⟩ 3))) (.splitX3 (.leaf ⟨9,11⟩ ⟨144,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨9,11⟩ ⟨128,-4⟩ ⟨14,-6⟩ 3)))
private theorem c_40 : checkTwoVarTree true (573440) (770048) (16384) (16384) (229376) (933888) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (557056) (770048) (32768) (16384) (229376) (933888) (32768) (16384) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitY2 t_38 t_41
private theorem c_42 : checkTwoVarTree true (557056) (753664) (32768) (32768) (229376) (933888) (32768) (16384) t_42 = true := combine_splitY2 (by decide) c_38 c_41
private def t_43 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,7⟩ ⟨76,38⟩ ⟨7,1⟩ 6)) (.splitY2 (.leaf ⟨1,7⟩ ⟨72,22⟩ ⟨7,-1⟩ 4) (.leaf ⟨4,6⟩ ⟨80,0⟩ ⟨7,-3⟩ 3)))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨7,-3⟩ 3) .skip)))))))
private theorem c_43 : checkTwoVarTree true (557056) (753664) (32768) (32768) (229376) (966656) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (557056) (753664) (32768) (32768) (229376) (950272) (32768) (32768) t_44 = true := combine_splitY3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨9,11⟩ ⟨122,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨9,11⟩ ⟨124,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,11⟩ ⟨116,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨9,11⟩ ⟨126,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,11⟩ ⟨124,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,15⟩ ⟨168,12⟩ ⟨14,-7⟩ 4))) (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨4,6⟩ ⟨60,6⟩ ⟨9,-3⟩ 3) .skip))))))
private theorem c_45 : checkTwoVarTree true (606208) (737280) (16384) (16384) (229376) (950272) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.leaf ⟨9,11⟩ ⟨112,4⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨9,11⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨10,11⟩ ⟨144,0⟩ ⟨0,0⟩ 2))))
private theorem c_46 : checkTwoVarTree true (638976) (729088) (16384) (8192) (229376) (950272) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.leaf ⟨10,11⟩ ⟨124,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨132,0⟩ ⟨15,-8⟩ 5)) (.splitX2 (.leaf ⟨9,11⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_47 : checkTwoVarTree true (638976) (745472) (16384) (8192) (229376) (950272) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (638976) (737280) (16384) (16384) (229376) (950272) (32768) (32768) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX2 t_45 t_48
private theorem c_49 : checkTwoVarTree true (622592) (737280) (32768) (16384) (229376) (950272) (32768) (32768) t_49 = true := combine_splitX2 (by decide) c_45 c_48
private def t_50 : TwoVarTree := (.splitY3 (.leaf ⟨9,11⟩ ⟨132,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨9,15⟩ ⟨184,16⟩ ⟨14,-5⟩ 6) (.leaf ⟨9,11⟩ ⟨152,0⟩ ⟨14,-7⟩ 4)) (.leaf ⟨9,11⟩ ⟨144,0⟩ ⟨14,-7⟩ 5)) (.splitX2 (.splitY2 .skip (.leaf ⟨4,6⟩ ⟨72,0⟩ ⟨7,-3⟩ 4)) (.splitY2 (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨4,6⟩ ⟨68,4⟩ ⟨9,-3⟩ 4)))))
private theorem c_50 : checkTwoVarTree true (606208) (761856) (16384) (8192) (229376) (950272) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.leaf ⟨9,11⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨4,6⟩ ⟨76,8⟩ ⟨9,-3⟩ 4) (.leaf ⟨8,12⟩ ⟨144,8⟩ ⟨18,-7⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 4)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 5))))
private theorem c_51 : checkTwoVarTree true (606208) (778240) (16384) (8192) (229376) (950272) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (606208) (770048) (16384) (16384) (229376) (950272) (32768) (32768) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨9,12⟩ ⟨136,0⟩ ⟨14,-7⟩ 4) (.splitX2 (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,12⟩ ⟨144,0⟩ ⟨14,-7⟩ 2)))) (.splitY3 (.leaf ⟨10,11⟩ ⟨136,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-7⟩ 3))))
private theorem c_53 : checkTwoVarTree true (638976) (770048) (16384) (16384) (229376) (950272) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (622592) (770048) (32768) (16384) (229376) (950272) (32768) (32768) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY2 t_49 t_54
private theorem c_55 : checkTwoVarTree true (622592) (753664) (32768) (32768) (229376) (950272) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_49 c_54
private def t_56 : TwoVarTree := .splitX2 t_44 t_55
private theorem c_56 : checkTwoVarTree true (589824) (753664) (65536) (32768) (229376) (950272) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_44 c_55
private def t_57 : TwoVarTree := .splitY2 t_37 t_56
private theorem c_57 : checkTwoVarTree true (589824) (720896) (65536) (65536) (229376) (950272) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_37 c_56
private def t_58 : TwoVarTree := .splitX3 t_28 t_57
private theorem c_58 : checkTwoVarTree true (589824) (720896) (65536) (65536) (196608) (950272) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_28 c_57
private def t_59 : TwoVarTree := .skip
private theorem c_59 : checkTwoVarTree true (589824) (688128) (65536) (32768) (163840) (1015808) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .skip
private theorem c_60 : checkTwoVarTree true (557056) (753664) (32768) (32768) (163840) (1015808) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨5,12⟩ ⟨172,44⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))))) .skip)
private theorem c_61 : checkTwoVarTree true (622592) (737280) (32768) (16384) (163840) (1015808) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨8,10⟩ ⟨200,16⟩ ⟨8,-5⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨208,32⟩ ⟨8,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨8,-5⟩ 3))) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨168,-24⟩ ⟨8,-5⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨184,-24⟩ ⟨8,-5⟩ 4)))) .skip))
private theorem c_62 : checkTwoVarTree true (606208) (770048) (16384) (16384) (163840) (1015808) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,10⟩ ⟨164,56⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨184,-24⟩ ⟨7,-5⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,14⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-40⟩ ⟨5,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨168,-24⟩ ⟨8,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨152,-72⟩ ⟨8,-11⟩ 4))) .skip))
private theorem c_63 : checkTwoVarTree true (638976) (770048) (16384) (16384) (163840) (1015808) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (622592) (770048) (32768) (16384) (163840) (1015808) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitY2 t_61 t_64
private theorem c_65 : checkTwoVarTree true (622592) (753664) (32768) (32768) (163840) (1015808) (32768) (32768) t_65 = true := combine_splitY2 (by decide) c_61 c_64
private def t_66 : TwoVarTree := .splitX2 t_60 t_65
private theorem c_66 : checkTwoVarTree true (589824) (753664) (65536) (32768) (163840) (1015808) (32768) (32768) t_66 = true := combine_splitX2 (by decide) c_60 c_65
private def t_67 : TwoVarTree := .splitY2 t_59 t_66
private theorem c_67 : checkTwoVarTree true (589824) (720896) (65536) (65536) (163840) (1015808) (32768) (32768) t_67 = true := combine_splitY2 (by decide) c_59 c_66
private def t_68 : TwoVarTree := .skip
private theorem c_68 : checkTwoVarTree true (589824) (688128) (65536) (32768) (229376) (1015808) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .skip
private theorem c_69 : checkTwoVarTree true (557056) (753664) (32768) (32768) (229376) (1015808) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .skip
private theorem c_70 : checkTwoVarTree true (622592) (737280) (32768) (16384) (229376) (1015808) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-7⟩ 3) .skip))) .skip) .skip))
private theorem c_71 : checkTwoVarTree true (606208) (770048) (16384) (16384) (229376) (1015808) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨13,-7⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨2,-1⟩ 3) .skip)))) .skip)
private theorem c_72 : checkTwoVarTree true (638976) (761856) (16384) (8192) (229376) (1015808) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨146,16⟩ ⟨13,-5⟩ 5)) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨13,-7⟩ 8)) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨2,-1⟩ 7)))) .skip)
private theorem c_73 : checkTwoVarTree true (638976) (778240) (16384) (8192) (229376) (1015808) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (638976) (770048) (16384) (16384) (229376) (1015808) (32768) (32768) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX2 t_71 t_74
private theorem c_75 : checkTwoVarTree true (622592) (770048) (32768) (16384) (229376) (1015808) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_71 c_74
private def t_76 : TwoVarTree := .splitY2 t_70 t_75
private theorem c_76 : checkTwoVarTree true (622592) (753664) (32768) (32768) (229376) (1015808) (32768) (32768) t_76 = true := combine_splitY2 (by decide) c_70 c_75
private def t_77 : TwoVarTree := .splitX2 t_69 t_76
private theorem c_77 : checkTwoVarTree true (589824) (753664) (65536) (32768) (229376) (1015808) (32768) (32768) t_77 = true := combine_splitX2 (by decide) c_69 c_76
private def t_78 : TwoVarTree := .splitY2 t_68 t_77
private theorem c_78 : checkTwoVarTree true (589824) (720896) (65536) (65536) (229376) (1015808) (32768) (32768) t_78 = true := combine_splitY2 (by decide) c_68 c_77
private def t_79 : TwoVarTree := .splitX3 t_67 t_78
private theorem c_79 : checkTwoVarTree true (589824) (720896) (65536) (65536) (196608) (1015808) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_67 c_78
private def t_80 : TwoVarTree := .splitY3 t_58 t_79
private theorem c_80 : checkTwoVarTree true (589824) (720896) (65536) (65536) (196608) (983040) (65536) (65536) t_80 = true := combine_splitY3 (by decide) c_58 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,5⟩ ⟨46,-1⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨12,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitY3 (.leaf ⟨5,5⟩ ⟨48,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,5⟩ ⟨61,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨12,0⟩ ⟨0,0⟩ 2)))))
private theorem c_81 : checkTwoVarTree true (671744) (671744) (16384) (16384) (163840) (950272) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,5⟩ ⟨42,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,5⟩ ⟨56,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,5⟩ ⟨56,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨5,5⟩ ⟨44,0⟩ ⟨0,0⟩ 1) (.leaf ⟨5,5⟩ ⟨58,0⟩ ⟨0,0⟩ 3)))
private theorem c_82 : checkTwoVarTree true (704512) (671744) (16384) (16384) (163840) (950272) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (688128) (671744) (32768) (16384) (163840) (950272) (32768) (32768) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨5,5⟩ ⟨44,-2⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨5,5⟩ ⟨46,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,5⟩ ⟨44,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨5,5⟩ ⟨47,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,5⟩ ⟨45,-2⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨59,0⟩ ⟨0,0⟩ 2)) .skip)))
private theorem c_84 : checkTwoVarTree true (671744) (671744) (16384) (16384) (229376) (950272) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,5⟩ ⟨42,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨11,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨114,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,10⟩ ⟨108,-6⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨5,5⟩ ⟨43,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,1⟩ ⟨11,0⟩ ⟨0,0⟩ 8) (.splitX2 (.leaf ⟨5,5⟩ ⟨56,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨116,0⟩ ⟨0,0⟩ 2)))))
private theorem c_85 : checkTwoVarTree true (704512) (671744) (16384) (16384) (229376) (950272) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (688128) (671744) (32768) (16384) (229376) (950272) (32768) (32768) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitX3 t_83 t_86
private theorem c_87 : checkTwoVarTree true (688128) (671744) (32768) (16384) (196608) (950272) (65536) (32768) t_87 = true := combine_splitX3 (by decide) c_83 c_86
private def t_88 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,7⟩ ⟨62,40⟩ ⟨4,0⟩ 3)))) .skip))) .skip)
private theorem c_88 : checkTwoVarTree true (688128) (671744) (32768) (16384) (196608) (1015808) (65536) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (688128) (671744) (32768) (16384) (196608) (983040) (65536) (65536) t_89 = true := combine_splitY3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨10,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨5,5⟩ ⟨64,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨5,5⟩ ⟨62,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨5,5⟩ ⟨52,0⟩ ⟨0,0⟩ 1) (.leaf ⟨5,5⟩ ⟨68,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨5,5⟩ ⟨57,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨12,0⟩ ⟨0,0⟩ 2)))
private theorem c_90 : checkTwoVarTree true (688128) (704512) (32768) (16384) (163840) (950272) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨10,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨5,5⟩ ⟨63,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,5⟩ ⟨60,-2⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨12,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨5,5⟩ ⟨51,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,5⟩ ⟨61,0⟩ ⟨0,0⟩ 2)))))
private theorem c_91 : checkTwoVarTree true (671744) (704512) (16384) (16384) (229376) (950272) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨9,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,5⟩ ⟨56,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨5,5⟩ ⟨56,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨5,5⟩ ⟨58,0⟩ ⟨0,0⟩ 4))
private theorem c_92 : checkTwoVarTree true (704512) (704512) (16384) (16384) (229376) (950272) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (688128) (704512) (32768) (16384) (229376) (950272) (32768) (32768) t_93 = true := combine_splitX2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitX3 t_90 t_93
private theorem c_94 : checkTwoVarTree true (688128) (704512) (32768) (16384) (196608) (950272) (65536) (32768) t_94 = true := combine_splitX3 (by decide) c_90 c_93
private def t_95 : TwoVarTree := (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,7⟩ ⟨70,40⟩ ⟨4,0⟩ 3)))) .skip))
private theorem c_95 : checkTwoVarTree true (671744) (704512) (16384) (16384) (163840) (1015808) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,7⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨2,7⟩ ⟨66,40⟩ ⟨4,0⟩ 3)) (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨64,40⟩ ⟨4,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,7⟩ ⟨76,48⟩ ⟨4,0⟩ 3) (.leaf ⟨2,7⟩ ⟨80,48⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨2,7⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨2,7⟩ ⟨76,48⟩ ⟨6,0⟩ 3))) .skip))
private theorem c_96 : checkTwoVarTree true (704512) (704512) (16384) (16384) (163840) (1015808) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (688128) (704512) (32768) (16384) (163840) (1015808) (32768) (32768) t_97 = true := combine_splitX2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,5⟩ ⟨80,0⟩ ⟨6,-4⟩ 5))) .skip) .skip) (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,9⟩ ⟨78,48⟩ ⟨8,0⟩ 4)) (.leaf ⟨5,5⟩ ⟨70,0⟩ ⟨6,-4⟩ 6)) (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 5))) .skip)))
private theorem c_98 : checkTwoVarTree true (688128) (704512) (32768) (16384) (229376) (1015808) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX3 t_97 t_98
private theorem c_99 : checkTwoVarTree true (688128) (704512) (32768) (16384) (196608) (1015808) (65536) (32768) t_99 = true := combine_splitX3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY3 t_94 t_99
private theorem c_100 : checkTwoVarTree true (688128) (704512) (32768) (16384) (196608) (983040) (65536) (65536) t_100 = true := combine_splitY3 (by decide) c_94 c_99
private def t_101 : TwoVarTree := .splitY2 t_89 t_100
private theorem c_101 : checkTwoVarTree true (688128) (688128) (32768) (32768) (196608) (983040) (65536) (65536) t_101 = true := combine_splitY2 (by decide) c_89 c_100
private def t_102 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨11,10⟩ ⟨106,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨108,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,10⟩ ⟨96,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨11,10⟩ ⟨82,0⟩ ⟨0,0⟩ 1) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨11,10⟩ ⟨108,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨11,10⟩ ⟨96,0⟩ ⟨0,0⟩ 3)))
private theorem c_102 : checkTwoVarTree true (753664) (671744) (32768) (16384) (196608) (950272) (65536) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨11,8⟩ ⟨144,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨11,8⟩ ⟨136,-16⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨11,10⟩ ⟨144,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨144,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨11,10⟩ ⟨144,-12⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨144,-8⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_103 : checkTwoVarTree true (737280) (671744) (16384) (16384) (163840) (1015808) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,10⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨5,6⟩ ⟨144,32⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨5,6⟩ ⟨144,32⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨11,10⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,10⟩ ⟨144,48⟩ ⟨0,0⟩ 2)))
private theorem c_104 : checkTwoVarTree true (770048) (671744) (16384) (16384) (163840) (1015808) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (753664) (671744) (32768) (16384) (163840) (1015808) (32768) (32768) t_105 = true := combine_splitX2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨11,10⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) .skip) (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨11,8⟩ ⟨136,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨11,12⟩ ⟨144,10⟩ ⟨12,-9⟩ 4)) (.leaf ⟨11,12⟩ ⟨144,8⟩ ⟨12,-7⟩ 4)) (.splitX2 .skip (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_106 : checkTwoVarTree true (737280) (671744) (16384) (16384) (229376) (1015808) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨11,10⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨136,0⟩ ⟨0,0⟩ 6)) .skip) (.splitY3 (.splitX3 (.leaf ⟨11,10⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨10,9⟩ ⟨128,4⟩ ⟨12,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨12,-9⟩ 8))))
private theorem c_107 : checkTwoVarTree true (770048) (671744) (16384) (16384) (229376) (1015808) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX2 t_106 t_107
private theorem c_108 : checkTwoVarTree true (753664) (671744) (32768) (16384) (229376) (1015808) (32768) (32768) t_108 = true := combine_splitX2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitX3 t_105 t_108
private theorem c_109 : checkTwoVarTree true (753664) (671744) (32768) (16384) (196608) (1015808) (65536) (32768) t_109 = true := combine_splitX3 (by decide) c_105 c_108
private def t_110 : TwoVarTree := .splitY3 t_102 t_109
private theorem c_110 : checkTwoVarTree true (753664) (671744) (32768) (16384) (196608) (983040) (65536) (65536) t_110 = true := combine_splitY3 (by decide) c_102 c_109
private def t_111 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨11,10⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨11,10⟩ ⟨112,0⟩ ⟨0,0⟩ 4) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_111 : checkTwoVarTree true (753664) (704512) (32768) (16384) (196608) (950272) (65536) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨11,8⟩ ⟨144,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨80,-16⟩ ⟨3,-3⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨64,-12⟩ ⟨3,-3⟩ 3)))) (.splitY3 (.leaf ⟨2,9⟩ ⟨80,48⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨88,-48⟩ ⟨3,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨80,-34⟩ ⟨3,-5⟩ 2)) (.leaf ⟨10,7⟩ ⟨148,-16⟩ ⟨10,-9⟩ 4)))) (.leaf ⟨5,7⟩ ⟨144,40⟩ ⟨0,0⟩ 4))
private theorem c_112 : checkTwoVarTree true (753664) (704512) (32768) (16384) (163840) (1015808) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨11,10⟩ ⟨144,0⟩ ⟨12,-9⟩ 6) (.leaf ⟨11,10⟩ ⟨136,0⟩ ⟨12,-9⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨11,10⟩ ⟨128,-8⟩ ⟨12,-9⟩ 3)) (.leaf ⟨11,10⟩ ⟨124,0⟩ ⟨13,-9⟩ 4))) .skip)
private theorem c_113 : checkTwoVarTree true (737280) (696320) (16384) (8192) (229376) (1015808) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨11,10⟩ ⟨136,-4⟩ ⟨12,-9⟩ 5) (.leaf ⟨10,11⟩ ⟨128,4⟩ ⟨13,-8⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨30,0⟩ ⟨3,-2⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨100,0⟩ ⟨13,-8⟩ 4))))
private theorem c_114 : checkTwoVarTree true (737280) (712704) (16384) (8192) (229376) (1015808) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitY2 t_113 t_114
private theorem c_115 : checkTwoVarTree true (737280) (704512) (16384) (16384) (229376) (1015808) (32768) (32768) t_115 = true := combine_splitY2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,14⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_116 : checkTwoVarTree true (770048) (704512) (16384) (16384) (229376) (1015808) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitX2 t_115 t_116
private theorem c_117 : checkTwoVarTree true (753664) (704512) (32768) (16384) (229376) (1015808) (32768) (32768) t_117 = true := combine_splitX2 (by decide) c_115 c_116
private def t_118 : TwoVarTree := .splitX3 t_112 t_117
private theorem c_118 : checkTwoVarTree true (753664) (704512) (32768) (16384) (196608) (1015808) (65536) (32768) t_118 = true := combine_splitX3 (by decide) c_112 c_117
private def t_119 : TwoVarTree := .splitY3 t_111 t_118
private theorem c_119 : checkTwoVarTree true (753664) (704512) (32768) (16384) (196608) (983040) (65536) (65536) t_119 = true := combine_splitY3 (by decide) c_111 c_118
private def t_120 : TwoVarTree := .splitY2 t_110 t_119
private theorem c_120 : checkTwoVarTree true (753664) (688128) (32768) (32768) (196608) (983040) (65536) (65536) t_120 = true := combine_splitY2 (by decide) c_110 c_119
private def t_121 : TwoVarTree := .splitX2 t_101 t_120
private theorem c_121 : checkTwoVarTree true (720896) (688128) (65536) (32768) (196608) (983040) (65536) (65536) t_121 = true := combine_splitX2 (by decide) c_101 c_120
private def t_122 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨10,11⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨140,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨10,11⟩ ⟨108,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨10,11⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨132,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨10,11⟩ ⟨136,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_122 : checkTwoVarTree true (688128) (737280) (32768) (16384) (196608) (950272) (65536) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨3,12⟩ ⟨132,56⟩ ⟨0,0⟩ 5) (.splitX2 (.splitY2 .skip (.leaf ⟨3,14⟩ ⟨140,76⟩ ⟨10,0⟩ 4)) (.leaf ⟨2,7⟩ ⟨64,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨5,12⟩ ⟨160,48⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨3,14⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨160,-76⟩ ⟨7,-11⟩ 4))) .skip))
private theorem c_123 : checkTwoVarTree true (671744) (737280) (16384) (16384) (163840) (1015808) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,7⟩ ⟨80,48⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨88,-48⟩ ⟨3,-7⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨72,7⟩ ⟨6,-4⟩ 4)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-40⟩ ⟨5,-6⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨80,-34⟩ ⟨3,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨80,-48⟩ ⟨3,-7⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨136,-64⟩ ⟨7,-13⟩ 4) (.leaf ⟨0,0⟩ ⟨144,8⟩ ⟨13,-8⟩ 3)))))
private theorem c_124 : checkTwoVarTree true (704512) (737280) (16384) (16384) (163840) (1015808) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitX2 t_123 t_124
private theorem c_125 : checkTwoVarTree true (688128) (737280) (32768) (16384) (163840) (1015808) (32768) (32768) t_125 = true := combine_splitX2 (by decide) c_123 c_124
private def t_126 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨2,7⟩ ⟨68,40⟩ ⟨6,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) .skip) .skip) (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨8,12⟩ ⟨136,16⟩ ⟨15,-7⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨8,10⟩ ⟨132,0⟩ ⟨13,-7⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨13,-7⟩ 6)))) .skip))
private theorem c_126 : checkTwoVarTree true (671744) (737280) (16384) (16384) (229376) (1015808) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨2,3⟩ ⟨92,12⟩ ⟨7,-4⟩ 2)) (.splitX2 (.leaf ⟨2,7⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨9,11⟩ ⟨128,8⟩ ⟨15,-8⟩ 4))) .skip)
private theorem c_127 : checkTwoVarTree true (704512) (729088) (16384) (8192) (229376) (1015808) (32768) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨9,12⟩ ⟨144,8⟩ ⟨15,-8⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨13,-8⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 4)))
private theorem c_128 : checkTwoVarTree true (704512) (745472) (16384) (8192) (229376) (1015808) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY2 t_127 t_128
private theorem c_129 : checkTwoVarTree true (704512) (737280) (16384) (16384) (229376) (1015808) (32768) (32768) t_129 = true := combine_splitY2 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .splitX2 t_126 t_129
private theorem c_130 : checkTwoVarTree true (688128) (737280) (32768) (16384) (229376) (1015808) (32768) (32768) t_130 = true := combine_splitX2 (by decide) c_126 c_129
private def t_131 : TwoVarTree := .splitX3 t_125 t_130
private theorem c_131 : checkTwoVarTree true (688128) (737280) (32768) (16384) (196608) (1015808) (65536) (32768) t_131 = true := combine_splitX3 (by decide) c_125 c_130
private def t_132 : TwoVarTree := .splitY3 t_122 t_131
private theorem c_132 : checkTwoVarTree true (688128) (737280) (32768) (16384) (196608) (983040) (65536) (65536) t_132 = true := combine_splitY3 (by decide) c_122 c_131
private def t_133 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨10,11⟩ ⟨184,0⟩ ⟨9,-6⟩ 4) (.leaf ⟨11,11⟩ ⟨144,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitY2 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨184,-8⟩ ⟨13,-8⟩ 3)) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_133 : checkTwoVarTree true (688128) (770048) (32768) (16384) (196608) (950272) (65536) (32768) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨176,-40⟩ ⟨7,-6⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨152,-72⟩ ⟨7,-11⟩ 4) (.leaf ⟨9,12⟩ ⟨160,8⟩ ⟨13,-8⟩ 2))) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,-8⟩ ⟨7,-5⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨144,14⟩ ⟨13,-8⟩ 4))))
private theorem c_134 : checkTwoVarTree true (671744) (761856) (16384) (8192) (163840) (1015808) (32768) (32768) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨13,-8⟩ 7)) (.splitX3 (.leaf ⟨0,0⟩ ⟨136,-16⟩ ⟨7,-5⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨13,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨13,-8⟩ 3))))
private theorem c_135 : checkTwoVarTree true (671744) (778240) (16384) (8192) (163840) (1015808) (32768) (32768) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := .splitY2 t_134 t_135
private theorem c_136 : checkTwoVarTree true (671744) (770048) (16384) (16384) (163840) (1015808) (32768) (32768) t_136 = true := combine_splitY2 (by decide) c_134 c_135
private def t_137 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨168,-36⟩ ⟨5,-6⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨144,-56⟩ ⟨7,-10⟩ 3) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨13,-8⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_137 : checkTwoVarTree true (704512) (770048) (16384) (16384) (163840) (1015808) (32768) (32768) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := .splitX2 t_136 t_137
private theorem c_138 : checkTwoVarTree true (688128) (770048) (32768) (16384) (163840) (1015808) (32768) (32768) t_138 = true := combine_splitX2 (by decide) c_136 c_137
private def t_139 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨13,-8⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 4))) .skip)
private theorem c_139 : checkTwoVarTree true (671744) (761856) (16384) (8192) (229376) (1015808) (32768) (32768) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 3)))
private theorem c_140 : checkTwoVarTree true (671744) (778240) (16384) (8192) (229376) (1015808) (32768) (32768) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitY2 t_139 t_140
private theorem c_141 : checkTwoVarTree true (671744) (770048) (16384) (16384) (229376) (1015808) (32768) (32768) t_141 = true := combine_splitY2 (by decide) c_139 c_140
private def t_142 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-8⟩ 3)))
private theorem c_142 : checkTwoVarTree true (704512) (770048) (16384) (16384) (229376) (1015808) (32768) (32768) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := .splitX2 t_141 t_142
private theorem c_143 : checkTwoVarTree true (688128) (770048) (32768) (16384) (229376) (1015808) (32768) (32768) t_143 = true := combine_splitX2 (by decide) c_141 c_142
private def t_144 : TwoVarTree := .splitX3 t_138 t_143
private theorem c_144 : checkTwoVarTree true (688128) (770048) (32768) (16384) (196608) (1015808) (65536) (32768) t_144 = true := combine_splitX3 (by decide) c_138 c_143
private def t_145 : TwoVarTree := .splitY3 t_133 t_144
private theorem c_145 : checkTwoVarTree true (688128) (770048) (32768) (16384) (196608) (983040) (65536) (65536) t_145 = true := combine_splitY3 (by decide) c_133 c_144
private def t_146 : TwoVarTree := .splitY2 t_132 t_145
private theorem c_146 : checkTwoVarTree true (688128) (753664) (32768) (32768) (196608) (983040) (65536) (65536) t_146 = true := combine_splitY2 (by decide) c_132 c_145
private def t_147 : TwoVarTree := (.splitX3 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_147 : checkTwoVarTree true (753664) (737280) (32768) (16384) (196608) (950272) (65536) (32768) t_147 = true := by decide +kernel
private def t_148 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,7⟩ ⟨144,48⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨160,0⟩ ⟨12,-9⟩ 6)) (.leaf ⟨4,15⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨88,-48⟩ ⟨3,-5⟩ 4))
private theorem c_148 : checkTwoVarTree true (753664) (737280) (32768) (16384) (163840) (1015808) (32768) (32768) t_148 = true := by decide +kernel
private def t_149 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,15⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-8⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-8⟩ 3))) (.leaf ⟨4,15⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-8⟩ 3))
private theorem c_149 : checkTwoVarTree true (753664) (737280) (32768) (16384) (229376) (1015808) (32768) (32768) t_149 = true := by decide +kernel
private def t_150 : TwoVarTree := .splitX3 t_148 t_149
private theorem c_150 : checkTwoVarTree true (753664) (737280) (32768) (16384) (196608) (1015808) (65536) (32768) t_150 = true := combine_splitX3 (by decide) c_148 c_149
private def t_151 : TwoVarTree := .splitY3 t_147 t_150
private theorem c_151 : checkTwoVarTree true (753664) (737280) (32768) (16384) (196608) (983040) (65536) (65536) t_151 = true := combine_splitY3 (by decide) c_147 c_150
private def t_152 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨11,11⟩ ⟨192,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,-36⟩ ⟨5,-6⟩ 2) .skip) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-8⟩ 4) .skip)))
private theorem c_152 : checkTwoVarTree true (753664) (770048) (32768) (16384) (196608) (983040) (65536) (65536) t_152 = true := by decide +kernel
private def t_153 : TwoVarTree := .splitY2 t_151 t_152
private theorem c_153 : checkTwoVarTree true (753664) (753664) (32768) (32768) (196608) (983040) (65536) (65536) t_153 = true := combine_splitY2 (by decide) c_151 c_152
private def t_154 : TwoVarTree := .splitX2 t_146 t_153
private theorem c_154 : checkTwoVarTree true (720896) (753664) (65536) (32768) (196608) (983040) (65536) (65536) t_154 = true := combine_splitX2 (by decide) c_146 c_153
private def t_155 : TwoVarTree := .splitY2 t_121 t_154
private theorem c_155 : checkTwoVarTree true (720896) (720896) (65536) (65536) (196608) (983040) (65536) (65536) t_155 = true := combine_splitY2 (by decide) c_121 c_154
private def t_156 : TwoVarTree := .splitX2 t_80 t_155
private theorem c_156 : checkTwoVarTree true (655360) (720896) (131072) (65536) (196608) (983040) (65536) (65536) t_156 = true := combine_splitX2 (by decide) c_80 c_155

def s3_tree_353 : TwoVarTree := t_156
theorem s3_cert_353 : checkTwoVarTree true (655360) (720896) (131072) (65536) (196608) (983040) (65536) (65536) s3_tree_353 = true := c_156

end DualSmale
