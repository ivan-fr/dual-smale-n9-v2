import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (589824) (589824) (65536) (65536) (589824) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨47,99⟩ ⟨0,0⟩ ⟨128,12⟩ 3) (.splitY2 (.leaf ⟨41,87⟩ ⟨0,0⟩ ⟨128,16⟩ 3) (.leaf ⟨37,61⟩ ⟨0,0⟩ ⟨112,4⟩ 3))) (.splitY3 (.leaf ⟨42,65⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨42,67⟩ ⟨0,0⟩ ⟨124,4⟩ 2))))))
private theorem c_1 : checkTwoVarTree true (720896) (557056) (65536) (32768) (557056) (802816) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨15,24⟩ ⟨0,0⟩ ⟨52,0⟩ 2) (.leaf ⟨15,22⟩ ⟨0,0⟩ ⟨56,-2⟩ 3)) (.splitY2 .skip (.splitX2 .skip (.leafQ3 3)))) (.splitY3 (.splitY2 .skip (.leaf ⟨8,11⟩ ⟨0,0⟩ ⟨32,0⟩ 4)) .skip))
private theorem c_2 : checkTwoVarTree true (688128) (622592) (32768) (32768) (557056) (802816) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨69,63⟩ ⟨128,0⟩ ⟨14,-5⟩ 6) (.leaf ⟨59,51⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨30,61⟩ ⟨0,0⟩ ⟨128,16⟩ 2) (.leaf ⟨66,49⟩ ⟨144,-4⟩ ⟨0,0⟩ 2)) (.splitX2 (.leafQ3 3) (.leaf ⟨42,39⟩ ⟨110,4⟩ ⟨0,0⟩ 1))))
private theorem c_3 : checkTwoVarTree true (753664) (622592) (32768) (32768) (540672) (802816) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨55,73⟩ ⟨15,4⟩ ⟨128,0⟩ 2)) (.splitX2 (.leafQ3 4) (.leaf ⟨47,43⟩ ⟨112,4⟩ ⟨0,0⟩ 1))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_4 : checkTwoVarTree true (753664) (622592) (32768) (32768) (573440) (802816) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (753664) (622592) (32768) (32768) (557056) (802816) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (720896) (622592) (65536) (32768) (557056) (802816) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitY2 t_1 t_6
private theorem c_7 : checkTwoVarTree true (720896) (589824) (65536) (65536) (557056) (802816) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨36,65⟩ ⟨0,0⟩ ⟨128,8⟩ 4))) .skip) .skip))
private theorem c_8 : checkTwoVarTree true (720896) (557056) (65536) (32768) (557056) (835584) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) .skip)
private theorem c_9 : checkTwoVarTree true (688128) (622592) (32768) (32768) (557056) (835584) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨37,47⟩ ⟨0,0⟩ ⟨126,-16⟩ 3) (.leaf ⟨23,38⟩ ⟨0,0⟩ ⟨86,0⟩ 3)) (.splitX2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_10 : checkTwoVarTree true (753664) (622592) (32768) (32768) (540672) (827392) (16384) (8192) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨21,49⟩ ⟨0,0⟩ ⟨112,16⟩ 2) (.leaf ⟨22,41⟩ ⟨0,0⟩ ⟨100,8⟩ 2))) (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 4) (.leafQ3 2))))
private theorem c_11 : checkTwoVarTree true (753664) (622592) (32768) (32768) (540672) (843776) (16384) (8192) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (753664) (622592) (32768) (32768) (540672) (835584) (16384) (16384) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 .skip (.leafQ3 3)))
private theorem c_13 : checkTwoVarTree true (753664) (622592) (32768) (32768) (573440) (835584) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (753664) (622592) (32768) (32768) (557056) (835584) (32768) (16384) t_14 = true := combine_splitX3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX2 t_9 t_14
private theorem c_15 : checkTwoVarTree true (720896) (622592) (65536) (32768) (557056) (835584) (32768) (16384) t_15 = true := combine_splitX2 (by decide) c_9 c_14
private def t_16 : TwoVarTree := .splitY2 t_8 t_15
private theorem c_16 : checkTwoVarTree true (720896) (589824) (65536) (65536) (557056) (835584) (32768) (16384) t_16 = true := combine_splitY2 (by decide) c_8 c_15
private def t_17 : TwoVarTree := .splitY3 t_7 t_16
private theorem c_17 : checkTwoVarTree true (720896) (589824) (65536) (65536) (557056) (819200) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_7 c_16
private def t_18 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 3))) .skip) .skip))
private theorem c_18 : checkTwoVarTree true (720896) (557056) (65536) (32768) (622592) (802816) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree true (688128) (622592) (32768) (32768) (622592) (802816) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_20 : checkTwoVarTree true (753664) (622592) (32768) (32768) (606208) (802816) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 .skip (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3)))
private theorem c_21 : checkTwoVarTree true (753664) (622592) (32768) (32768) (638976) (802816) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (753664) (622592) (32768) (32768) (622592) (802816) (32768) (16384) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (720896) (622592) (65536) (32768) (622592) (802816) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitY2 t_18 t_23
private theorem c_24 : checkTwoVarTree true (720896) (589824) (65536) (65536) (622592) (802816) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_18 c_23
private def t_25 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 3)) .skip)))
private theorem c_25 : checkTwoVarTree true (720896) (589824) (65536) (65536) (622592) (835584) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (720896) (589824) (65536) (65536) (622592) (819200) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_17 t_26
private theorem c_27 : checkTwoVarTree true (720896) (589824) (65536) (65536) (589824) (819200) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_17 c_26
private def t_28 : TwoVarTree := .splitX2 t_0 t_27
private theorem c_28 : checkTwoVarTree true (655360) (589824) (131072) (65536) (589824) (819200) (65536) (32768) t_28 = true := combine_splitX2 (by decide) c_0 c_27
private def t_29 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨17,40⟩ ⟨0,0⟩ ⟨118,24⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 .skip (.leafQ3 4))) (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip)))
private theorem c_29 : checkTwoVarTree true (589824) (688128) (65536) (32768) (557056) (802816) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 3)))
private theorem c_30 : checkTwoVarTree true (557056) (753664) (32768) (32768) (557056) (802816) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 6))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_31 : checkTwoVarTree true (622592) (753664) (32768) (32768) (540672) (802816) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_32 : checkTwoVarTree true (622592) (753664) (32768) (32768) (573440) (802816) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (622592) (753664) (32768) (32768) (557056) (802816) (32768) (16384) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (589824) (753664) (65536) (32768) (557056) (802816) (32768) (16384) t_34 = true := combine_splitX2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitY2 t_29 t_34
private theorem c_35 : checkTwoVarTree true (589824) (720896) (65536) (65536) (557056) (802816) (32768) (16384) t_35 = true := combine_splitY2 (by decide) c_29 c_34
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 6) .skip) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 6)) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)))))
private theorem c_36 : checkTwoVarTree true (589824) (720896) (65536) (65536) (557056) (835584) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (589824) (720896) (65536) (65536) (557056) (819200) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.leafQ3 5) (.leafQ3 3)))))
private theorem c_38 : checkTwoVarTree true (589824) (720896) (65536) (65536) (622592) (802816) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) .skip)))
private theorem c_39 : checkTwoVarTree true (589824) (720896) (65536) (65536) (622592) (835584) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (589824) (720896) (65536) (65536) (622592) (819200) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX3 t_37 t_40
private theorem c_41 : checkTwoVarTree true (589824) (720896) (65536) (65536) (589824) (819200) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_37 c_40
private def t_42 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨39,41⟩ ⟨128,4⟩ ⟨0,0⟩ 1)) (.splitX2 (.leafQ3 4) (.leaf ⟨22,21⟩ ⟨76,0⟩ ⟨0,0⟩ 1))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 4))))
private theorem c_42 : checkTwoVarTree true (688128) (688128) (32768) (32768) (540672) (802816) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 4))) (.splitY2 (.splitX2 .skip (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_43 : checkTwoVarTree true (688128) (688128) (32768) (32768) (573440) (802816) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (688128) (688128) (32768) (32768) (557056) (802816) (32768) (16384) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨41,38⟩ ⟨114,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨23,20⟩ ⟨68,0⟩ ⟨0,0⟩ 3) (.leaf ⟨23,21⟩ ⟨76,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.splitY2 (.leaf ⟨41,37⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨23,21⟩ ⟨70,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨42,37⟩ ⟨128,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨23,21⟩ ⟨84,0⟩ ⟨0,0⟩ 3))))
private theorem c_45 : checkTwoVarTree true (753664) (688128) (32768) (32768) (557056) (802816) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (720896) (688128) (65536) (32768) (557056) (802816) (32768) (16384) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY3 (.leaf ⟨21,23⟩ ⟨92,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨11,11⟩ ⟨48,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨21,23⟩ ⟨108,0⟩ ⟨0,0⟩ 1)))
private theorem c_47 : checkTwoVarTree true (688128) (753664) (32768) (32768) (540672) (802816) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨4,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨21,23⟩ ⟨100,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨21,23⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_48 : checkTwoVarTree true (688128) (753664) (32768) (32768) (573440) (802816) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (688128) (753664) (32768) (32768) (557056) (802816) (32768) (16384) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2))
private theorem c_50 : checkTwoVarTree true (753664) (753664) (32768) (32768) (557056) (802816) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (720896) (753664) (65536) (32768) (557056) (802816) (32768) (16384) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY2 t_46 t_51
private theorem c_52 : checkTwoVarTree true (720896) (720896) (65536) (65536) (557056) (802816) (32768) (16384) t_52 = true := combine_splitY2 (by decide) c_46 c_51
private def t_53 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_53 : checkTwoVarTree true (688128) (688128) (32768) (32768) (557056) (835584) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 5)) (.leaf ⟨23,21⟩ ⟨88,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_54 : checkTwoVarTree true (753664) (688128) (32768) (32768) (540672) (835584) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_55 : checkTwoVarTree true (753664) (688128) (32768) (32768) (573440) (835584) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (753664) (688128) (32768) (32768) (557056) (835584) (32768) (16384) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX2 t_53 t_56
private theorem c_57 : checkTwoVarTree true (720896) (688128) (65536) (32768) (557056) (835584) (32768) (16384) t_57 = true := combine_splitX2 (by decide) c_53 c_56
private def t_58 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨21,23⟩ ⟨120,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_58 : checkTwoVarTree true (688128) (753664) (32768) (32768) (540672) (835584) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_59 : checkTwoVarTree true (688128) (753664) (32768) (32768) (573440) (835584) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (688128) (753664) (32768) (32768) (557056) (835584) (32768) (16384) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2))))
private theorem c_61 : checkTwoVarTree true (753664) (753664) (32768) (32768) (557056) (835584) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (720896) (753664) (65536) (32768) (557056) (835584) (32768) (16384) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY2 t_57 t_62
private theorem c_63 : checkTwoVarTree true (720896) (720896) (65536) (65536) (557056) (835584) (32768) (16384) t_63 = true := combine_splitY2 (by decide) c_57 c_62
private def t_64 : TwoVarTree := .splitY3 t_52 t_63
private theorem c_64 : checkTwoVarTree true (720896) (720896) (65536) (65536) (557056) (819200) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_52 c_63
private def t_65 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 4)))
private theorem c_65 : checkTwoVarTree true (688128) (688128) (32768) (32768) (622592) (802816) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨42,37⟩ ⟨118,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leafQ3 4) (.leaf ⟨24,21⟩ ⟨80,0⟩ ⟨0,0⟩ 1))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_66 : checkTwoVarTree true (753664) (688128) (32768) (32768) (606208) (802816) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_67 : checkTwoVarTree true (753664) (688128) (32768) (32768) (638976) (802816) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (753664) (688128) (32768) (32768) (622592) (802816) (32768) (16384) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitX2 t_65 t_68
private theorem c_69 : checkTwoVarTree true (720896) (688128) (65536) (32768) (622592) (802816) (32768) (16384) t_69 = true := combine_splitX2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 4))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_70 : checkTwoVarTree true (688128) (753664) (32768) (32768) (606208) (802816) (16384) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_71 : checkTwoVarTree true (688128) (753664) (32768) (32768) (638976) (802816) (16384) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX3 t_70 t_71
private theorem c_72 : checkTwoVarTree true (688128) (753664) (32768) (32768) (622592) (802816) (32768) (16384) t_72 = true := combine_splitX3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)))
private theorem c_73 : checkTwoVarTree true (753664) (753664) (32768) (32768) (606208) (802816) (16384) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_74 : checkTwoVarTree true (753664) (753664) (32768) (32768) (638976) (802816) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (753664) (753664) (32768) (32768) (622592) (802816) (32768) (16384) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitX2 t_72 t_75
private theorem c_76 : checkTwoVarTree true (720896) (753664) (65536) (32768) (622592) (802816) (32768) (16384) t_76 = true := combine_splitX2 (by decide) c_72 c_75
private def t_77 : TwoVarTree := .splitY2 t_69 t_76
private theorem c_77 : checkTwoVarTree true (720896) (720896) (65536) (65536) (622592) (802816) (32768) (16384) t_77 = true := combine_splitY2 (by decide) c_69 c_76
private def t_78 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) .skip) .skip)
private theorem c_78 : checkTwoVarTree true (688128) (688128) (32768) (32768) (622592) (835584) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_79 : checkTwoVarTree true (753664) (688128) (32768) (32768) (622592) (835584) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (720896) (688128) (65536) (32768) (622592) (835584) (32768) (16384) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_81 : checkTwoVarTree true (688128) (753664) (32768) (32768) (622592) (835584) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leafQ3 4) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_82 : checkTwoVarTree true (753664) (753664) (32768) (32768) (606208) (835584) (16384) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) .skip)) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_83 : checkTwoVarTree true (753664) (753664) (32768) (32768) (638976) (835584) (16384) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (753664) (753664) (32768) (32768) (622592) (835584) (32768) (16384) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitX2 t_81 t_84
private theorem c_85 : checkTwoVarTree true (720896) (753664) (65536) (32768) (622592) (835584) (32768) (16384) t_85 = true := combine_splitX2 (by decide) c_81 c_84
private def t_86 : TwoVarTree := .splitY2 t_80 t_85
private theorem c_86 : checkTwoVarTree true (720896) (720896) (65536) (65536) (622592) (835584) (32768) (16384) t_86 = true := combine_splitY2 (by decide) c_80 c_85
private def t_87 : TwoVarTree := .splitY3 t_77 t_86
private theorem c_87 : checkTwoVarTree true (720896) (720896) (65536) (65536) (622592) (819200) (32768) (32768) t_87 = true := combine_splitY3 (by decide) c_77 c_86
private def t_88 : TwoVarTree := .splitX3 t_64 t_87
private theorem c_88 : checkTwoVarTree true (720896) (720896) (65536) (65536) (589824) (819200) (65536) (32768) t_88 = true := combine_splitX3 (by decide) c_64 c_87
private def t_89 : TwoVarTree := .splitX2 t_41 t_88
private theorem c_89 : checkTwoVarTree true (655360) (720896) (131072) (65536) (589824) (819200) (65536) (32768) t_89 = true := combine_splitX2 (by decide) c_41 c_88
private def t_90 : TwoVarTree := .splitY2 t_28 t_89
private theorem c_90 : checkTwoVarTree true (655360) (655360) (131072) (131072) (589824) (819200) (65536) (32768) t_90 = true := combine_splitY2 (by decide) c_28 c_89
private def t_91 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨19,41⟩ ⟨0,0⟩ ⟨110,16⟩ 4) .skip)) (.splitX2 .skip (.splitX3 (.leaf ⟨20,43⟩ ⟨0,0⟩ ⟨128,16⟩ 2) (.leafQ3 3)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨11,24⟩ ⟨0,0⟩ ⟨80,8⟩ 3) (.leafQ3 4))))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip)))) .skip) .skip))
private theorem c_91 : checkTwoVarTree true (655360) (589824) (131072) (65536) (589824) (884736) (65536) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) .skip)))) .skip) .skip)
private theorem c_92 : checkTwoVarTree true (589824) (720896) (65536) (65536) (589824) (884736) (65536) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 3) .skip))
private theorem c_93 : checkTwoVarTree true (688128) (688128) (32768) (32768) (557056) (868352) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 5) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_94 : checkTwoVarTree true (753664) (688128) (32768) (32768) (557056) (868352) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (720896) (688128) (65536) (32768) (557056) (868352) (32768) (16384) t_95 = true := combine_splitX2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_96 : checkTwoVarTree true (688128) (753664) (32768) (32768) (557056) (868352) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3)))
private theorem c_97 : checkTwoVarTree true (753664) (753664) (32768) (32768) (540672) (868352) (16384) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_98 : checkTwoVarTree true (753664) (753664) (32768) (32768) (573440) (868352) (16384) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX3 t_97 t_98
private theorem c_99 : checkTwoVarTree true (753664) (753664) (32768) (32768) (557056) (868352) (32768) (16384) t_99 = true := combine_splitX3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitX2 t_96 t_99
private theorem c_100 : checkTwoVarTree true (720896) (753664) (65536) (32768) (557056) (868352) (32768) (16384) t_100 = true := combine_splitX2 (by decide) c_96 c_99
private def t_101 : TwoVarTree := .splitY2 t_95 t_100
private theorem c_101 : checkTwoVarTree true (720896) (720896) (65536) (65536) (557056) (868352) (32768) (16384) t_101 = true := combine_splitY2 (by decide) c_95 c_100
private def t_102 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 6)) (.leafQ3 2)) (.splitY2 (.splitX2 .skip (.leaf ⟨8,13⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.leafQ3 3))) (.splitY3 (.leafQ3 3) .skip)))
private theorem c_102 : checkTwoVarTree true (720896) (688128) (65536) (32768) (557056) (901120) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 5)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 3) .skip)))
private theorem c_103 : checkTwoVarTree true (720896) (753664) (65536) (32768) (557056) (901120) (32768) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (720896) (720896) (65536) (65536) (557056) (901120) (32768) (16384) t_104 = true := combine_splitY2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitY3 t_101 t_104
private theorem c_105 : checkTwoVarTree true (720896) (720896) (65536) (65536) (557056) (884736) (32768) (32768) t_105 = true := combine_splitY3 (by decide) c_101 c_104
private def t_106 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) .skip) .skip))) .skip)
private theorem c_106 : checkTwoVarTree true (720896) (720896) (65536) (65536) (622592) (884736) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (720896) (720896) (65536) (65536) (589824) (884736) (65536) (32768) t_107 = true := combine_splitX3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitX2 t_92 t_107
private theorem c_108 : checkTwoVarTree true (655360) (720896) (131072) (65536) (589824) (884736) (65536) (32768) t_108 = true := combine_splitX2 (by decide) c_92 c_107
private def t_109 : TwoVarTree := .splitY2 t_91 t_108
private theorem c_109 : checkTwoVarTree true (655360) (655360) (131072) (131072) (589824) (884736) (65536) (32768) t_109 = true := combine_splitY2 (by decide) c_91 c_108
private def t_110 : TwoVarTree := .splitY3 t_90 t_109
private theorem c_110 : checkTwoVarTree true (655360) (655360) (131072) (131072) (589824) (851968) (65536) (65536) t_110 = true := combine_splitY3 (by decide) c_90 c_109
private def t_111 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) .skip))) .skip) .skip))
private theorem c_111 : checkTwoVarTree true (655360) (589824) (131072) (65536) (720896) (819200) (65536) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip))) .skip) .skip)
private theorem c_112 : checkTwoVarTree true (589824) (720896) (65536) (65536) (720896) (819200) (65536) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) .skip)))
private theorem c_113 : checkTwoVarTree true (720896) (688128) (65536) (32768) (688128) (802816) (32768) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 3) .skip))
private theorem c_114 : checkTwoVarTree true (688128) (753664) (32768) (32768) (688128) (802816) (32768) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) .skip)) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) .skip))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) .skip))
private theorem c_115 : checkTwoVarTree true (753664) (753664) (32768) (32768) (688128) (802816) (32768) (16384) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX2 t_114 t_115
private theorem c_116 : checkTwoVarTree true (720896) (753664) (65536) (32768) (688128) (802816) (32768) (16384) t_116 = true := combine_splitX2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := .splitY2 t_113 t_116
private theorem c_117 : checkTwoVarTree true (720896) (720896) (65536) (65536) (688128) (802816) (32768) (16384) t_117 = true := combine_splitY2 (by decide) c_113 c_116
private def t_118 : TwoVarTree := .skip
private theorem c_118 : checkTwoVarTree true (720896) (720896) (65536) (65536) (688128) (835584) (32768) (16384) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitY3 t_117 t_118
private theorem c_119 : checkTwoVarTree true (720896) (720896) (65536) (65536) (688128) (819200) (32768) (32768) t_119 = true := combine_splitY3 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .skip
private theorem c_120 : checkTwoVarTree true (720896) (720896) (65536) (65536) (753664) (819200) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitX3 t_119 t_120
private theorem c_121 : checkTwoVarTree true (720896) (720896) (65536) (65536) (720896) (819200) (65536) (32768) t_121 = true := combine_splitX3 (by decide) c_119 c_120
private def t_122 : TwoVarTree := .splitX2 t_112 t_121
private theorem c_122 : checkTwoVarTree true (655360) (720896) (131072) (65536) (720896) (819200) (65536) (32768) t_122 = true := combine_splitX2 (by decide) c_112 c_121
private def t_123 : TwoVarTree := .splitY2 t_111 t_122
private theorem c_123 : checkTwoVarTree true (655360) (655360) (131072) (131072) (720896) (819200) (65536) (32768) t_123 = true := combine_splitY2 (by decide) c_111 c_122
private def t_124 : TwoVarTree := .skip
private theorem c_124 : checkTwoVarTree true (655360) (655360) (131072) (131072) (720896) (884736) (65536) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitY3 t_123 t_124
private theorem c_125 : checkTwoVarTree true (655360) (655360) (131072) (131072) (720896) (851968) (65536) (65536) t_125 = true := combine_splitY3 (by decide) c_123 c_124
private def t_126 : TwoVarTree := .splitX3 t_110 t_125
private theorem c_126 : checkTwoVarTree true (655360) (655360) (131072) (131072) (655360) (851968) (131072) (65536) t_126 = true := combine_splitX3 (by decide) c_110 c_125

def s3_tree_396 : TwoVarTree := t_126
theorem s3_cert_396 : checkTwoVarTree true (655360) (655360) (131072) (131072) (655360) (851968) (131072) (65536) s3_tree_396 = true := c_126

end DualSmale
