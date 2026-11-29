import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (131072) (655360) (131072) (131072) (393216) (851968) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (393216) (589824) (131072) (65536) (327680) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,-126⟩ 3))))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨3,14⟩ ⟨0,0⟩ ⟨72,0⟩ 5)) (.splitY2 .skip (.splitX2 .skip (.leafQ3 5)))) (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip)))))
private theorem c_2 : checkTwoVarTree true (327680) (720896) (65536) (65536) (294912) (819200) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨23,-96⟩ 4) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip)))) .skip)
private theorem c_3 : checkTwoVarTree true (327680) (720896) (65536) (65536) (360448) (819200) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (327680) (720896) (65536) (65536) (327680) (819200) (65536) (32768) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_5 : checkTwoVarTree true (458752) (688128) (65536) (32768) (294912) (802816) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨56,-16⟩ ⟨0,0⟩ ⟨-13,-192⟩ 4) (.splitX2 (.leafQ3 2) (.leafQ3 3)))))
private theorem c_6 : checkTwoVarTree true (425984) (753664) (32768) (32768) (294912) (802816) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨27,50⟩ ⟨160,0⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨128,0⟩ ⟨36,-123⟩ ⟨0,0⟩ 2) (.leaf ⟨15,24⟩ ⟨128,-8⟩ ⟨0,0⟩ 2))))
private theorem c_7 : checkTwoVarTree true (491520) (753664) (32768) (32768) (294912) (802816) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (458752) (753664) (65536) (32768) (294912) (802816) (32768) (16384) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY2 t_5 t_8
private theorem c_9 : checkTwoVarTree true (458752) (720896) (65536) (65536) (294912) (802816) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_5 c_8
private def t_10 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-128⟩ 3) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,-64⟩ 3)))) (.splitY3 (.splitY2 .skip (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨1,-16⟩ 3)) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨6,33⟩ ⟨16,5⟩ ⟨80,0⟩ 6) .skip))))))
private theorem c_10 : checkTwoVarTree true (458752) (688128) (65536) (32768) (294912) (835584) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-1,-32⟩ 2) (.splitX2 (.leaf ⟨5,24⟩ ⟨0,0⟩ ⟨120,0⟩ 3) (.leaf ⟨7,12⟩ ⟨76,-8⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨5,41⟩ ⟨0,0⟩ ⟨152,0⟩ 5) (.leaf ⟨1,7⟩ ⟨0,0⟩ ⟨30,0⟩ 4))) (.splitX2 (.leaf ⟨5,24⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨7,11⟩ ⟨88,-8⟩ ⟨0,0⟩ 3))))
private theorem c_11 : checkTwoVarTree true (425984) (753664) (32768) (32768) (278528) (835584) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨4,25⟩ ⟨0,0⟩ ⟨112,12⟩ 3) (.leafQ3 4))) (.leafQ3 6)) (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 4))))
private theorem c_12 : checkTwoVarTree true (425984) (753664) (32768) (32768) (311296) (835584) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (425984) (753664) (32768) (32768) (294912) (835584) (32768) (16384) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨15,21⟩ ⟨104,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨16,27⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨15,24⟩ ⟨152,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨3,20⟩ ⟨10,3⟩ ⟨64,0⟩ 8) (.leaf ⟨7,41⟩ ⟨54,16⟩ ⟨144,8⟩ 5)) (.leaf ⟨16,23⟩ ⟨136,-8⟩ ⟨15,-5⟩ 2)) (.splitX2 (.leaf ⟨7,11⟩ ⟨88,0⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨21,-1⟩ ⟨0,0⟩ 2))))
private theorem c_14 : checkTwoVarTree true (491520) (753664) (32768) (32768) (278528) (835584) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨15,31⟩ ⟨128,2⟩ ⟨23,-4⟩ 2) (.leaf ⟨16,23⟩ ⟨128,-8⟩ ⟨0,0⟩ 2)) (.splitX2 (.leafQ3 4) (.leaf ⟨2,3⟩ ⟨19,0⟩ ⟨0,0⟩ 1)))
private theorem c_15 : checkTwoVarTree true (491520) (753664) (32768) (32768) (311296) (827392) (16384) (8192) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨9,42⟩ ⟨39,12⟩ ⟨180,8⟩ 5) (.leaf ⟨5,24⟩ ⟨0,0⟩ ⟨128,8⟩ 4)) (.leaf ⟨16,23⟩ ⟨120,-8⟩ ⟨31,-9⟩ 3)) (.splitX2 (.leaf ⟨7,11⟩ ⟨86,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨8,11⟩ ⟨80,-6⟩ ⟨0,0⟩ 2)))
private theorem c_16 : checkTwoVarTree true (491520) (753664) (32768) (32768) (311296) (843776) (16384) (8192) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (491520) (753664) (32768) (32768) (311296) (835584) (16384) (16384) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX3 t_14 t_17
private theorem c_18 : checkTwoVarTree true (491520) (753664) (32768) (32768) (294912) (835584) (32768) (16384) t_18 = true := combine_splitX3 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitX2 t_13 t_18
private theorem c_19 : checkTwoVarTree true (458752) (753664) (65536) (32768) (294912) (835584) (32768) (16384) t_19 = true := combine_splitX2 (by decide) c_13 c_18
private def t_20 : TwoVarTree := .splitY2 t_10 t_19
private theorem c_20 : checkTwoVarTree true (458752) (720896) (65536) (65536) (294912) (835584) (32768) (16384) t_20 = true := combine_splitY2 (by decide) c_10 c_19
private def t_21 : TwoVarTree := .splitY3 t_9 t_20
private theorem c_21 : checkTwoVarTree true (458752) (720896) (65536) (65536) (294912) (819200) (32768) (32768) t_21 = true := combine_splitY3 (by decide) c_9 c_20
private def t_22 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨36,0⟩ ⟨0,0⟩ ⟨1,-8⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,-127⟩ 3)) (.splitY3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨13,-41⟩ 6) (.splitY2 .skip (.leaf ⟨15,41⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))))
private theorem c_22 : checkTwoVarTree true (458752) (688128) (65536) (32768) (360448) (802816) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨19,52⟩ ⟨0,0⟩ ⟨144,-16⟩ 2) (.leaf ⟨128,0⟩ ⟨23,-126⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨8,25⟩ ⟨0,0⟩ ⟨112,0⟩ 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_23 : checkTwoVarTree true (425984) (753664) (32768) (32768) (344064) (802816) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨66,-195⟩ 2) (.leaf ⟨6,12⟩ ⟨0,0⟩ ⟨56,-7⟩ 3)) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_24 : checkTwoVarTree true (425984) (753664) (32768) (32768) (376832) (802816) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (425984) (753664) (32768) (32768) (360448) (802816) (32768) (16384) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨37,-123⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨11,25⟩ ⟨0,0⟩ ⟨112,-8⟩ 5) (.leaf ⟨15,24⟩ ⟨136,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitY2 (.leaf ⟨21,54⟩ ⟨80,13⟩ ⟨128,0⟩ 3) (.leaf ⟨5,8⟩ ⟨40,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨12,25⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leafQ3 2) (.leafQ3 3)))))
private theorem c_26 : checkTwoVarTree true (491520) (753664) (32768) (32768) (360448) (802816) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (458752) (753664) (65536) (32768) (360448) (802816) (32768) (16384) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY2 t_22 t_27
private theorem c_28 : checkTwoVarTree true (458752) (720896) (65536) (65536) (360448) (802816) (32768) (16384) t_28 = true := combine_splitY2 (by decide) c_22 c_27
private def t_29 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨8,41⟩ ⟨0,0⟩ ⟨148,8⟩ 4) (.leaf ⟨14,41⟩ ⟨0,0⟩ ⟨178,0⟩ 4)))) .skip) .skip))
private theorem c_29 : checkTwoVarTree true (458752) (688128) (65536) (32768) (360448) (835584) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 6)) (.leafQ3 3)) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.splitY2 .skip (.leafQ3 2))))
private theorem c_30 : checkTwoVarTree true (425984) (753664) (32768) (32768) (360448) (835584) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨7,24⟩ ⟨0,0⟩ ⟨128,8⟩ 5) (.leaf ⟨7,23⟩ ⟨0,0⟩ ⟨114,4⟩ 6)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) .skip) (.splitX3 (.leaf ⟨7,24⟩ ⟨0,0⟩ ⟨130,0⟩ 4) (.leafQ3 4))) (.leafQ3 5)))
private theorem c_31 : checkTwoVarTree true (491520) (753664) (32768) (32768) (344064) (835584) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 6) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.leafQ3 3)))
private theorem c_32 : checkTwoVarTree true (491520) (753664) (32768) (32768) (376832) (835584) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (491520) (753664) (32768) (32768) (360448) (835584) (32768) (16384) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (458752) (753664) (65536) (32768) (360448) (835584) (32768) (16384) t_34 = true := combine_splitX2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitY2 t_29 t_34
private theorem c_35 : checkTwoVarTree true (458752) (720896) (65536) (65536) (360448) (835584) (32768) (16384) t_35 = true := combine_splitY2 (by decide) c_29 c_34
private def t_36 : TwoVarTree := .splitY3 t_28 t_35
private theorem c_36 : checkTwoVarTree true (458752) (720896) (65536) (65536) (360448) (819200) (32768) (32768) t_36 = true := combine_splitY3 (by decide) c_28 c_35
private def t_37 : TwoVarTree := .splitX3 t_21 t_36
private theorem c_37 : checkTwoVarTree true (458752) (720896) (65536) (65536) (327680) (819200) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_21 c_36
private def t_38 : TwoVarTree := .splitX2 t_4 t_37
private theorem c_38 : checkTwoVarTree true (393216) (720896) (131072) (65536) (327680) (819200) (65536) (32768) t_38 = true := combine_splitX2 (by decide) c_4 c_37
private def t_39 : TwoVarTree := .skip
private theorem c_39 : checkTwoVarTree true (327680) (720896) (65536) (65536) (327680) (884736) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,-128⟩ 3) .skip))) .skip) .skip) .skip))
private theorem c_40 : checkTwoVarTree true (458752) (688128) (65536) (32768) (294912) (884736) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 5) .skip) (.splitX3 (.leaf ⟨5,24⟩ ⟨27,7⟩ ⟨136,0⟩ 5) (.leafQ3 5)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨5,24⟩ ⟨0,0⟩ ⟨128,0⟩ 8) .skip)))) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 5))) .skip))
private theorem c_41 : checkTwoVarTree true (425984) (753664) (32768) (32768) (294912) (868352) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨5,41⟩ ⟨0,0⟩ ⟨136,0⟩ 4) (.leaf ⟨5,41⟩ ⟨13,4⟩ ⟨132,0⟩ 5)) (.leaf ⟨6,41⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX3 (.leaf ⟨16,23⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨8,13⟩ ⟨60,0⟩ ⟨29,-8⟩ 3) (.leaf ⟨8,41⟩ ⟨106,34⟩ ⟨136,4⟩ 3)))) (.splitX2 (.leaf ⟨7,11⟩ ⟨96,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨8,11⟩ ⟨94,0⟩ ⟨0,0⟩ 2)))
private theorem c_42 : checkTwoVarTree true (491520) (753664) (32768) (32768) (278528) (860160) (16384) (8192) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨8,11⟩ ⟨88,0⟩ ⟨15,-4⟩ 3) (.leaf ⟨8,11⟩ ⟨72,-4⟩ ⟨23,-9⟩ 3)))) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨3,24⟩ ⟨54,17⟩ ⟨116,8⟩ 4) (.leaf ⟨7,19⟩ ⟨76,12⟩ ⟨86,-8⟩ 4)) (.splitY3 (.leaf ⟨3,12⟩ ⟨18,4⟩ ⟨72,0⟩ 4) (.leaf ⟨3,12⟩ ⟨18,4⟩ ⟨68,0⟩ 4))) (.leaf ⟨8,11⟩ ⟨104,-8⟩ ⟨0,0⟩ 3)))
private theorem c_43 : checkTwoVarTree true (491520) (753664) (32768) (32768) (278528) (876544) (16384) (8192) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (491520) (753664) (32768) (32768) (278528) (868352) (16384) (16384) t_44 = true := combine_splitY3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨9,42⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨6,23⟩ ⟨0,0⟩ ⟨110,0⟩ 3) (.leaf ⟨3,12⟩ ⟨0,0⟩ ⟨56,0⟩ 4)))) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.leaf ⟨8,11⟩ ⟨94,0⟩ ⟨0,0⟩ 2)))
private theorem c_45 : checkTwoVarTree true (491520) (753664) (32768) (32768) (311296) (860160) (16384) (8192) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨4,21⟩ ⟨0,0⟩ ⟨64,0⟩ 7) .skip)) (.splitX2 (.splitX3 (.leaf ⟨6,25⟩ ⟨39,12⟩ ⟨162,8⟩ 6) (.leafQ3 3)) (.splitX3 (.leaf ⟨5,24⟩ ⟨42,15⟩ ⟨136,12⟩ 5) (.leaf ⟨3,12⟩ ⟨19,6⟩ ⟨72,8⟩ 4))))
private theorem c_46 : checkTwoVarTree true (491520) (753664) (32768) (32768) (311296) (876544) (16384) (8192) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (491520) (753664) (32768) (32768) (311296) (868352) (16384) (16384) t_47 = true := combine_splitY3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX3 t_44 t_47
private theorem c_48 : checkTwoVarTree true (491520) (753664) (32768) (32768) (294912) (868352) (32768) (16384) t_48 = true := combine_splitX3 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitX2 t_41 t_48
private theorem c_49 : checkTwoVarTree true (458752) (753664) (65536) (32768) (294912) (868352) (32768) (16384) t_49 = true := combine_splitX2 (by decide) c_41 c_48
private def t_50 : TwoVarTree := .skip
private theorem c_50 : checkTwoVarTree true (425984) (753664) (32768) (32768) (294912) (901120) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 .skip (.splitY3 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨7,12⟩ ⟨60,0⟩ ⟨62,-16⟩ 3)) .skip) .skip) (.splitX3 (.leaf ⟨9,13⟩ ⟨104,-2⟩ ⟨30,-9⟩ 5) (.splitY3 (.leaf ⟨10,27⟩ ⟨90,16⟩ ⟨135,-13⟩ 4) (.leaf ⟨3,24⟩ ⟨87,35⟩ ⟨108,8⟩ 6)))) (.splitX2 .skip (.splitY2 .skip (.splitX3 (.leaf ⟨8,11⟩ ⟨82,-8⟩ ⟨44,-18⟩ 5) (.leaf ⟨8,15⟩ ⟨88,4⟩ ⟨69,-18⟩ 5))))))
private theorem c_51 : checkTwoVarTree true (491520) (753664) (32768) (32768) (278528) (901120) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨5,24⟩ ⟨50,15⟩ ⟨138,8⟩ 4) (.leaf ⟨3,12⟩ ⟨31,8⟩ ⟨65,0⟩ 4)) (.leaf ⟨5,25⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))) .skip)
private theorem c_52 : checkTwoVarTree true (491520) (753664) (32768) (32768) (311296) (901120) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (491520) (753664) (32768) (32768) (294912) (901120) (32768) (16384) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX2 t_50 t_53
private theorem c_54 : checkTwoVarTree true (458752) (753664) (65536) (32768) (294912) (901120) (32768) (16384) t_54 = true := combine_splitX2 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .splitY3 t_49 t_54
private theorem c_55 : checkTwoVarTree true (458752) (753664) (65536) (32768) (294912) (884736) (32768) (32768) t_55 = true := combine_splitY3 (by decide) c_49 c_54
private def t_56 : TwoVarTree := .splitY2 t_40 t_55
private theorem c_56 : checkTwoVarTree true (458752) (720896) (65536) (65536) (294912) (884736) (32768) (32768) t_56 = true := combine_splitY2 (by decide) c_40 c_55
private def t_57 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨3,12⟩ ⟨0,0⟩ ⟨62,0⟩ 5) .skip)) (.splitX2 (.leafQ3 3) (.leafQ3 4))) (.splitY2 .skip (.splitX2 .skip (.leafQ3 6)))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.splitY2 .skip (.leafQ3 3)))))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 4) .skip))) .skip) .skip))))
private theorem c_57 : checkTwoVarTree true (458752) (720896) (65536) (65536) (360448) (884736) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (458752) (720896) (65536) (65536) (327680) (884736) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX2 t_39 t_58
private theorem c_59 : checkTwoVarTree true (393216) (720896) (131072) (65536) (327680) (884736) (65536) (32768) t_59 = true := combine_splitX2 (by decide) c_39 c_58
private def t_60 : TwoVarTree := .splitY3 t_38 t_59
private theorem c_60 : checkTwoVarTree true (393216) (720896) (131072) (65536) (327680) (851968) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_38 c_59
private def t_61 : TwoVarTree := .splitY2 t_1 t_60
private theorem c_61 : checkTwoVarTree true (393216) (655360) (131072) (131072) (327680) (851968) (65536) (65536) t_61 = true := combine_splitY2 (by decide) c_1 c_60
private def t_62 : TwoVarTree := .skip
private theorem c_62 : checkTwoVarTree true (393216) (589824) (131072) (65536) (458752) (819200) (65536) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 4) .skip) .skip))) .skip) .skip)
private theorem c_63 : checkTwoVarTree true (327680) (720896) (65536) (65536) (458752) (819200) (65536) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨18,41⟩ ⟨0,0⟩ ⟨144,-8⟩ 5) .skip) .skip))
private theorem c_64 : checkTwoVarTree true (458752) (688128) (65536) (32768) (425984) (802816) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨13,24⟩ ⟨0,0⟩ ⟨144,0⟩ 3)) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 4)))
private theorem c_65 : checkTwoVarTree true (425984) (753664) (32768) (32768) (425984) (802816) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨13,40⟩ ⟨0,0⟩ ⟨160,8⟩ 3) (.splitX2 (.leafQ3 3) (.leafQ3 4))) (.splitY2 (.leafQ3 7) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_66 : checkTwoVarTree true (491520) (753664) (32768) (32768) (409600) (802816) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨7,12⟩ ⟨0,0⟩ ⟨56,-4⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.leafQ3 5)))
private theorem c_67 : checkTwoVarTree true (491520) (753664) (32768) (32768) (442368) (802816) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (491520) (753664) (32768) (32768) (425984) (802816) (32768) (16384) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitX2 t_65 t_68
private theorem c_69 : checkTwoVarTree true (458752) (753664) (65536) (32768) (425984) (802816) (32768) (16384) t_69 = true := combine_splitX2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := .splitY2 t_64 t_69
private theorem c_70 : checkTwoVarTree true (458752) (720896) (65536) (65536) (425984) (802816) (32768) (16384) t_70 = true := combine_splitY2 (by decide) c_64 c_69
private def t_71 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 3)))))
private theorem c_71 : checkTwoVarTree true (458752) (720896) (65536) (65536) (425984) (835584) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY3 t_70 t_71
private theorem c_72 : checkTwoVarTree true (458752) (720896) (65536) (65536) (425984) (819200) (32768) (32768) t_72 = true := combine_splitY3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨15,24⟩ ⟨0,0⟩ ⟨128,-8⟩ 4)) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 4))))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip))))
private theorem c_73 : checkTwoVarTree true (458752) (720896) (65536) (65536) (491520) (819200) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (458752) (720896) (65536) (65536) (458752) (819200) (65536) (32768) t_74 = true := combine_splitX3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX2 t_63 t_74
private theorem c_75 : checkTwoVarTree true (393216) (720896) (131072) (65536) (458752) (819200) (65536) (32768) t_75 = true := combine_splitX2 (by decide) c_63 c_74
private def t_76 : TwoVarTree := .splitY2 t_62 t_75
private theorem c_76 : checkTwoVarTree true (393216) (655360) (131072) (131072) (458752) (819200) (65536) (32768) t_76 = true := combine_splitY2 (by decide) c_62 c_75
private def t_77 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 5) .skip) .skip))) .skip) .skip)))
private theorem c_77 : checkTwoVarTree true (393216) (655360) (131072) (131072) (458752) (884736) (65536) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (393216) (655360) (131072) (131072) (458752) (851968) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX3 t_61 t_78
private theorem c_79 : checkTwoVarTree true (393216) (655360) (131072) (131072) (393216) (851968) (131072) (65536) t_79 = true := combine_splitX3 (by decide) c_61 c_78
private def t_80 : TwoVarTree := .splitX2 t_0 t_79
private theorem c_80 : checkTwoVarTree true (262144) (655360) (262144) (131072) (393216) (851968) (131072) (65536) t_80 = true := combine_splitX2 (by decide) c_0 c_79

def s3_tree_341 : TwoVarTree := t_80
theorem s3_cert_341 : checkTwoVarTree true (262144) (655360) (262144) (131072) (393216) (851968) (131072) (65536) s3_tree_341 = true := c_80

end DualSmale
