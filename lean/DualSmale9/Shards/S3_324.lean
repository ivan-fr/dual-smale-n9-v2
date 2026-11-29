import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨6,-3⟩ 4)))
private theorem c_0 : checkTwoVarTree true (655360) (589824) (131072) (65536) (851968) (425984) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨5,-3⟩ 3) (.splitY2 (.splitX2 .skip (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨6,-3⟩ 3)) (.splitX2 (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨3,-2⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨25,-14⟩ 3)) (.splitX3 (.leaf ⟨200,-8⟩ ⟨0,0⟩ ⟨8,-5⟩ 2) (.leaf ⟨112,-8⟩ ⟨0,0⟩ ⟨12,-7⟩ 4))))))
private theorem c_1 : checkTwoVarTree true (589824) (720896) (65536) (65536) (851968) (425984) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_2 : checkTwoVarTree true (720896) (720896) (65536) (65536) (819200) (425984) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX3 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)))) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_3 : checkTwoVarTree true (720896) (720896) (65536) (65536) (884736) (409600) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_4 : checkTwoVarTree true (720896) (688128) (65536) (32768) (884736) (442368) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨9,-10⟩ ⟨0,0⟩ 5))
private theorem c_5 : checkTwoVarTree true (688128) (753664) (32768) (32768) (884736) (442368) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨91,-91⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_6 : checkTwoVarTree true (753664) (753664) (32768) (32768) (884736) (442368) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (720896) (753664) (65536) (32768) (884736) (442368) (32768) (16384) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (720896) (720896) (65536) (65536) (884736) (442368) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitY3 t_3 t_8
private theorem c_9 : checkTwoVarTree true (720896) (720896) (65536) (65536) (884736) (425984) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_3 c_8
private def t_10 : TwoVarTree := .splitX3 t_2 t_9
private theorem c_10 : checkTwoVarTree true (720896) (720896) (65536) (65536) (851968) (425984) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_2 c_9
private def t_11 : TwoVarTree := .splitX2 t_1 t_10
private theorem c_11 : checkTwoVarTree true (655360) (720896) (131072) (65536) (851968) (425984) (65536) (32768) t_11 = true := combine_splitX2 (by decide) c_1 c_10
private def t_12 : TwoVarTree := .splitY2 t_0 t_11
private theorem c_12 : checkTwoVarTree true (655360) (655360) (131072) (131072) (851968) (425984) (65536) (32768) t_12 = true := combine_splitY2 (by decide) c_0 c_11
private def t_13 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 .skip (.leaf ⟨106,0⟩ ⟨0,0⟩ ⟨4,-3⟩ 4)) .skip) (.splitX3 (.leaf ⟨204,0⟩ ⟨0,0⟩ ⟨3,-2⟩ 3) (.splitY3 (.splitY2 (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨8,-5⟩ 3) (.splitX2 (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨8,-5⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3)))))))
private theorem c_13 : checkTwoVarTree true (655360) (589824) (131072) (65536) (851968) (491520) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.leaf ⟨192,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 2) (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨12,-9⟩ 4) (.leaf ⟨64,0⟩ ⟨9,-12⟩ ⟨0,0⟩ 5)))
private theorem c_14 : checkTwoVarTree true (589824) (720896) (65536) (65536) (819200) (475136) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨25,-18⟩ 1) .skip) (.splitX3 (.leaf ⟨112,-8⟩ ⟨0,0⟩ ⟨11,-9⟩ 1) (.leaf ⟨126,-2⟩ ⟨0,0⟩ ⟨23,-17⟩ 2))) (.splitX2 (.splitX3 (.leaf ⟨54,-6⟩ ⟨0,0⟩ ⟨20,-17⟩ 2) (.leaf ⟨149,98⟩ ⟨0,0⟩ ⟨112,4⟩ 3)) (.splitX3 (.leaf ⟨74,-4⟩ ⟨14,-21⟩ ⟨0,0⟩ 2) (.leaf ⟨144,-28⟩ ⟨0,0⟩ ⟨52,-49⟩ 3))))
private theorem c_15 : checkTwoVarTree true (589824) (720896) (65536) (65536) (819200) (507904) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (589824) (720896) (65536) (65536) (819200) (491520) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨192,0⟩ ⟨0,0⟩ ⟨12,-7⟩ 2) .skip)) (.splitX2 (.splitX3 (.leaf ⟨164,93⟩ ⟨0,0⟩ ⟨80,0⟩ 3) .skip) (.splitX3 (.leaf ⟨164,-16⟩ ⟨0,0⟩ ⟨43,-27⟩ 4) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨43,-24⟩ 3) (.leaf ⟨113,60⟩ ⟨0,0⟩ ⟨128,0⟩ 2))))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨111,65⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨112,63⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))))
private theorem c_17 : checkTwoVarTree true (589824) (720896) (65536) (65536) (884736) (491520) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (589824) (720896) (65536) (65536) (851968) (491520) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨24,-17⟩ 4)) (.leaf ⟨176,0⟩ ⟨9,-9⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY3 (.leaf ⟨43,47⟩ ⟨10,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨43,47⟩ ⟨16,0⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨31,-37⟩ ⟨0,0⟩ 5))) (.splitY2 (.leaf ⟨128,0⟩ ⟨88,-93⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_19 : checkTwoVarTree true (720896) (720896) (65536) (65536) (819200) (491520) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨176,-16⟩ ⟨0,0⟩ ⟨11,-7⟩ 4))))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨11,-10⟩ ⟨0,0⟩ 5)))
private theorem c_20 : checkTwoVarTree true (720896) (688128) (65536) (32768) (884736) (475136) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨24,-15⟩ 4) (.splitY3 (.splitY2 (.leaf ⟨68,0⟩ ⟨0,0⟩ ⟨6,-3⟩ 3) (.splitX2 (.leaf ⟨120,-16⟩ ⟨15,-22⟩ ⟨0,0⟩ 3) (.leaf ⟨144,-16⟩ ⟨15,-21⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨11,-7⟩ 4)) (.splitX2 (.leafQ3 4) (.leaf ⟨43,47⟩ ⟨20,0⟩ ⟨0,0⟩ 4)))))
private theorem c_21 : checkTwoVarTree true (688128) (753664) (32768) (32768) (884736) (475136) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨128,0⟩ ⟨9,-9⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_22 : checkTwoVarTree true (753664) (753664) (32768) (32768) (868352) (475136) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨112,-16⟩ ⟨4,-5⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leaf ⟨144,-8⟩ ⟨17,-19⟩ ⟨0,0⟩ 3) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 6) .skip)))
private theorem c_23 : checkTwoVarTree true (753664) (753664) (32768) (32768) (901120) (475136) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (753664) (753664) (32768) (32768) (884736) (475136) (32768) (16384) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (720896) (753664) (65536) (32768) (884736) (475136) (32768) (16384) t_25 = true := combine_splitX2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := .splitY2 t_20 t_25
private theorem c_26 : checkTwoVarTree true (720896) (720896) (65536) (65536) (884736) (475136) (32768) (16384) t_26 = true := combine_splitY2 (by decide) c_20 c_25
private def t_27 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨11,-7⟩ 3) (.splitY2 (.leaf ⟨168,-8⟩ ⟨0,0⟩ ⟨23,-15⟩ 2) (.leaf ⟨176,-24⟩ ⟨0,0⟩ ⟨37,-29⟩ 3))) (.splitY3 (.leaf ⟨56,31⟩ ⟨0,0⟩ ⟨64,0⟩ 4) .skip))
private theorem c_27 : checkTwoVarTree true (688128) (688128) (32768) (32768) (884736) (507904) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨176,0⟩ ⟨11,-10⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨128,-16⟩ ⟨0,0⟩ ⟨5,-4⟩ 3) (.leaf ⟨128,0⟩ ⟨17,-19⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitY2 (.leaf ⟨176,-8⟩ ⟨0,0⟩ ⟨11,-7⟩ 5) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨11,-7⟩ 5)) (.leaf ⟨111,64⟩ ⟨0,0⟩ ⟨44,0⟩ 3)))
private theorem c_28 : checkTwoVarTree true (753664) (688128) (32768) (32768) (884736) (507904) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (720896) (688128) (65536) (32768) (884736) (507904) (32768) (16384) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨176,-24⟩ ⟨0,0⟩ ⟨38,-29⟩ 2) (.leaf ⟨128,0⟩ ⟨25,-37⟩ ⟨0,0⟩ 8)) (.splitY2 (.splitX2 (.leaf ⟨188,-24⟩ ⟨0,0⟩ ⟨61,-48⟩ 3) (.leaf ⟨64,-8⟩ ⟨13,-18⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨11,13⟩ ⟨9,0⟩ ⟨0,0⟩ 3) (.leaf ⟨43,47⟩ ⟨32,0⟩ ⟨0,0⟩ 2))))
private theorem c_30 : checkTwoVarTree true (688128) (753664) (32768) (32768) (868352) (507904) (16384) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨56,31⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitX2 (.leafQ3 3) (.leaf ⟨128,0⟩ ⟨45,-58⟩ ⟨0,0⟩ 2))) (.leaf ⟨111,64⟩ ⟨0,0⟩ ⟨128,0⟩ 4))
private theorem c_31 : checkTwoVarTree true (688128) (753664) (32768) (32768) (901120) (507904) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (688128) (753664) (32768) (32768) (884736) (507904) (32768) (16384) t_32 = true := combine_splitX3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨36,-4⟩ ⟨4,-5⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leaf ⟨144,-16⟩ ⟨29,-35⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_33 : checkTwoVarTree true (753664) (753664) (32768) (32768) (868352) (507904) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨13,13⟩ ⟨8,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leafQ3 5) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip))
private theorem c_34 : checkTwoVarTree true (753664) (753664) (32768) (32768) (901120) (499712) (16384) (8192) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip))
private theorem c_35 : checkTwoVarTree true (753664) (753664) (32768) (32768) (901120) (516096) (16384) (8192) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (753664) (753664) (32768) (32768) (901120) (507904) (16384) (16384) t_36 = true := combine_splitY3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX3 t_33 t_36
private theorem c_37 : checkTwoVarTree true (753664) (753664) (32768) (32768) (884736) (507904) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_33 c_36
private def t_38 : TwoVarTree := .splitX2 t_32 t_37
private theorem c_38 : checkTwoVarTree true (720896) (753664) (65536) (32768) (884736) (507904) (32768) (16384) t_38 = true := combine_splitX2 (by decide) c_32 c_37
private def t_39 : TwoVarTree := .splitY2 t_29 t_38
private theorem c_39 : checkTwoVarTree true (720896) (720896) (65536) (65536) (884736) (507904) (32768) (16384) t_39 = true := combine_splitY2 (by decide) c_29 c_38
private def t_40 : TwoVarTree := .splitY3 t_26 t_39
private theorem c_40 : checkTwoVarTree true (720896) (720896) (65536) (65536) (884736) (491520) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_26 c_39
private def t_41 : TwoVarTree := .splitX3 t_19 t_40
private theorem c_41 : checkTwoVarTree true (720896) (720896) (65536) (65536) (851968) (491520) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_19 c_40
private def t_42 : TwoVarTree := .splitX2 t_18 t_41
private theorem c_42 : checkTwoVarTree true (655360) (720896) (131072) (65536) (851968) (491520) (65536) (32768) t_42 = true := combine_splitX2 (by decide) c_18 c_41
private def t_43 : TwoVarTree := .splitY2 t_13 t_42
private theorem c_43 : checkTwoVarTree true (655360) (655360) (131072) (131072) (851968) (491520) (65536) (32768) t_43 = true := combine_splitY2 (by decide) c_13 c_42
private def t_44 : TwoVarTree := .splitY3 t_12 t_43
private theorem c_44 : checkTwoVarTree true (655360) (655360) (131072) (131072) (851968) (458752) (65536) (65536) t_44 = true := combine_splitY3 (by decide) c_12 c_43
private def t_45 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3)))) .skip))
private theorem c_45 : checkTwoVarTree true (655360) (589824) (131072) (65536) (983040) (425984) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨116,55⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip)))) .skip)
private theorem c_46 : checkTwoVarTree true (589824) (720896) (65536) (65536) (983040) (425984) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX2 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3))
private theorem c_47 : checkTwoVarTree true (720896) (688128) (65536) (32768) (950272) (409600) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 4)
private theorem c_48 : checkTwoVarTree true (688128) (753664) (32768) (32768) (950272) (409600) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) .skip)))
private theorem c_49 : checkTwoVarTree true (753664) (753664) (32768) (32768) (933888) (409600) (16384) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 5) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip)) (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.leafQ3 4) .skip)))
private theorem c_50 : checkTwoVarTree true (753664) (753664) (32768) (32768) (966656) (409600) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (753664) (753664) (32768) (32768) (950272) (409600) (32768) (16384) t_51 = true := combine_splitX3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_48 t_51
private theorem c_52 : checkTwoVarTree true (720896) (753664) (65536) (32768) (950272) (409600) (32768) (16384) t_52 = true := combine_splitX2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := .splitY2 t_47 t_52
private theorem c_53 : checkTwoVarTree true (720896) (720896) (65536) (65536) (950272) (409600) (32768) (16384) t_53 = true := combine_splitY2 (by decide) c_47 c_52
private def t_54 : TwoVarTree := (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 4))
private theorem c_54 : checkTwoVarTree true (720896) (688128) (65536) (32768) (950272) (442368) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 4) (.splitY2 (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨11,-6⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,-13⟩ 3))) (.splitY3 (.leaf ⟨7,3⟩ ⟨0,0⟩ ⟨112,0⟩ 3) (.leaf ⟨7,3⟩ ⟨0,0⟩ ⟨112,0⟩ 2)))
private theorem c_55 : checkTwoVarTree true (688128) (753664) (32768) (32768) (950272) (442368) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip))
private theorem c_56 : checkTwoVarTree true (753664) (753664) (32768) (32768) (933888) (434176) (16384) (8192) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨11,-11⟩ ⟨0,0⟩ 2) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip))
private theorem c_57 : checkTwoVarTree true (753664) (753664) (32768) (32768) (933888) (450560) (16384) (8192) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (753664) (753664) (32768) (32768) (933888) (442368) (16384) (16384) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨7,3⟩ ⟨0,0⟩ ⟨64,0⟩ 6) (.splitX2 (.leafQ3 3) .skip)) (.splitY2 (.leaf ⟨0,0⟩ ⟨14,-5⟩ ⟨160,0⟩ 3) (.splitX2 (.leafQ3 3) .skip)))
private theorem c_59 : checkTwoVarTree true (753664) (753664) (32768) (32768) (966656) (442368) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (753664) (753664) (32768) (32768) (950272) (442368) (32768) (16384) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX2 t_55 t_60
private theorem c_61 : checkTwoVarTree true (720896) (753664) (65536) (32768) (950272) (442368) (32768) (16384) t_61 = true := combine_splitX2 (by decide) c_55 c_60
private def t_62 : TwoVarTree := .splitY2 t_54 t_61
private theorem c_62 : checkTwoVarTree true (720896) (720896) (65536) (65536) (950272) (442368) (32768) (16384) t_62 = true := combine_splitY2 (by decide) c_54 c_61
private def t_63 : TwoVarTree := .splitY3 t_53 t_62
private theorem c_63 : checkTwoVarTree true (720896) (720896) (65536) (65536) (950272) (425984) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_53 c_62
private def t_64 : TwoVarTree := .skip
private theorem c_64 : checkTwoVarTree true (720896) (720896) (65536) (65536) (1015808) (425984) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (720896) (720896) (65536) (65536) (983040) (425984) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX2 t_46 t_65
private theorem c_66 : checkTwoVarTree true (655360) (720896) (131072) (65536) (983040) (425984) (65536) (32768) t_66 = true := combine_splitX2 (by decide) c_46 c_65
private def t_67 : TwoVarTree := .splitY2 t_45 t_66
private theorem c_67 : checkTwoVarTree true (655360) (655360) (131072) (131072) (983040) (425984) (65536) (32768) t_67 = true := combine_splitY2 (by decide) c_45 c_66
private def t_68 : TwoVarTree := .skip
private theorem c_68 : checkTwoVarTree true (655360) (589824) (131072) (65536) (983040) (491520) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .skip
private theorem c_69 : checkTwoVarTree true (589824) (720896) (65536) (65536) (983040) (491520) (65536) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 2) .skip))
private theorem c_70 : checkTwoVarTree true (720896) (688128) (65536) (32768) (950272) (475136) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨114,57⟩ ⟨0,0⟩ ⟨56,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨126,-65⟩ 2)) .skip)
private theorem c_71 : checkTwoVarTree true (688128) (753664) (32768) (32768) (950272) (475136) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,-6⟩ 3) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip))
private theorem c_72 : checkTwoVarTree true (753664) (753664) (32768) (32768) (933888) (466944) (16384) (8192) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.leafQ3 5) .skip))
private theorem c_73 : checkTwoVarTree true (753664) (753664) (32768) (32768) (933888) (483328) (16384) (8192) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (753664) (753664) (32768) (32768) (933888) (475136) (16384) (16384) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .skip
private theorem c_75 : checkTwoVarTree true (753664) (753664) (32768) (32768) (966656) (475136) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (753664) (753664) (32768) (32768) (950272) (475136) (32768) (16384) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_71 t_76
private theorem c_77 : checkTwoVarTree true (720896) (753664) (65536) (32768) (950272) (475136) (32768) (16384) t_77 = true := combine_splitX2 (by decide) c_71 c_76
private def t_78 : TwoVarTree := .splitY2 t_70 t_77
private theorem c_78 : checkTwoVarTree true (720896) (720896) (65536) (65536) (950272) (475136) (32768) (16384) t_78 = true := combine_splitY2 (by decide) c_70 c_77
private def t_79 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨14,7⟩ ⟨0,0⟩ ⟨144,0⟩ 3) (.leaf ⟨14,7⟩ ⟨0,0⟩ ⟨144,0⟩ 7)) .skip) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨14,7⟩ ⟨0,0⟩ ⟨144,0⟩ 4) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.leafQ3 3) .skip)) .skip) .skip)))
private theorem c_79 : checkTwoVarTree true (720896) (720896) (65536) (65536) (950272) (507904) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (720896) (720896) (65536) (65536) (950272) (491520) (32768) (32768) t_80 = true := combine_splitY3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .skip
private theorem c_81 : checkTwoVarTree true (720896) (720896) (65536) (65536) (1015808) (491520) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (720896) (720896) (65536) (65536) (983040) (491520) (65536) (32768) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX2 t_69 t_82
private theorem c_83 : checkTwoVarTree true (655360) (720896) (131072) (65536) (983040) (491520) (65536) (32768) t_83 = true := combine_splitX2 (by decide) c_69 c_82
private def t_84 : TwoVarTree := .splitY2 t_68 t_83
private theorem c_84 : checkTwoVarTree true (655360) (655360) (131072) (131072) (983040) (491520) (65536) (32768) t_84 = true := combine_splitY2 (by decide) c_68 c_83
private def t_85 : TwoVarTree := .splitY3 t_67 t_84
private theorem c_85 : checkTwoVarTree true (655360) (655360) (131072) (131072) (983040) (458752) (65536) (65536) t_85 = true := combine_splitY3 (by decide) c_67 c_84
private def t_86 : TwoVarTree := .splitX3 t_44 t_85
private theorem c_86 : checkTwoVarTree true (655360) (655360) (131072) (131072) (917504) (458752) (131072) (65536) t_86 = true := combine_splitX3 (by decide) c_44 c_85
private def t_87 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.leaf ⟨176,0⟩ ⟨11,-8⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip) .skip))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨105,-73⟩ ⟨0,0⟩ 2) .skip) .skip)))))
private theorem c_87 : checkTwoVarTree true (851968) (589824) (65536) (65536) (851968) (425984) (65536) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY2 (.leaf ⟨184,0⟩ ⟨11,-8⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨64,0⟩ ⟨53,-36⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_88 : checkTwoVarTree true (851968) (589824) (65536) (65536) (819200) (491520) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX2 (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨8,-5⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 3)))
private theorem c_89 : checkTwoVarTree true (851968) (557056) (65536) (32768) (884736) (475136) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX2 (.leaf ⟨176,0⟩ ⟨12,-9⟩ ⟨0,0⟩ 4) (.splitX3 (.splitY2 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 4) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) .skip) .skip))))
private theorem c_90 : checkTwoVarTree true (851968) (622592) (65536) (32768) (884736) (475136) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (851968) (589824) (65536) (65536) (884736) (475136) (32768) (16384) t_91 = true := combine_splitY2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitX2 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 5) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 4))))
private theorem c_92 : checkTwoVarTree true (851968) (557056) (65536) (32768) (884736) (507904) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3))
private theorem c_93 : checkTwoVarTree true (819200) (622592) (32768) (32768) (884736) (507904) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip)) .skip)
private theorem c_94 : checkTwoVarTree true (884736) (622592) (32768) (32768) (868352) (507904) (16384) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4))) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 6)) (.splitY3 (.leafQ3 3) (.leafQ3 3))) .skip) .skip))
private theorem c_95 : checkTwoVarTree true (884736) (622592) (32768) (32768) (901120) (507904) (16384) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (884736) (622592) (32768) (32768) (884736) (507904) (32768) (16384) t_96 = true := combine_splitX3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitX2 t_93 t_96
private theorem c_97 : checkTwoVarTree true (851968) (622592) (65536) (32768) (884736) (507904) (32768) (16384) t_97 = true := combine_splitX2 (by decide) c_93 c_96
private def t_98 : TwoVarTree := .splitY2 t_92 t_97
private theorem c_98 : checkTwoVarTree true (851968) (589824) (65536) (65536) (884736) (507904) (32768) (16384) t_98 = true := combine_splitY2 (by decide) c_92 c_97
private def t_99 : TwoVarTree := .splitY3 t_91 t_98
private theorem c_99 : checkTwoVarTree true (851968) (589824) (65536) (65536) (884736) (491520) (32768) (32768) t_99 = true := combine_splitY3 (by decide) c_91 c_98
private def t_100 : TwoVarTree := .splitX3 t_88 t_99
private theorem c_100 : checkTwoVarTree true (851968) (589824) (65536) (65536) (851968) (491520) (65536) (32768) t_100 = true := combine_splitX3 (by decide) c_88 c_99
private def t_101 : TwoVarTree := .splitY3 t_87 t_100
private theorem c_101 : checkTwoVarTree true (851968) (589824) (65536) (65536) (851968) (458752) (65536) (65536) t_101 = true := combine_splitY3 (by decide) c_87 c_100
private def t_102 : TwoVarTree := .skip
private theorem c_102 : checkTwoVarTree true (983040) (589824) (65536) (65536) (851968) (458752) (65536) (65536) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (917504) (589824) (131072) (65536) (851968) (458752) (65536) (65536) t_103 = true := combine_splitX2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨117,-51⟩ 6)))
private theorem c_104 : checkTwoVarTree true (819200) (557056) (32768) (32768) (950272) (409600) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 3)
private theorem c_105 : checkTwoVarTree true (884736) (557056) (32768) (32768) (933888) (409600) (16384) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 5)
private theorem c_106 : checkTwoVarTree true (884736) (557056) (32768) (32768) (966656) (401408) (16384) (8192) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨117,-51⟩ 3) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 5)) (.splitY2 (.leafQ3 3) (.leafQ3 3))) .skip)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.leafQ3 4) .skip)) .skip)))
private theorem c_107 : checkTwoVarTree true (884736) (557056) (32768) (32768) (966656) (417792) (16384) (8192) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY3 t_106 t_107
private theorem c_108 : checkTwoVarTree true (884736) (557056) (32768) (32768) (966656) (409600) (16384) (16384) t_108 = true := combine_splitY3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitX3 t_105 t_108
private theorem c_109 : checkTwoVarTree true (884736) (557056) (32768) (32768) (950272) (409600) (32768) (16384) t_109 = true := combine_splitX3 (by decide) c_105 c_108
private def t_110 : TwoVarTree := .splitX2 t_104 t_109
private theorem c_110 : checkTwoVarTree true (851968) (557056) (65536) (32768) (950272) (409600) (32768) (16384) t_110 = true := combine_splitX2 (by decide) c_104 c_109
private def t_111 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨117,-51⟩ 4) (.splitX2 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨117,-51⟩ 3) (.splitX3 (.leafQ3 3) .skip)))))
private theorem c_111 : checkTwoVarTree true (819200) (622592) (32768) (32768) (950272) (409600) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 5)) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))) .skip) .skip))
private theorem c_112 : checkTwoVarTree true (884736) (622592) (32768) (32768) (933888) (409600) (16384) (16384) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.leafQ3 5)) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) .skip) .skip) .skip))
private theorem c_113 : checkTwoVarTree true (884736) (622592) (32768) (32768) (966656) (409600) (16384) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX3 t_112 t_113
private theorem c_114 : checkTwoVarTree true (884736) (622592) (32768) (32768) (950272) (409600) (32768) (16384) t_114 = true := combine_splitX3 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitX2 t_111 t_114
private theorem c_115 : checkTwoVarTree true (851968) (622592) (65536) (32768) (950272) (409600) (32768) (16384) t_115 = true := combine_splitX2 (by decide) c_111 c_114
private def t_116 : TwoVarTree := .splitY2 t_110 t_115
private theorem c_116 : checkTwoVarTree true (851968) (589824) (65536) (65536) (950272) (409600) (32768) (16384) t_116 = true := combine_splitY2 (by decide) c_110 c_115
private def t_117 : TwoVarTree := (.splitX3 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 2) .skip)
private theorem c_117 : checkTwoVarTree true (819200) (557056) (32768) (32768) (950272) (442368) (32768) (16384) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY2 (.leaf ⟨144,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip)))))
private theorem c_118 : checkTwoVarTree true (884736) (557056) (32768) (32768) (933888) (434176) (16384) (8192) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitY2 (.leaf ⟨144,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.leafQ3 3) .skip)))))
private theorem c_119 : checkTwoVarTree true (884736) (557056) (32768) (32768) (933888) (450560) (16384) (8192) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitY3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (884736) (557056) (32768) (32768) (933888) (442368) (16384) (16384) t_120 = true := combine_splitY3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) .skip)) (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 4)) .skip)))
private theorem c_121 : checkTwoVarTree true (884736) (557056) (32768) (32768) (966656) (434176) (16384) (8192) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨11,-2⟩ ⟨176,0⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨7,-2⟩ ⟨176,-16⟩ 3) (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip)))
private theorem c_122 : checkTwoVarTree true (884736) (557056) (32768) (32768) (966656) (450560) (16384) (8192) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitY3 t_121 t_122
private theorem c_123 : checkTwoVarTree true (884736) (557056) (32768) (32768) (966656) (442368) (16384) (16384) t_123 = true := combine_splitY3 (by decide) c_121 c_122
private def t_124 : TwoVarTree := .splitX3 t_120 t_123
private theorem c_124 : checkTwoVarTree true (884736) (557056) (32768) (32768) (950272) (442368) (32768) (16384) t_124 = true := combine_splitX3 (by decide) c_120 c_123
private def t_125 : TwoVarTree := .splitX2 t_117 t_124
private theorem c_125 : checkTwoVarTree true (851968) (557056) (65536) (32768) (950272) (442368) (32768) (16384) t_125 = true := combine_splitX2 (by decide) c_117 c_124
private def t_126 : TwoVarTree := (.splitX3 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 3) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨7,3⟩ ⟨0,0⟩ ⟨112,0⟩ 4)) (.splitX2 (.leaf ⟨7,3⟩ ⟨0,0⟩ ⟨112,0⟩ 3) (.leaf ⟨7,3⟩ ⟨0,0⟩ ⟨64,0⟩ 6))) (.splitY2 (.leaf ⟨7,3⟩ ⟨0,0⟩ ⟨112,0⟩ 3) (.leaf ⟨7,3⟩ ⟨0,0⟩ ⟨112,0⟩ 4))))
private theorem c_126 : checkTwoVarTree true (819200) (622592) (32768) (32768) (950272) (442368) (32768) (16384) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 5)) (.splitY2 (.leafQ3 3) (.leafQ3 3)))) .skip) .skip)
private theorem c_127 : checkTwoVarTree true (884736) (622592) (32768) (32768) (933888) (434176) (16384) (8192) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leafQ3 7) (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leafQ3 4) (.leafQ3 3))) .skip) .skip)
private theorem c_128 : checkTwoVarTree true (884736) (622592) (32768) (32768) (933888) (450560) (16384) (8192) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY3 t_127 t_128
private theorem c_129 : checkTwoVarTree true (884736) (622592) (32768) (32768) (933888) (442368) (16384) (16384) t_129 = true := combine_splitY3 (by decide) c_127 c_128
private def t_130 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 7) .skip) .skip) .skip) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨15,-3⟩ ⟨128,0⟩ 3) .skip) .skip))
private theorem c_130 : checkTwoVarTree true (884736) (622592) (32768) (32768) (966656) (442368) (16384) (16384) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitX3 t_129 t_130
private theorem c_131 : checkTwoVarTree true (884736) (622592) (32768) (32768) (950272) (442368) (32768) (16384) t_131 = true := combine_splitX3 (by decide) c_129 c_130
private def t_132 : TwoVarTree := .splitX2 t_126 t_131
private theorem c_132 : checkTwoVarTree true (851968) (622592) (65536) (32768) (950272) (442368) (32768) (16384) t_132 = true := combine_splitX2 (by decide) c_126 c_131
private def t_133 : TwoVarTree := .splitY2 t_125 t_132
private theorem c_133 : checkTwoVarTree true (851968) (589824) (65536) (65536) (950272) (442368) (32768) (16384) t_133 = true := combine_splitY2 (by decide) c_125 c_132
private def t_134 : TwoVarTree := .splitY3 t_116 t_133
private theorem c_134 : checkTwoVarTree true (851968) (589824) (65536) (65536) (950272) (425984) (32768) (32768) t_134 = true := combine_splitY3 (by decide) c_116 c_133
private def t_135 : TwoVarTree := .skip
private theorem c_135 : checkTwoVarTree true (851968) (589824) (65536) (65536) (1015808) (425984) (32768) (32768) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := .splitX3 t_134 t_135
private theorem c_136 : checkTwoVarTree true (851968) (589824) (65536) (65536) (983040) (425984) (65536) (32768) t_136 = true := combine_splitX3 (by decide) c_134 c_135
private def t_137 : TwoVarTree := .skip
private theorem c_137 : checkTwoVarTree true (983040) (589824) (65536) (65536) (983040) (425984) (65536) (32768) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := .splitX2 t_136 t_137
private theorem c_138 : checkTwoVarTree true (917504) (589824) (131072) (65536) (983040) (425984) (65536) (32768) t_138 = true := combine_splitX2 (by decide) c_136 c_137
private def t_139 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 3) .skip)
private theorem c_139 : checkTwoVarTree true (819200) (557056) (32768) (32768) (950272) (475136) (32768) (16384) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 3)))))
private theorem c_140 : checkTwoVarTree true (884736) (557056) (32768) (32768) (933888) (466944) (16384) (8192) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨114,-59⟩ 3) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.leafQ3 4)))
private theorem c_141 : checkTwoVarTree true (884736) (540672) (32768) (16384) (933888) (483328) (16384) (8192) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leafQ3 3)) (.splitX3 (.splitY3 (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 6) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.leafQ3 3) .skip)))
private theorem c_142 : checkTwoVarTree true (884736) (573440) (32768) (16384) (933888) (483328) (16384) (8192) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := .splitY2 t_141 t_142
private theorem c_143 : checkTwoVarTree true (884736) (557056) (32768) (32768) (933888) (483328) (16384) (8192) t_143 = true := combine_splitY2 (by decide) c_141 c_142
private def t_144 : TwoVarTree := .splitY3 t_140 t_143
private theorem c_144 : checkTwoVarTree true (884736) (557056) (32768) (32768) (933888) (475136) (16384) (16384) t_144 = true := combine_splitY3 (by decide) c_140 c_143
private def t_145 : TwoVarTree := .skip
private theorem c_145 : checkTwoVarTree true (884736) (557056) (32768) (32768) (966656) (475136) (16384) (16384) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := .splitX3 t_144 t_145
private theorem c_146 : checkTwoVarTree true (884736) (557056) (32768) (32768) (950272) (475136) (32768) (16384) t_146 = true := combine_splitX3 (by decide) c_144 c_145
private def t_147 : TwoVarTree := .splitX2 t_139 t_146
private theorem c_147 : checkTwoVarTree true (851968) (557056) (65536) (32768) (950272) (475136) (32768) (16384) t_147 = true := combine_splitX2 (by decide) c_139 c_146
private def t_148 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 3) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 5)) (.leafQ3 5)) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) .skip) .skip)) .skip))
private theorem c_148 : checkTwoVarTree true (851968) (622592) (65536) (32768) (950272) (475136) (32768) (16384) t_148 = true := by decide +kernel
private def t_149 : TwoVarTree := .splitY2 t_147 t_148
private theorem c_149 : checkTwoVarTree true (851968) (589824) (65536) (65536) (950272) (475136) (32768) (16384) t_149 = true := combine_splitY2 (by decide) c_147 c_148
private def t_150 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.leaf ⟨0,0⟩ ⟨15,-1⟩ ⟨128,0⟩ 5) .skip)) (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) .skip))) .skip) .skip))
private theorem c_150 : checkTwoVarTree true (851968) (557056) (65536) (32768) (950272) (507904) (32768) (16384) t_150 = true := by decide +kernel
private def t_151 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨14,7⟩ ⟨0,0⟩ ⟨144,0⟩ 4)) (.splitX2 (.leaf ⟨14,7⟩ ⟨0,0⟩ ⟨144,0⟩ 3) (.splitX3 (.leafQ3 3) .skip))) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) .skip) .skip) .skip) .skip) .skip))
private theorem c_151 : checkTwoVarTree true (851968) (622592) (65536) (32768) (950272) (507904) (32768) (16384) t_151 = true := by decide +kernel
private def t_152 : TwoVarTree := .splitY2 t_150 t_151
private theorem c_152 : checkTwoVarTree true (851968) (589824) (65536) (65536) (950272) (507904) (32768) (16384) t_152 = true := combine_splitY2 (by decide) c_150 c_151
private def t_153 : TwoVarTree := .splitY3 t_149 t_152
private theorem c_153 : checkTwoVarTree true (851968) (589824) (65536) (65536) (950272) (491520) (32768) (32768) t_153 = true := combine_splitY3 (by decide) c_149 c_152
private def t_154 : TwoVarTree := .skip
private theorem c_154 : checkTwoVarTree true (851968) (589824) (65536) (65536) (1015808) (491520) (32768) (32768) t_154 = true := by decide +kernel
private def t_155 : TwoVarTree := .splitX3 t_153 t_154
private theorem c_155 : checkTwoVarTree true (851968) (589824) (65536) (65536) (983040) (491520) (65536) (32768) t_155 = true := combine_splitX3 (by decide) c_153 c_154
private def t_156 : TwoVarTree := .skip
private theorem c_156 : checkTwoVarTree true (983040) (589824) (65536) (65536) (983040) (491520) (65536) (32768) t_156 = true := by decide +kernel
private def t_157 : TwoVarTree := .splitX2 t_155 t_156
private theorem c_157 : checkTwoVarTree true (917504) (589824) (131072) (65536) (983040) (491520) (65536) (32768) t_157 = true := combine_splitX2 (by decide) c_155 c_156
private def t_158 : TwoVarTree := .splitY3 t_138 t_157
private theorem c_158 : checkTwoVarTree true (917504) (589824) (131072) (65536) (983040) (458752) (65536) (65536) t_158 = true := combine_splitY3 (by decide) c_138 c_157
private def t_159 : TwoVarTree := .splitX3 t_103 t_158
private theorem c_159 : checkTwoVarTree true (917504) (589824) (131072) (65536) (917504) (458752) (131072) (65536) t_159 = true := combine_splitX3 (by decide) c_103 c_158
private def t_160 : TwoVarTree := (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨128,0⟩ ⟨99,-81⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨128,0⟩ ⟨99,-81⟩ ⟨0,0⟩ 1) (.splitY3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)))))
private theorem c_160 : checkTwoVarTree true (819200) (671744) (32768) (16384) (851968) (425984) (65536) (32768) t_160 = true := by decide +kernel
private def t_161 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨99,-81⟩ ⟨0,0⟩ 2)
private theorem c_161 : checkTwoVarTree true (819200) (671744) (32768) (16384) (819200) (491520) (32768) (32768) t_161 = true := by decide +kernel
private def t_162 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitY3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY3 (.splitX2 (.leaf ⟨64,0⟩ ⟨6,-5⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨64,0⟩ ⟨6,-5⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_162 : checkTwoVarTree true (819200) (671744) (32768) (16384) (884736) (491520) (32768) (32768) t_162 = true := by decide +kernel
private def t_163 : TwoVarTree := .splitX3 t_161 t_162
private theorem c_163 : checkTwoVarTree true (819200) (671744) (32768) (16384) (851968) (491520) (65536) (32768) t_163 = true := combine_splitX3 (by decide) c_161 c_162
private def t_164 : TwoVarTree := .splitY3 t_160 t_163
private theorem c_164 : checkTwoVarTree true (819200) (671744) (32768) (16384) (851968) (458752) (65536) (65536) t_164 = true := combine_splitY3 (by decide) c_160 c_163
private def t_165 : TwoVarTree := (.splitX3 (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 5) .skip))
private theorem c_165 : checkTwoVarTree true (819200) (704512) (32768) (16384) (851968) (425984) (65536) (32768) t_165 = true := by decide +kernel
private def t_166 : TwoVarTree := (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 4)
private theorem c_166 : checkTwoVarTree true (819200) (704512) (32768) (16384) (819200) (491520) (32768) (32768) t_166 = true := by decide +kernel
private def t_167 : TwoVarTree := (.splitX3 (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_167 : checkTwoVarTree true (819200) (704512) (32768) (16384) (884736) (475136) (32768) (16384) t_167 = true := by decide +kernel
private def t_168 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leafQ3 3)) .skip)))
private theorem c_168 : checkTwoVarTree true (819200) (704512) (32768) (16384) (884736) (507904) (32768) (16384) t_168 = true := by decide +kernel
private def t_169 : TwoVarTree := .splitY3 t_167 t_168
private theorem c_169 : checkTwoVarTree true (819200) (704512) (32768) (16384) (884736) (491520) (32768) (32768) t_169 = true := combine_splitY3 (by decide) c_167 c_168
private def t_170 : TwoVarTree := .splitX3 t_166 t_169
private theorem c_170 : checkTwoVarTree true (819200) (704512) (32768) (16384) (851968) (491520) (65536) (32768) t_170 = true := combine_splitX3 (by decide) c_166 c_169
private def t_171 : TwoVarTree := .splitY3 t_165 t_170
private theorem c_171 : checkTwoVarTree true (819200) (704512) (32768) (16384) (851968) (458752) (65536) (65536) t_171 = true := combine_splitY3 (by decide) c_165 c_170
private def t_172 : TwoVarTree := .splitY2 t_164 t_171
private theorem c_172 : checkTwoVarTree true (819200) (688128) (32768) (32768) (851968) (458752) (65536) (65536) t_172 = true := combine_splitY2 (by decide) c_164 c_171
private def t_173 : TwoVarTree := .skip
private theorem c_173 : checkTwoVarTree true (884736) (688128) (32768) (32768) (851968) (458752) (65536) (65536) t_173 = true := by decide +kernel
private def t_174 : TwoVarTree := .splitX2 t_172 t_173
private theorem c_174 : checkTwoVarTree true (851968) (688128) (65536) (32768) (851968) (458752) (65536) (65536) t_174 = true := combine_splitX2 (by decide) c_172 c_173
private def t_175 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 4) .skip)))
private theorem c_175 : checkTwoVarTree true (819200) (688128) (32768) (32768) (933888) (409600) (16384) (16384) t_175 = true := by decide +kernel
private def t_176 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip)))
private theorem c_176 : checkTwoVarTree true (819200) (688128) (32768) (32768) (966656) (409600) (16384) (16384) t_176 = true := by decide +kernel
private def t_177 : TwoVarTree := .splitX3 t_175 t_176
private theorem c_177 : checkTwoVarTree true (819200) (688128) (32768) (32768) (950272) (409600) (32768) (16384) t_177 = true := combine_splitX3 (by decide) c_175 c_176
private def t_178 : TwoVarTree := .skip
private theorem c_178 : checkTwoVarTree true (884736) (688128) (32768) (32768) (950272) (409600) (32768) (16384) t_178 = true := by decide +kernel
private def t_179 : TwoVarTree := .splitX2 t_177 t_178
private theorem c_179 : checkTwoVarTree true (851968) (688128) (65536) (32768) (950272) (409600) (32768) (16384) t_179 = true := combine_splitX2 (by decide) c_177 c_178
private def t_180 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leafQ3 4)) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leafQ3 3)) .skip)))
private theorem c_180 : checkTwoVarTree true (819200) (688128) (32768) (32768) (933888) (442368) (16384) (16384) t_180 = true := by decide +kernel
private def t_181 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨7,3⟩ ⟨0,0⟩ ⟨112,0⟩ 3) .skip) (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip)) (.splitY2 (.leaf ⟨7,3⟩ ⟨0,0⟩ ⟨112,0⟩ 6) (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip)))
private theorem c_181 : checkTwoVarTree true (819200) (688128) (32768) (32768) (966656) (442368) (16384) (16384) t_181 = true := by decide +kernel
private def t_182 : TwoVarTree := .splitX3 t_180 t_181
private theorem c_182 : checkTwoVarTree true (819200) (688128) (32768) (32768) (950272) (442368) (32768) (16384) t_182 = true := combine_splitX3 (by decide) c_180 c_181
private def t_183 : TwoVarTree := .skip
private theorem c_183 : checkTwoVarTree true (884736) (688128) (32768) (32768) (950272) (442368) (32768) (16384) t_183 = true := by decide +kernel
private def t_184 : TwoVarTree := .splitX2 t_182 t_183
private theorem c_184 : checkTwoVarTree true (851968) (688128) (65536) (32768) (950272) (442368) (32768) (16384) t_184 = true := combine_splitX2 (by decide) c_182 c_183
private def t_185 : TwoVarTree := .splitY3 t_179 t_184
private theorem c_185 : checkTwoVarTree true (851968) (688128) (65536) (32768) (950272) (425984) (32768) (32768) t_185 = true := combine_splitY3 (by decide) c_179 c_184
private def t_186 : TwoVarTree := .skip
private theorem c_186 : checkTwoVarTree true (851968) (688128) (65536) (32768) (1015808) (425984) (32768) (32768) t_186 = true := by decide +kernel
private def t_187 : TwoVarTree := .splitX3 t_185 t_186
private theorem c_187 : checkTwoVarTree true (851968) (688128) (65536) (32768) (983040) (425984) (65536) (32768) t_187 = true := combine_splitX3 (by decide) c_185 c_186
private def t_188 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip))) .skip) .skip)
private theorem c_188 : checkTwoVarTree true (851968) (688128) (65536) (32768) (950272) (475136) (32768) (16384) t_188 = true := by decide +kernel
private def t_189 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨11,-3⟩ ⟨160,0⟩ 4) .skip) (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip)) .skip) .skip) .skip)
private theorem c_189 : checkTwoVarTree true (851968) (688128) (65536) (32768) (950272) (507904) (32768) (16384) t_189 = true := by decide +kernel
private def t_190 : TwoVarTree := .splitY3 t_188 t_189
private theorem c_190 : checkTwoVarTree true (851968) (688128) (65536) (32768) (950272) (491520) (32768) (32768) t_190 = true := combine_splitY3 (by decide) c_188 c_189
private def t_191 : TwoVarTree := .skip
private theorem c_191 : checkTwoVarTree true (851968) (688128) (65536) (32768) (1015808) (491520) (32768) (32768) t_191 = true := by decide +kernel
private def t_192 : TwoVarTree := .splitX3 t_190 t_191
private theorem c_192 : checkTwoVarTree true (851968) (688128) (65536) (32768) (983040) (491520) (65536) (32768) t_192 = true := combine_splitX3 (by decide) c_190 c_191
private def t_193 : TwoVarTree := .splitY3 t_187 t_192
private theorem c_193 : checkTwoVarTree true (851968) (688128) (65536) (32768) (983040) (458752) (65536) (65536) t_193 = true := combine_splitY3 (by decide) c_187 c_192
private def t_194 : TwoVarTree := .splitX3 t_174 t_193
private theorem c_194 : checkTwoVarTree true (851968) (688128) (65536) (32768) (917504) (458752) (131072) (65536) t_194 = true := combine_splitX3 (by decide) c_174 c_193
private def t_195 : TwoVarTree := .skip
private theorem c_195 : checkTwoVarTree true (851968) (753664) (65536) (32768) (917504) (458752) (131072) (65536) t_195 = true := by decide +kernel
private def t_196 : TwoVarTree := .splitY2 t_194 t_195
private theorem c_196 : checkTwoVarTree true (851968) (720896) (65536) (65536) (917504) (458752) (131072) (65536) t_196 = true := combine_splitY2 (by decide) c_194 c_195
private def t_197 : TwoVarTree := .skip
private theorem c_197 : checkTwoVarTree true (983040) (720896) (65536) (65536) (917504) (458752) (131072) (65536) t_197 = true := by decide +kernel
private def t_198 : TwoVarTree := .splitX2 t_196 t_197
private theorem c_198 : checkTwoVarTree true (917504) (720896) (131072) (65536) (917504) (458752) (131072) (65536) t_198 = true := combine_splitX2 (by decide) c_196 c_197
private def t_199 : TwoVarTree := .splitY2 t_159 t_198
private theorem c_199 : checkTwoVarTree true (917504) (655360) (131072) (131072) (917504) (458752) (131072) (65536) t_199 = true := combine_splitY2 (by decide) c_159 c_198
private def t_200 : TwoVarTree := .splitX2 t_86 t_199
private theorem c_200 : checkTwoVarTree true (786432) (655360) (262144) (131072) (917504) (458752) (131072) (65536) t_200 = true := combine_splitX2 (by decide) c_86 c_199

def s3_tree_324 : TwoVarTree := t_200
theorem s3_cert_324 : checkTwoVarTree true (786432) (655360) (262144) (131072) (917504) (458752) (131072) (65536) s3_tree_324 = true := c_200

end DualSmale
