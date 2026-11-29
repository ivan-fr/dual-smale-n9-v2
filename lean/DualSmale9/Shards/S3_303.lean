import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip))
private theorem c_0 : checkTwoVarTree true (589824) (557056) (65536) (32768) (-360448) (819200) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨39,75⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_1 : checkTwoVarTree true (557056) (622592) (32768) (32768) (-360448) (819200) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitY2 (.leaf ⟨128,0⟩ ⟨70,-107⟩ ⟨0,0⟩ 4) (.leaf ⟨32,0⟩ ⟨17,-27⟩ ⟨0,0⟩ 3)))
private theorem c_2 : checkTwoVarTree true (622592) (606208) (32768) (16384) (-360448) (819200) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨42,65⟩ ⟨160,-12⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨32,79⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨33,52⟩ ⟨152,-12⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨33,38⟩ ⟨212,-16⟩ ⟨2,-5⟩ 3) (.leaf ⟨33,51⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.splitY2 (.leaf ⟨128,0⟩ ⟨67,-109⟩ ⟨0,0⟩ 3) (.leaf ⟨17,22⟩ ⟨180,-4⟩ ⟨1,-1⟩ 4)))
private theorem c_3 : checkTwoVarTree true (622592) (638976) (32768) (16384) (-360448) (819200) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (622592) (622592) (32768) (32768) (-360448) (819200) (32768) (32768) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (589824) (622592) (65536) (32768) (-360448) (819200) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitY2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-360448) (819200) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_7 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-294912) (819200) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-327680) (819200) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨7,10⟩ ⟨90,1⟩ ⟨0,-1⟩ 2))) (.splitX3 (.leaf ⟨17,24⟩ ⟨214,10⟩ ⟨1,-4⟩ 4) (.leaf ⟨16,25⟩ ⟨208,8⟩ ⟨1,-3⟩ 2))))) .skip)))
private theorem c_9 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-360448) (884736) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (589824) (557056) (65536) (32768) (-294912) (884736) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (557056) (622592) (32768) (32768) (-294912) (884736) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨75,-110⟩ ⟨-8,-13⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨21,31⟩ ⟨190,-4⟩ ⟨0,-2⟩ 2)) (.leaf ⟨16,25⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))
private theorem c_12 : checkTwoVarTree true (622592) (606208) (32768) (16384) (-294912) (868352) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨6,13⟩ ⟨36,3⟩ ⟨0,0⟩ 6))) (.splitX3 (.splitX2 .skip (.leaf ⟨96,0⟩ ⟨96,-159⟩ ⟨-10,-12⟩ 3)) (.leaf ⟨108,-2⟩ ⟨103,-184⟩ ⟨-8,-13⟩ 6))) (.splitY2 (.leaf ⟨19,24⟩ ⟨188,-12⟩ ⟨0,-3⟩ 4) (.splitX3 (.leaf ⟨5,7⟩ ⟨56,0⟩ ⟨0,-1⟩ 2) (.leaf ⟨10,10⟩ ⟨104,-12⟩ ⟨0,-1⟩ 2))))
private theorem c_13 : checkTwoVarTree true (622592) (638976) (32768) (16384) (-294912) (868352) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (622592) (622592) (32768) (32768) (-294912) (868352) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨7,16⟩ ⟨176,48⟩ ⟨1,-1⟩ 3))))))
private theorem c_15 : checkTwoVarTree true (622592) (622592) (32768) (32768) (-294912) (901120) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (622592) (622592) (32768) (32768) (-294912) (884736) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX2 t_11 t_16
private theorem c_17 : checkTwoVarTree true (589824) (622592) (65536) (32768) (-294912) (884736) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_11 c_16
private def t_18 : TwoVarTree := .splitY2 t_10 t_17
private theorem c_18 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-294912) (884736) (32768) (32768) t_18 = true := combine_splitY2 (by decide) c_10 c_17
private def t_19 : TwoVarTree := .splitX3 t_9 t_18
private theorem c_19 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-327680) (884736) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_9 c_18
private def t_20 : TwoVarTree := .splitY3 t_8 t_19
private theorem c_20 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-327680) (851968) (65536) (65536) t_20 = true := combine_splitY3 (by decide) c_8 c_19
private def t_21 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨76,-103⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨81,-99⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_21 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-327680) (819200) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 .skip (.leaf ⟨24,32⟩ ⟨140,0⟩ ⟨1,-2⟩ 2)) (.leaf ⟨22,21⟩ ⟨188,-16⟩ ⟨0,-2⟩ 3)))) .skip)
private theorem c_22 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-360448) (884736) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨34,47⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨32,0⟩ ⟨21,-24⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨79,-101⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨64,0⟩ ⟨39,-51⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.splitY3 (.leaf ⟨25,29⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨22,18⟩ ⟨156,-16⟩ ⟨0,-1⟩ 2) (.splitX3 .skip (.leaf ⟨11,19⟩ ⟨144,18⟩ ⟨0,-1⟩ 4))))))
private theorem c_23 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-294912) (884736) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-327680) (884736) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY3 t_21 t_24
private theorem c_25 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-327680) (851968) (65536) (65536) t_25 = true := combine_splitY3 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨90,-91⟩ ⟨0,0⟩ 7) (.leaf ⟨21,23⟩ ⟨78,8⟩ ⟨0,0⟩ 2))
private theorem c_26 : checkTwoVarTree true (753664) (540672) (32768) (16384) (-327680) (819200) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨69,-108⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨11,17⟩ ⟨112,20⟩ ⟨0,-1⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨9,7⟩ ⟨110,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨6,7⟩ ⟨64,0⟩ ⟨0,0⟩ 7))) (.splitY3 (.leaf ⟨11,8⟩ ⟨120,-4⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨5,8⟩ ⟨120,8⟩ ⟨0,-1⟩ 6) (.leaf ⟨6,7⟩ ⟨82,-6⟩ ⟨0,0⟩ 4)))))
private theorem c_27 : checkTwoVarTree true (753664) (540672) (32768) (16384) (-360448) (884736) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨17,19⟩ ⟨110,2⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨36,-53⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨44,-12⟩ ⟨97,-186⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨16,24⟩ ⟨184,10⟩ ⟨0,-1⟩ 3) (.leaf ⟨10,9⟩ ⟨88,0⟩ ⟨0,-1⟩ 2)))) (.splitY2 (.leaf ⟨13,14⟩ ⟨132,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,8⟩ ⟨120,-8⟩ ⟨0,0⟩ 3)))
private theorem c_28 : checkTwoVarTree true (753664) (540672) (32768) (16384) (-294912) (884736) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (753664) (540672) (32768) (16384) (-327680) (884736) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY3 t_26 t_29
private theorem c_30 : checkTwoVarTree true (753664) (540672) (32768) (16384) (-327680) (851968) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨87,-93⟩ ⟨0,0⟩ 4) (.leaf ⟨70,0⟩ ⟨148,-141⟩ ⟨0,0⟩ 2))
private theorem c_31 : checkTwoVarTree true (753664) (573440) (32768) (16384) (-327680) (819200) (65536) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨15,16⟩ ⟨130,0⟩ ⟨0,-1⟩ 2) (.splitX3 .skip (.leaf ⟨4,7⟩ ⟨48,8⟩ ⟨0,-1⟩ 4))) (.splitY3 (.leaf ⟨15,15⟩ ⟨146,-18⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨15,21⟩ ⟨214,14⟩ ⟨-1,-4⟩ 2)) (.leaf ⟨16,21⟩ ⟨204,16⟩ ⟨0,-3⟩ 2)))) (.splitY2 (.leaf ⟨10,16⟩ ⟨162,18⟩ ⟨0,-1⟩ 4) (.leaf ⟨4,4⟩ ⟨64,-7⟩ ⟨0,0⟩ 7)))
private theorem c_32 : checkTwoVarTree true (753664) (573440) (32768) (16384) (-360448) (884736) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨16,17⟩ ⟨116,2⟩ ⟨0,0⟩ 2) (.leaf ⟨9,10⟩ ⟨88,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨11,11⟩ ⟨128,6⟩ ⟨0,-1⟩ 3)) (.leaf ⟨11,10⟩ ⟨124,4⟩ ⟨0,0⟩ 3))
private theorem c_33 : checkTwoVarTree true (753664) (573440) (32768) (16384) (-294912) (884736) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (753664) (573440) (32768) (16384) (-327680) (884736) (65536) (32768) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY3 t_31 t_34
private theorem c_35 : checkTwoVarTree true (753664) (573440) (32768) (16384) (-327680) (851968) (65536) (65536) t_35 = true := combine_splitY3 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .splitY2 t_30 t_35
private theorem c_36 : checkTwoVarTree true (753664) (557056) (32768) (32768) (-327680) (851968) (65536) (65536) t_36 = true := combine_splitY2 (by decide) c_30 c_35
private def t_37 : TwoVarTree := .splitX2 t_25 t_36
private theorem c_37 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-327680) (851968) (65536) (65536) t_37 = true := combine_splitX2 (by decide) c_25 c_36
private def t_38 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨74,-105⟩ ⟨0,0⟩ 3) (.leaf ⟨21,23⟩ ⟨144,0⟩ ⟨0,-1⟩ 2)) (.leaf ⟨128,0⟩ ⟨77,-102⟩ ⟨0,0⟩ 3))
private theorem c_38 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-327680) (819200) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨25,28⟩ ⟨140,-12⟩ ⟨0,-4⟩ 3)) (.splitX3 (.leaf ⟨22,27⟩ ⟨200,-6⟩ ⟨0,-4⟩ 3) (.leaf ⟨23,26⟩ ⟨138,-12⟩ ⟨0,-4⟩ 2))) .skip) (.splitY2 (.splitY3 (.leaf ⟨14,16⟩ ⟨160,0⟩ ⟨0,-1⟩ 5) .skip) (.splitY3 (.leaf ⟨7,19⟩ ⟨144,48⟩ ⟨0,-1⟩ 4) (.splitX3 .skip (.leaf ⟨15,17⟩ ⟨208,-4⟩ ⟨1,-2⟩ 2)))))
private theorem c_39 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-360448) (884736) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,10⟩ ⟨52,0⟩ ⟨0,-1⟩ 3) .skip) (.splitY3 (.leaf ⟨10,13⟩ ⟨96,0⟩ ⟨0,-1⟩ 2) (.splitX3 .skip (.leaf ⟨15,18⟩ ⟨158,-4⟩ ⟨0,-2⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨16,17⟩ ⟨148,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨11,18⟩ ⟨156,12⟩ ⟨0,-1⟩ 4) (.leaf ⟨7,7⟩ ⟨72,0⟩ ⟨0,-1⟩ 2))) (.leaf ⟨6,13⟩ ⟨110,32⟩ ⟨0,-1⟩ 4)))
private theorem c_40 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-294912) (884736) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-327680) (884736) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitY3 t_38 t_41
private theorem c_42 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-327680) (851968) (65536) (65536) t_42 = true := combine_splitY3 (by decide) c_38 c_41
private def t_43 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨12,15⟩ ⟨108,4⟩ ⟨0,-1⟩ 3) (.leaf ⟨15,20⟩ ⟨164,18⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨37,-52⟩ ⟨0,0⟩ 2))
private theorem c_43 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-327680) (819200) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨19,24⟩ ⟨204,8⟩ ⟨0,-4⟩ 2) (.leaf ⟨9,11⟩ ⟨118,2⟩ ⟨0,-1⟩ 2)) .skip) (.splitY3 (.leaf ⟨5,11⟩ ⟨98,20⟩ ⟨0,-1⟩ 3) (.splitX3 .skip (.leaf ⟨7,21⟩ ⟨206,58⟩ ⟨0,-3⟩ 4)))) (.splitY2 (.splitY3 (.leaf ⟨10,13⟩ ⟨128,6⟩ ⟨0,-1⟩ 2) (.leaf ⟨10,17⟩ ⟨216,22⟩ ⟨1,-2⟩ 4)) (.splitY3 (.leaf ⟨9,13⟩ ⟨144,20⟩ ⟨0,-1⟩ 2) (.leaf ⟨9,11⟩ ⟨156,-4⟩ ⟨0,-2⟩ 3))))
private theorem c_44 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-360448) (884736) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨13,19⟩ ⟨152,8⟩ ⟨1,-1⟩ 2) (.splitX3 (.leaf ⟨10,23⟩ ⟨178,32⟩ ⟨1,-3⟩ 3) (.leaf ⟨8,21⟩ ⟨196,60⟩ ⟨1,-1⟩ 4))) (.splitY3 (.leaf ⟨15,18⟩ ⟨164,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨12,17⟩ ⟨200,12⟩ ⟨1,-2⟩ 3))) (.splitY2 (.leaf ⟨10,13⟩ ⟨136,4⟩ ⟨0,-1⟩ 2) (.leaf ⟨7,9⟩ ⟨108,0⟩ ⟨0,0⟩ 6)))
private theorem c_45 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-294912) (884736) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-327680) (884736) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-327680) (851968) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := .splitY2 t_42 t_47
private theorem c_48 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-327680) (851968) (65536) (65536) t_48 = true := combine_splitY2 (by decide) c_42 c_47
private def t_49 : TwoVarTree := (.splitX3 (.leaf ⟨11,9⟩ ⟨74,0⟩ ⟨0,0⟩ 3) (.leaf ⟨23,21⟩ ⟨110,0⟩ ⟨0,0⟩ 2))
private theorem c_49 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-327680) (819200) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,4⟩ ⟨49,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨14,22⟩ ⟨212,20⟩ ⟨-1,-4⟩ 3) (.leaf ⟨7,11⟩ ⟨116,16⟩ ⟨0,-1⟩ 2))) (.leaf ⟨6,12⟩ ⟨144,34⟩ ⟨0,-1⟩ 3)) (.leaf ⟨5,9⟩ ⟨124,32⟩ ⟨0,0⟩ 6)) (.splitX2 (.splitY2 (.leaf ⟨4,4⟩ ⟨51,0⟩ ⟨0,0⟩ 5) (.leaf ⟨8,9⟩ ⟨100,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨11,9⟩ ⟨120,0⟩ ⟨0,0⟩ 2)))
private theorem c_50 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-327680) (884736) (65536) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-327680) (851968) (65536) (65536) t_51 = true := combine_splitY3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY3 (.leaf ⟨11,9⟩ ⟨80,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨8,9⟩ ⟨176,16⟩ ⟨0,-1⟩ 3) (.leaf ⟨8,9⟩ ⟨144,-8⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,10⟩ ⟨136,52⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨11,9⟩ ⟨128,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨11,9⟩ ⟨124,0⟩ ⟨0,0⟩ 2))))
private theorem c_52 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-327680) (851968) (65536) (65536) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-327680) (851968) (65536) (65536) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX2 t_48 t_53
private theorem c_54 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-327680) (851968) (65536) (65536) t_54 = true := combine_splitX2 (by decide) c_48 c_53
private def t_55 : TwoVarTree := .splitY2 t_37 t_54
private theorem c_55 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-327680) (851968) (65536) (65536) t_55 = true := combine_splitY2 (by decide) c_37 c_54
private def t_56 : TwoVarTree := .splitX2 t_20 t_55
private theorem c_56 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-327680) (851968) (65536) (65536) t_56 = true := combine_splitX2 (by decide) c_20 c_55
private def t_57 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨45,-120⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨23,-60⟩ ⟨0,0⟩ 5)))) (.splitY2 (.splitY3 (.leaf ⟨80,0⟩ ⟨68,-153⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨112,8⟩ ⟨85,-155⟩ ⟨-9,-12⟩ 4))) (.splitY3 (.leaf ⟨11,29⟩ ⟨84,8⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨17,37⟩ ⟨218,12⟩ ⟨3,-4⟩ 2) (.leaf ⟨11,22⟩ ⟨202,16⟩ ⟨0,-3⟩ 2)) (.leaf ⟨9,18⟩ ⟨176,32⟩ ⟨1,-2⟩ 4)))))
private theorem c_57 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-360448) (819200) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX2 (.splitY2 .skip (.leaf ⟨21,85⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨53,-116⟩ ⟨0,0⟩ 3))
private theorem c_58 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-294912) (819200) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-327680) (819200) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨80,0⟩ ⟨59,-169⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨13,16⟩ ⟨78,-16⟩ ⟨0,-4⟩ 2)) (.leaf ⟨32,0⟩ ⟨11,-30⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨4,9⟩ ⟨78,2⟩ ⟨0,-1⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨12,27⟩ ⟨218,4⟩ ⟨2,-5⟩ 2) (.leaf ⟨6,16⟩ ⟨184,44⟩ ⟨1,-3⟩ 2)) (.leaf ⟨23,58⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_60 : checkTwoVarTree true (540672) (704512) (16384) (16384) (-360448) (819200) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,10⟩ ⟨108,-4⟩ ⟨0,-1⟩ 2) (.splitX3 (.leaf ⟨8,18⟩ ⟨184,28⟩ ⟨0,-3⟩ 3) (.leaf ⟨4,5⟩ ⟨60,0⟩ ⟨0,-1⟩ 2))) (.splitY3 (.leaf ⟨8,11⟩ ⟨128,0⟩ ⟨0,-1⟩ 2) (.splitX3 (.leaf ⟨4,7⟩ ⟨96,4⟩ ⟨0,-1⟩ 3) (.leaf ⟨9,11⟩ ⟨176,-16⟩ ⟨0,-1⟩ 3))))
private theorem c_61 : checkTwoVarTree true (573440) (704512) (16384) (16384) (-360448) (819200) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-360448) (819200) (32768) (32768) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨13,28⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨32,0⟩ ⟨11,-30⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨51,-118⟩ ⟨0,0⟩ 2))
private theorem c_63 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-294912) (819200) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-327680) (819200) (65536) (32768) t_64 = true := combine_splitX3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitY2 t_59 t_64
private theorem c_65 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-327680) (819200) (65536) (32768) t_65 = true := combine_splitY2 (by decide) c_59 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨19,32⟩ ⟨178,16⟩ ⟨1,-2⟩ 2) (.leaf ⟨30,53⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨17,22⟩ ⟨208,-12⟩ ⟨1,-2⟩ 3)) (.leaf ⟨9,12⟩ ⟨106,0⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨128,0⟩ ⟨59,-114⟩ ⟨0,0⟩ 2) (.leaf ⟨13,18⟩ ⟨160,16⟩ ⟨0,0⟩ 5)))
private theorem c_66 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-327680) (819200) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨13,20⟩ ⟨204,8⟩ ⟨1,-2⟩ 4) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,-1⟩ 2)) (.splitX2 (.leaf ⟨13,21⟩ ⟨192,8⟩ ⟨0,0⟩ 7) (.leaf ⟨5,5⟩ ⟨60,-4⟩ ⟨0,0⟩ 2)))
private theorem c_67 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-327680) (819200) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-327680) (819200) (65536) (32768) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitX2 t_65 t_68
private theorem c_69 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-327680) (819200) (65536) (32768) t_69 = true := combine_splitX2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨6,11⟩ ⟨212,38⟩ ⟨1,-2⟩ 4))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨7,18⟩ ⟨210,36⟩ ⟨2,-3⟩ 6) (.splitX2 (.leaf ⟨5,16⟩ ⟨200,40⟩ ⟨0,-4⟩ 2) (.leaf ⟨7,11⟩ ⟨176,4⟩ ⟨1,-2⟩ 2)))))) .skip)
private theorem c_70 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-360448) (884736) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨11,22⟩ ⟨210,18⟩ ⟨1,-3⟩ 4)) (.splitX3 (.leaf ⟨12,16⟩ ⟨216,6⟩ ⟨1,-3⟩ 4) (.leaf ⟨8,18⟩ ⟨176,36⟩ ⟨1,-3⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨9,12⟩ ⟨68,-14⟩ ⟨0,-2⟩ 3) (.leaf ⟨5,8⟩ ⟨88,12⟩ ⟨0,-1⟩ 3)) (.leaf ⟨5,7⟩ ⟨96,2⟩ ⟨0,-1⟩ 3)))
private theorem c_71 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-360448) (868352) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨7,18⟩ ⟨214,48⟩ ⟨1,-3⟩ 4) (.leaf ⟨7,13⟩ ⟨200,24⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨11,16⟩ ⟨208,0⟩ ⟨1,-2⟩ 2) (.leaf ⟨5,10⟩ ⟨160,32⟩ ⟨0,-1⟩ 3)))
private theorem c_72 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-360448) (868352) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-360448) (868352) (32768) (16384) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨7,12⟩ ⟨210,6⟩ ⟨1,-2⟩ 4) (.leaf ⟨5,11⟩ ⟨212,32⟩ ⟨1,-2⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨8,14⟩ ⟨212,10⟩ ⟨1,-2⟩ 7))) (.splitX2 (.splitY2 .skip (.leaf ⟨8,13⟩ ⟨218,18⟩ ⟨2,-3⟩ 3)) (.leaf ⟨4,14⟩ ⟨192,64⟩ ⟨1,-2⟩ 4))))
private theorem c_74 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-360448) (901120) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-360448) (884736) (32768) (32768) t_75 = true := combine_splitY3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitX2 t_70 t_75
private theorem c_76 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-360448) (884736) (32768) (32768) t_76 = true := combine_splitX2 (by decide) c_70 c_75
private def t_77 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨96,0⟩ ⟨101,-191⟩ ⟨-8,-13⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨8,18⟩ ⟨184,26⟩ ⟨1,-3⟩ 2)) (.splitX2 (.leaf ⟨14,18⟩ ⟨200,-20⟩ ⟨1,-4⟩ 2) (.leaf ⟨8,11⟩ ⟨128,2⟩ ⟨1,-2⟩ 2)))))
private theorem c_77 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-294912) (868352) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨3,12⟩ ⟨132,32⟩ ⟨1,-2⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨6,8⟩ ⟨130,-14⟩ ⟨1,-2⟩ 3)) (.leaf ⟨14,33⟩ ⟨218,4⟩ ⟨4,-7⟩ 4))) (.splitY2 (.splitX3 (.leaf ⟨11,19⟩ ⟨212,-8⟩ ⟨2,-3⟩ 4) (.leaf ⟨9,14⟩ ⟨164,-12⟩ ⟨0,-3⟩ 2)) (.leaf ⟨9,12⟩ ⟨176,-16⟩ ⟨0,-3⟩ 3)))
private theorem c_78 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-294912) (868352) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-294912) (868352) (32768) (16384) t_79 = true := combine_splitY2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨8,8⟩ ⟨200,-32⟩ ⟨1,-3⟩ 3))))))
private theorem c_80 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-294912) (901120) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-294912) (884736) (32768) (32768) t_81 = true := combine_splitY3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨9,18⟩ ⟨168,36⟩ ⟨1,-3⟩ 2) (.leaf ⟨14,18⟩ ⟨218,0⟩ ⟨1,-2⟩ 2)) (.leaf ⟨19,21⟩ ⟨216,-20⟩ ⟨2,-3⟩ 3)) (.leaf ⟨5,5⟩ ⟨72,-8⟩ ⟨0,-1⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨6,15⟩ ⟨208,36⟩ ⟨1,-2⟩ 3)))))
private theorem c_82 : checkTwoVarTree true (606208) (671744) (16384) (16384) (-294912) (884736) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨10,10⟩ ⟨132,-8⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨5,8⟩ ⟨94,10⟩ ⟨0,-2⟩ 5) (.leaf ⟨9,18⟩ ⟨202,32⟩ ⟨2,-2⟩ 3))) (.splitY3 (.leaf ⟨10,10⟩ ⟨136,-16⟩ ⟨0,-1⟩ 2) (.splitX3 (.leaf ⟨7,16⟩ ⟨204,40⟩ ⟨1,-2⟩ 3) (.leaf ⟨5,6⟩ ⟨92,0⟩ ⟨0,-1⟩ 2))))
private theorem c_83 : checkTwoVarTree true (638976) (671744) (16384) (16384) (-294912) (884736) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-294912) (884736) (32768) (32768) t_84 = true := combine_splitX2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,14⟩ ⟨180,14⟩ ⟨1,-2⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨5,13⟩ ⟨214,44⟩ ⟨1,-2⟩ 3)) (.splitX2 (.leaf ⟨7,13⟩ ⟨202,28⟩ ⟨1,-2⟩ 3) (.leaf ⟨5,10⟩ ⟨146,24⟩ ⟨1,-1⟩ 3)))) (.splitY3 (.leaf ⟨9,10⟩ ⟨168,-16⟩ ⟨1,-1⟩ 4) (.splitX3 (.leaf ⟨10,9⟩ ⟨208,-56⟩ ⟨1,-3⟩ 3) (.leaf ⟨4,6⟩ ⟨112,0⟩ ⟨0,-1⟩ 3))))
private theorem c_85 : checkTwoVarTree true (606208) (704512) (16384) (16384) (-294912) (884736) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,5⟩ ⟨58,6⟩ ⟨0,0⟩ 3) (.leaf ⟨4,8⟩ ⟨114,16⟩ ⟨0,-1⟩ 3)) (.leaf ⟨5,8⟩ ⟨144,16⟩ ⟨0,-1⟩ 3))
private theorem c_86 : checkTwoVarTree true (638976) (704512) (16384) (16384) (-294912) (884736) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-294912) (884736) (32768) (32768) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitY2 t_84 t_87
private theorem c_88 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-294912) (884736) (32768) (32768) t_88 = true := combine_splitY2 (by decide) c_84 c_87
private def t_89 : TwoVarTree := .splitX2 t_81 t_88
private theorem c_89 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-294912) (884736) (32768) (32768) t_89 = true := combine_splitX2 (by decide) c_81 c_88
private def t_90 : TwoVarTree := .splitX3 t_76 t_89
private theorem c_90 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-327680) (884736) (65536) (32768) t_90 = true := combine_splitX3 (by decide) c_76 c_89
private def t_91 : TwoVarTree := .splitY3 t_69 t_90
private theorem c_91 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-327680) (851968) (65536) (65536) t_91 = true := combine_splitY3 (by decide) c_69 c_90
private def t_92 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨8,11⟩ ⟨160,-16⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨9,24⟩ ⟨218,8⟩ ⟨2,-4⟩ 2) (.leaf ⟨4,5⟩ ⟨84,-16⟩ ⟨0,-1⟩ 3))) (.splitY3 (.leaf ⟨8,11⟩ ⟨176,-16⟩ ⟨0,-1⟩ 2) (.leaf ⟨6,19⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨10,15⟩ ⟨200,0⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-48⟩ ⟨0,-1⟩ 5)))
private theorem c_92 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-360448) (819200) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨42,-121⟩ ⟨0,0⟩ 4) (.leaf ⟨6,11⟩ ⟨144,16⟩ ⟨1,-1⟩ 4))
private theorem c_93 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-294912) (819200) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-327680) (819200) (65536) (32768) t_94 = true := combine_splitX3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨7,17⟩ ⟨212,0⟩ ⟨2,-3⟩ 4) (.leaf ⟨6,9⟩ ⟨162,-22⟩ ⟨0,-2⟩ 3))) (.splitX3 (.leaf ⟨5,10⟩ ⟨154,-6⟩ ⟨1,-3⟩ 3) (.leaf ⟨6,12⟩ ⟨212,8⟩ ⟨1,-4⟩ 2)))
private theorem c_95 : checkTwoVarTree true (540672) (737280) (16384) (16384) (-360448) (868352) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨2,16⟩ ⟨208,78⟩ ⟨1,-2⟩ 4) (.leaf ⟨7,11⟩ ⟨208,-12⟩ ⟨1,-2⟩ 2)) (.leaf ⟨8,9⟩ ⟨212,-16⟩ ⟨1,-2⟩ 5)) (.splitX3 (.leaf ⟨7,8⟩ ⟨212,4⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨144,-24⟩ ⟨0,-1⟩ 5)))
private theorem c_96 : checkTwoVarTree true (573440) (737280) (16384) (16384) (-360448) (868352) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-360448) (868352) (32768) (16384) t_97 = true := combine_splitX2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨4,9⟩ ⟨204,44⟩ ⟨1,-3⟩ 3)) .skip)) (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨5,11⟩ ⟨204,32⟩ ⟨2,-3⟩ 2)) (.leaf ⟨6,7⟩ ⟨212,16⟩ ⟨1,-3⟩ 5))))
private theorem c_98 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-360448) (901120) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY3 t_97 t_98
private theorem c_99 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-360448) (884736) (32768) (32768) t_99 = true := combine_splitY3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨7,12⟩ ⟨212,8⟩ ⟨1,-3⟩ 3) (.leaf ⟨9,8⟩ ⟨184,-38⟩ ⟨0,-3⟩ 2)) (.leaf ⟨10,9⟩ ⟨200,-38⟩ ⟨0,-3⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨11,14⟩ ⟨218,-28⟩ ⟨3,-5⟩ 4))))
private theorem c_100 : checkTwoVarTree true (540672) (729088) (16384) (8192) (-294912) (884736) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨4,11⟩ ⟨208,56⟩ ⟨2,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨4,12⟩ ⟨218,34⟩ ⟨3,-4⟩ 2)) (.splitX2 (.leaf ⟨6,8⟩ ⟨212,-12⟩ ⟨1,-4⟩ 4) (.leaf ⟨5,7⟩ ⟨170,12⟩ ⟨2,-3⟩ 3))))
private theorem c_101 : checkTwoVarTree true (540672) (745472) (16384) (8192) (-294912) (884736) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (540672) (737280) (16384) (16384) (-294912) (884736) (32768) (32768) t_102 = true := combine_splitY2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨10,13⟩ ⟨212,-16⟩ ⟨2,-3⟩ 4) (.splitX3 (.leaf ⟨7,12⟩ ⟨218,40⟩ ⟨3,-4⟩ 3) (.splitX2 (.leaf ⟨7,8⟩ ⟨200,-16⟩ ⟨1,-3⟩ 3) (.leaf ⟨5,6⟩ ⟨136,-4⟩ ⟨1,-2⟩ 2)))) (.splitY3 (.leaf ⟨5,11⟩ ⟨184,32⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨7,8⟩ ⟨208,-32⟩ ⟨0,-3⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨52,-24⟩ ⟨0,-1⟩ 3) (.leaf ⟨5,8⟩ ⟨200,24⟩ ⟨1,-2⟩ 2)))))
private theorem c_103 : checkTwoVarTree true (573440) (737280) (16384) (16384) (-294912) (884736) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-294912) (884736) (32768) (32768) t_104 = true := combine_splitX2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitX3 t_99 t_104
private theorem c_105 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-327680) (884736) (65536) (32768) t_105 = true := combine_splitX3 (by decide) c_99 c_104
private def t_106 : TwoVarTree := .splitY3 t_94 t_105
private theorem c_106 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-327680) (851968) (65536) (65536) t_106 = true := combine_splitY3 (by decide) c_94 c_105
private def t_107 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨10,9⟩ ⟨206,-40⟩ ⟨1,-2⟩ 6) (.leaf ⟨5,7⟩ ⟨200,4⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨192,-72⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leaf ⟨5,11⟩ ⟨160,16⟩ ⟨0,0⟩ 4) (.leaf ⟨9,10⟩ ⟨200,-16⟩ ⟨0,0⟩ 2)))
private theorem c_107 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-327680) (819200) (65536) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,8⟩ ⟨154,-10⟩ ⟨1,-3⟩ 3) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨4,7⟩ ⟨212,12⟩ ⟨2,-3⟩ 3)))) (.splitY3 (.splitX3 (.leaf ⟨3,4⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨5,5⟩ ⟨184,-24⟩ ⟨1,-2⟩ 3)) (.splitX3 (.leaf ⟨5,10⟩ ⟨218,6⟩ ⟨3,-4⟩ 4) (.leaf ⟨3,6⟩ ⟨214,62⟩ ⟨2,-3⟩ 4))))
private theorem c_108 : checkTwoVarTree true (540672) (770048) (16384) (16384) (-360448) (884736) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,11⟩ ⟨188,24⟩ ⟨1,-1⟩ 5) (.splitX3 (.leaf ⟨4,9⟩ ⟨218,20⟩ ⟨2,-3⟩ 3) (.leaf ⟨7,6⟩ ⟨202,-44⟩ ⟨0,-3⟩ 3))) (.splitY3 (.leaf ⟨8,7⟩ ⟨214,-16⟩ ⟨1,-3⟩ 2) (.splitX3 (.leaf ⟨3,6⟩ ⟨214,8⟩ ⟨1,-2⟩ 3) (.leaf ⟨3,5⟩ ⟨148,0⟩ ⟨1,-2⟩ 2))))
private theorem c_109 : checkTwoVarTree true (573440) (770048) (16384) (16384) (-360448) (884736) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX2 t_108 t_109
private theorem c_110 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-360448) (884736) (32768) (32768) t_110 = true := combine_splitX2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨3,7⟩ ⟨192,0⟩ ⟨1,-3⟩ 3) (.leaf ⟨5,6⟩ ⟨184,-32⟩ ⟨1,-3⟩ 2)) (.splitX2 (.leaf ⟨1,2⟩ ⟨72,-8⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨1,-2⟩ 3)))) (.splitY3 (.leaf ⟨5,7⟩ ⟨200,0⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨3,4⟩ ⟨144,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨1,-2⟩ 4))))
private theorem c_111 : checkTwoVarTree true (540672) (770048) (16384) (16384) (-294912) (884736) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨6,11⟩ ⟨152,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨6,7⟩ ⟨212,8⟩ ⟨1,-2⟩ 3) (.leaf ⟨3,5⟩ ⟨136,0⟩ ⟨0,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 5))
private theorem c_112 : checkTwoVarTree true (573440) (770048) (16384) (16384) (-294912) (884736) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-294912) (884736) (32768) (32768) t_113 = true := combine_splitX2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .splitX3 t_110 t_113
private theorem c_114 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-327680) (884736) (65536) (32768) t_114 = true := combine_splitX3 (by decide) c_110 c_113
private def t_115 : TwoVarTree := .splitY3 t_107 t_114
private theorem c_115 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-327680) (851968) (65536) (65536) t_115 = true := combine_splitY3 (by decide) c_107 c_114
private def t_116 : TwoVarTree := .splitY2 t_106 t_115
private theorem c_116 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-327680) (851968) (65536) (65536) t_116 = true := combine_splitY2 (by decide) c_106 c_115
private def t_117 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨9,11⟩ ⟨176,0⟩ ⟨0,-1⟩ 2) (.leaf ⟨10,11⟩ ⟨184,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨9,11⟩ ⟨144,0⟩ ⟨0,0⟩ 7))
private theorem c_117 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-327680) (819200) (65536) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,6⟩ ⟨144,12⟩ ⟨0,-1⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨3,11⟩ ⟨212,72⟩ ⟨2,-1⟩ 3)) (.leaf ⟨7,11⟩ ⟨214,-8⟩ ⟨0,-3⟩ 2))) (.leaf ⟨4,10⟩ ⟨200,60⟩ ⟨1,-2⟩ 7)) (.splitY2 (.leaf ⟨5,10⟩ ⟨192,32⟩ ⟨1,-1⟩ 5) (.leaf ⟨3,5⟩ ⟨136,16⟩ ⟨0,-1⟩ 2)))
private theorem c_118 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-360448) (884736) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,7⟩ ⟨112,6⟩ ⟨0,-1⟩ 2) (.leaf ⟨3,6⟩ ⟨128,16⟩ ⟨0,-1⟩ 7)) (.leaf ⟨3,5⟩ ⟨112,0⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨7,10⟩ ⟨134,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨31,-1⟩ ⟨0,0⟩ 3)))
private theorem c_119 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-294912) (884736) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-327680) (884736) (65536) (32768) t_120 = true := combine_splitX3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitY3 t_117 t_120
private theorem c_121 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-327680) (851968) (65536) (65536) t_121 = true := combine_splitY3 (by decide) c_117 c_120
private def t_122 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨9,11⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,6⟩ ⟨160,48⟩ ⟨1,-1⟩ 5) (.splitY3 (.leaf ⟨1,1⟩ ⟨33,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨1,-1⟩ 4))) (.leaf ⟨0,0⟩ ⟨176,-72⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 8) (.leaf ⟨7,7⟩ ⟨200,-24⟩ ⟨0,0⟩ 2))))
private theorem c_122 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-327680) (851968) (65536) (65536) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitY2 t_121 t_122
private theorem c_123 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-327680) (851968) (65536) (65536) t_123 = true := combine_splitY2 (by decide) c_121 c_122
private def t_124 : TwoVarTree := .splitX2 t_116 t_123
private theorem c_124 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-327680) (851968) (65536) (65536) t_124 = true := combine_splitX2 (by decide) c_116 c_123
private def t_125 : TwoVarTree := .splitY2 t_91 t_124
private theorem c_125 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-327680) (851968) (65536) (65536) t_125 = true := combine_splitY2 (by decide) c_91 c_124
private def t_126 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨7,10⟩ ⟨104,16⟩ ⟨0,0⟩ 5) (.leaf ⟨5,5⟩ ⟨54,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,5⟩ ⟨43,0⟩ ⟨0,0⟩ 3))
private theorem c_126 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-327680) (819200) (65536) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨10,10⟩ ⟨148,-8⟩ ⟨0,-1⟩ 3) (.leaf ⟨10,13⟩ ⟨212,2⟩ ⟨1,-2⟩ 4)) (.splitY3 (.leaf ⟨10,10⟩ ⟨146,-16⟩ ⟨0,-1⟩ 2) (.leaf ⟨5,15⟩ ⟨202,50⟩ ⟨1,-1⟩ 5))) (.splitY2 (.leaf ⟨5,8⟩ ⟨160,32⟩ ⟨0,-1⟩ 3) (.leaf ⟨8,9⟩ ⟨116,-18⟩ ⟨0,0⟩ 8)))
private theorem c_127 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-360448) (884736) (32768) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨10,10⟩ ⟨144,-16⟩ ⟨0,-1⟩ 3) (.leaf ⟨14,8⟩ ⟨188,-64⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 6))
private theorem c_128 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-294912) (884736) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitX3 t_127 t_128
private theorem c_129 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-327680) (884736) (65536) (32768) t_129 = true := combine_splitX3 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .splitY3 t_126 t_129
private theorem c_130 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-327680) (851968) (65536) (65536) t_130 = true := combine_splitY3 (by decide) c_126 c_129
private def t_131 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,5⟩ ⟨48,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨9,16⟩ ⟨164,-12⟩ ⟨0,-2⟩ 3) (.leaf ⟨3,5⟩ ⟨148,24⟩ ⟨0,-1⟩ 3)) (.leaf ⟨7,10⟩ ⟨184,24⟩ ⟨0,0⟩ 7)) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-72⟩ ⟨0,-1⟩ 5) (.leaf ⟨2,7⟩ ⟨80,48⟩ ⟨0,0⟩ 2))))
private theorem c_131 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-327680) (851968) (65536) (65536) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := .splitY2 t_130 t_131
private theorem c_132 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-327680) (851968) (65536) (65536) t_132 = true := combine_splitY2 (by decide) c_130 c_131
private def t_133 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,10⟩ ⟨88,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨5,8⟩ ⟨160,32⟩ ⟨0,0⟩ 4) (.leaf ⟨5,6⟩ ⟨144,32⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,10⟩ ⟨144,0⟩ ⟨0,0⟩ 8))) (.splitY3 (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,7⟩ ⟨176,48⟩ ⟨0,0⟩ 4) (.leaf ⟨11,10⟩ ⟨160,0⟩ ⟨0,0⟩ 2))))
private theorem c_133 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-327680) (851968) (65536) (65536) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := .splitX2 t_132 t_133
private theorem c_134 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-327680) (851968) (65536) (65536) t_134 = true := combine_splitX2 (by decide) c_132 c_133
private def t_135 : TwoVarTree := (.splitY3 (.leaf ⟨10,11⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 5) (.leaf ⟨4,7⟩ ⟨176,48⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 3) (.leaf ⟨12,7⟩ ⟨184,-40⟩ ⟨0,0⟩ 2))))
private theorem c_135 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-327680) (851968) (65536) (65536) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := (.splitY3 (.leaf ⟨10,11⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨3,7⟩ ⟨176,56⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,3⟩ ⟨184,-68⟩ ⟨0,0⟩ 3)))
private theorem c_136 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-327680) (851968) (65536) (65536) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := .splitY2 t_135 t_136
private theorem c_137 : checkTwoVarTree true (688128) (753664) (32768) (32768) (-327680) (851968) (65536) (65536) t_137 = true := combine_splitY2 (by decide) c_135 c_136
private def t_138 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 1) (.leaf ⟨8,3⟩ ⟨176,-68⟩ ⟨0,0⟩ 3)) (.leaf ⟨6,3⟩ ⟨184,-64⟩ ⟨0,0⟩ 2))
private theorem c_138 : checkTwoVarTree true (753664) (753664) (32768) (32768) (-327680) (851968) (65536) (65536) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitX2 t_137 t_138
private theorem c_139 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-327680) (851968) (65536) (65536) t_139 = true := combine_splitX2 (by decide) c_137 c_138
private def t_140 : TwoVarTree := .splitY2 t_134 t_139
private theorem c_140 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-327680) (851968) (65536) (65536) t_140 = true := combine_splitY2 (by decide) c_134 c_139
private def t_141 : TwoVarTree := .splitX2 t_125 t_140
private theorem c_141 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-327680) (851968) (65536) (65536) t_141 = true := combine_splitX2 (by decide) c_125 c_140
private def t_142 : TwoVarTree := .splitY2 t_56 t_141
private theorem c_142 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-327680) (851968) (65536) (65536) t_142 = true := combine_splitY2 (by decide) c_56 c_141

def s3_tree_303 : TwoVarTree := t_142
theorem s3_cert_303 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-327680) (851968) (65536) (65536) s3_tree_303 = true := c_142

end DualSmale
