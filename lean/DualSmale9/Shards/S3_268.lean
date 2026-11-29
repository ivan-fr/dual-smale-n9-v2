import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-983040) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨31,27⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨30,25⟩ ⟨140,-26⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨80,16⟩ ⟨141,-122⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨80,12⟩ ⟨151,-146⟩ ⟨0,0⟩ 3))) (.leaf ⟨43,45⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨17,32⟩ ⟨136,28⟩ ⟨0,0⟩ 6)))
private theorem c_1 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-851968) (557056) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨72,4⟩ ⟨128,-159⟩ ⟨0,0⟩ 5)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨17,31⟩ ⟨136,28⟩ ⟨0,0⟩ 5) (.leaf ⟨17,31⟩ ⟨148,24⟩ ⟨0,0⟩ 6)) (.leaf ⟨17,16⟩ ⟨104,-14⟩ ⟨0,0⟩ 4))))
private theorem c_2 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-851968) (622592) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-851968) (589824) (65536) (65536) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨21,41⟩ ⟨214,58⟩ ⟨1,0⟩ 3))) .skip)) (.splitY2 (.leaf ⟨8,17⟩ ⟨76,16⟩ ⟨0,0⟩ 3) (.leaf ⟨15,19⟩ ⟨120,8⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨26,39⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨25,43⟩ ⟨218,52⟩ ⟨1,0⟩ 6) (.leaf ⟨54,-16⟩ ⟨66,-181⟩ ⟨0,0⟩ 2))) (.leaf ⟨41,41⟩ ⟨218,4⟩ ⟨1,0⟩ 3)) (.leaf ⟨16,19⟩ ⟨128,4⟩ ⟨0,0⟩ 4)))
private theorem c_4 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-851968) (557056) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨9,24⟩ ⟨144,44⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨26,42⟩ ⟨218,52⟩ ⟨1,0⟩ 3)) .skip) (.leaf ⟨21,25⟩ ⟨218,18⟩ ⟨1,0⟩ 6)) (.splitY2 (.leaf ⟨8,9⟩ ⟨64,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨9,24⟩ ⟨144,40⟩ ⟨0,0⟩ 3))))
private theorem c_5 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-851968) (622592) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-851968) (589824) (65536) (65536) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (819200) (557056) (32768) (32768) (-851968) (589824) (65536) (65536) t_7 = true := combine_splitY2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨9,8⟩ ⟨80,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,8⟩ ⟨104,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨9,12⟩ ⟨130,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨9,8⟩ ⟨124,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_8 : checkTwoVarTree true (884736) (540672) (32768) (16384) (-851968) (589824) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨7,14⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 5)))
private theorem c_9 : checkTwoVarTree true (884736) (573440) (32768) (16384) (-851968) (589824) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (884736) (557056) (32768) (32768) (-851968) (589824) (65536) (65536) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_7 t_10
private theorem c_11 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-851968) (589824) (65536) (65536) t_11 = true := combine_splitX2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .splitX3 t_0 t_11
private theorem c_12 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-917504) (589824) (131072) (65536) t_12 = true := combine_splitX3 (by decide) c_0 c_11
private def t_13 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨8,11⟩ ⟨98,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨9,10⟩ ⟨100,-16⟩ ⟨0,0⟩ 3)))) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨9,8⟩ ⟨204,-28⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨7,6⟩ ⟨144,24⟩ ⟨0,0⟩ 5)) .skip))))
private theorem c_13 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-917504) (720896) (131072) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-917504) (655360) (131072) (131072) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-983040) (589824) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨21,38⟩ ⟨218,50⟩ ⟨1,0⟩ 4)) (.leaf ⟨21,30⟩ ⟨218,22⟩ ⟨1,0⟩ 5)) (.leaf ⟨21,32⟩ ⟨218,28⟩ ⟨1,0⟩ 3)) (.leaf ⟨9,9⟩ ⟨70,-7⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨29,31⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨9,9⟩ ⟨80,-6⟩ ⟨0,0⟩ 3)))
private theorem c_16 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-851968) (557056) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX3 (.splitX2 .skip (.leaf ⟨9,9⟩ ⟨84,-16⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨21,28⟩ ⟨218,18⟩ ⟨1,0⟩ 3) (.leaf ⟨15,18⟩ ⟨98,-10⟩ ⟨0,0⟩ 8)) (.leaf ⟨9,13⟩ ⟨108,0⟩ ⟨0,0⟩ 3)))
private theorem c_17 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-851968) (622592) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-851968) (589824) (65536) (65536) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨21,27⟩ ⟨218,22⟩ ⟨1,0⟩ 3) (.leaf ⟨4,5⟩ ⟨53,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨15,20⟩ ⟨128,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨10,9⟩ ⟨136,4⟩ ⟨0,0⟩ 2)))
private theorem c_19 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-851968) (557056) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨15,21⟩ ⟨130,0⟩ ⟨0,0⟩ 4) (.leaf ⟨2,3⟩ ⟨22,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,13⟩ ⟨128,32⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨15,19⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨7,10⟩ ⟨84,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,13⟩ ⟨132,38⟩ ⟨0,0⟩ 3)))
private theorem c_20 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-851968) (622592) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-851968) (589824) (65536) (65536) t_21 = true := combine_splitY3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_18 t_21
private theorem c_22 : checkTwoVarTree true (819200) (622592) (32768) (32768) (-851968) (589824) (65536) (65536) t_22 = true := combine_splitY2 (by decide) c_18 c_21
private def t_23 : TwoVarTree := (.splitY2 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 5) .skip)
private theorem c_23 : checkTwoVarTree true (884736) (622592) (32768) (32768) (-851968) (589824) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-851968) (589824) (65536) (65536) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX3 t_15 t_24
private theorem c_25 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-917504) (589824) (131072) (65536) t_25 = true := combine_splitX3 (by decide) c_15 c_24
private def t_26 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨15,24⟩ ⟨134,0⟩ ⟨0,0⟩ 5) .skip)) (.leaf ⟨9,11⟩ ⟨146,-2⟩ ⟨0,0⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨11,9⟩ ⟨218,-8⟩ ⟨1,-1⟩ 3) (.leaf ⟨11,10⟩ ⟨218,4⟩ ⟨1,-1⟩ 2)) (.leaf ⟨4,7⟩ ⟨132,24⟩ ⟨0,0⟩ 3))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨7,6⟩ ⟨176,24⟩ ⟨0,0⟩ 4) .skip) .skip)))
private theorem c_26 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-917504) (720896) (131072) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-917504) (655360) (131072) (131072) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY2 t_14 t_27
private theorem c_28 : checkTwoVarTree true (851968) (589824) (65536) (65536) (-917504) (655360) (131072) (131072) t_28 = true := combine_splitY2 (by decide) c_14 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree true (983040) (589824) (65536) (65536) (-917504) (655360) (131072) (131072) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-917504) (655360) (131072) (131072) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨93,-88⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨64,18⟩ ⟨164,-121⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨72,6⟩ ⟨143,-157⟩ ⟨0,0⟩ 5) (.leaf ⟨15,18⟩ ⟨84,-2⟩ ⟨0,0⟩ 3))) (.leaf ⟨27,29⟩ ⟨128,-4⟩ ⟨0,0⟩ 8)) (.leaf ⟨18,17⟩ ⟨144,-8⟩ ⟨0,0⟩ 4)) (.leaf ⟨25,18⟩ ⟨118,2⟩ ⟨0,0⟩ 4)))
private theorem c_31 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-720896) (589824) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨91,-90⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨25,33⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨9,8⟩ ⟨92,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨25,19⟩ ⟨132,0⟩ ⟨0,0⟩ 3)))
private theorem c_32 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-720896) (589824) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (819200) (557056) (32768) (32768) (-720896) (589824) (65536) (65536) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY2 (.leaf ⟨13,8⟩ ⟨80,0⟩ ⟨0,0⟩ 5) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_34 : checkTwoVarTree true (884736) (557056) (32768) (32768) (-720896) (589824) (65536) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-720896) (589824) (65536) (65536) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_36 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-589824) (589824) (65536) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-655360) (589824) (131072) (65536) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨29,35⟩ ⟨152,-4⟩ ⟨0,0⟩ 5)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨27,29⟩ ⟨152,-10⟩ ⟨0,0⟩ 4)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨9,16⟩ ⟨90,10⟩ ⟨0,0⟩ 4) (.leaf ⟨9,8⟩ ⟨64,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨17,17⟩ ⟨130,-32⟩ ⟨0,0⟩ 5))) (.splitX2 (.splitY2 (.leaf ⟨29,27⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨14,15⟩ ⟨82,-14⟩ ⟨0,0⟩ 6)) (.leaf ⟨9,8⟩ ⟨120,0⟩ ⟨0,0⟩ 4)))
private theorem c_38 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-720896) (688128) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨22,33⟩ ⟨212,24⟩ ⟨1,-1⟩ 3)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨15,17⟩ ⟨112,-10⟩ ⟨0,0⟩ 5)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨9,14⟩ ⟨122,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨9,12⟩ ⟨128,-16⟩ ⟨0,0⟩ 6))) (.splitY3 (.leaf ⟨4,8⟩ ⟨73,2⟩ ⟨0,0⟩ 4) (.leaf ⟨4,4⟩ ⟨61,-8⟩ ⟨0,0⟩ 7)))))
private theorem c_39 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-720896) (753664) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-720896) (720896) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨10,31⟩ ⟨126,40⟩ ⟨0,0⟩ 3)) (.leaf ⟨15,18⟩ ⟨110,2⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨11,17⟩ ⟨218,38⟩ ⟨1,-1⟩ 6)))) (.splitY3 (.splitX3 (.leaf ⟨21,34⟩ ⟨218,16⟩ ⟨1,0⟩ 2) (.leaf ⟨17,17⟩ ⟨122,-8⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨11,17⟩ ⟨218,46⟩ ⟨1,-1⟩ 3))))) (.splitY2 (.leaf ⟨8,9⟩ ⟨92,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨9,14⟩ ⟨130,2⟩ ⟨0,0⟩ 3)))
private theorem c_41 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-753664) (688128) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨15,18⟩ ⟨118,0⟩ ⟨0,0⟩ 4) (.leaf ⟨18,17⟩ ⟨136,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,4⟩ ⟨64,0⟩ ⟨0,0⟩ 2))
private theorem c_42 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-688128) (688128) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-720896) (688128) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitX2 .skip (.splitY2 (.leaf ⟨8,9⟩ ⟨136,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨1,3⟩ ⟨33,6⟩ ⟨0,0⟩ 3)))
private theorem c_44 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-753664) (753664) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨11,8⟩ ⟨212,-28⟩ ⟨1,-1⟩ 7) (.leaf ⟨15,18⟩ ⟨138,-8⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨15,20⟩ ⟨154,-20⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨11,9⟩ ⟨218,-4⟩ ⟨1,-1⟩ 3) (.leaf ⟨11,11⟩ ⟨212,-28⟩ ⟨1,-1⟩ 5))) (.splitY2 (.leaf ⟨8,9⟩ ⟨144,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨2,3⟩ ⟨46,2⟩ ⟨0,0⟩ 3)))
private theorem c_45 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-688128) (753664) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-720896) (753664) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-720896) (720896) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := .splitY2 t_40 t_47
private theorem c_48 : checkTwoVarTree true (819200) (557056) (32768) (32768) (-720896) (720896) (65536) (65536) t_48 = true := combine_splitY2 (by decide) c_40 c_47
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨9,8⟩ ⟨176,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨13,8⟩ ⟨96,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨5,3⟩ ⟨212,-42⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,5⟩ ⟨208,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_49 : checkTwoVarTree true (884736) (540672) (32768) (16384) (-720896) (720896) (65536) (65536) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨7,6⟩ ⟨160,24⟩ ⟨0,0⟩ 5) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨7,14⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨7,14⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_50 : checkTwoVarTree true (884736) (573440) (32768) (16384) (-720896) (720896) (65536) (65536) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (884736) (557056) (32768) (32768) (-720896) (720896) (65536) (65536) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_48 t_51
private theorem c_52 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-720896) (720896) (65536) (65536) t_52 = true := combine_splitX2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨95,-86⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨22,35⟩ ⟨212,24⟩ ⟨1,-1⟩ 3) (.leaf ⟨22,35⟩ ⟨218,24⟩ ⟨1,-1⟩ 2)) (.leaf ⟨9,8⟩ ⟨160,-12⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨9,7⟩ ⟨76,0⟩ ⟨0,0⟩ 3) (.leaf ⟨6,4⟩ ⟨39,0⟩ ⟨0,0⟩ 2))))
private theorem c_53 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-589824) (720896) (65536) (65536) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.leaf ⟨3,2⟩ ⟨18,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨15,18⟩ ⟨142,-16⟩ ⟨0,0⟩ 8) (.leaf ⟨9,16⟩ ⟨124,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨6,7⟩ ⟨128,32⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,2⟩ ⟨24,0⟩ ⟨0,0⟩ 5)))
private theorem c_54 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-589824) (720896) (65536) (65536) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (819200) (557056) (32768) (32768) (-589824) (720896) (65536) (65536) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨27,16⟩ ⟨84,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨27,16⟩ ⟨120,0⟩ ⟨0,0⟩ 1))) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_56 : checkTwoVarTree true (884736) (557056) (32768) (32768) (-589824) (720896) (65536) (65536) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-589824) (720896) (65536) (65536) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX3 t_52 t_57
private theorem c_58 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-655360) (720896) (131072) (65536) t_58 = true := combine_splitX3 (by decide) c_52 c_57
private def t_59 : TwoVarTree := .splitY3 t_37 t_58
private theorem c_59 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-655360) (655360) (131072) (131072) t_59 = true := combine_splitY3 (by decide) c_37 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,3⟩ ⟨24,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨17,18⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨9,9⟩ ⟨120,16⟩ ⟨0,0⟩ 2)) (.leaf ⟨4,3⟩ ⟨24,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨12,9⟩ ⟨80,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨9,9⟩ ⟨94,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,3⟩ ⟨32,0⟩ ⟨0,0⟩ 2))))
private theorem c_60 : checkTwoVarTree true (819200) (622592) (32768) (32768) (-720896) (589824) (65536) (65536) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 6)
private theorem c_61 : checkTwoVarTree true (884736) (622592) (32768) (32768) (-720896) (589824) (65536) (65536) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-720896) (589824) (65536) (65536) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitX2 (.leaf ⟨25,19⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 1))
private theorem c_63 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-589824) (589824) (65536) (65536) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-655360) (589824) (131072) (65536) t_64 = true := combine_splitX3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨16,17⟩ ⟨102,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨17,18⟩ ⟨140,-12⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨16,25⟩ ⟨148,0⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨8,9⟩ ⟨56,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨11,13⟩ ⟨218,18⟩ ⟨1,-1⟩ 4))) (.leaf ⟨9,9⟩ ⟨140,-8⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨8,9⟩ ⟨88,0⟩ ⟨0,0⟩ 4) (.leaf ⟨12,9⟩ ⟨144,-8⟩ ⟨0,0⟩ 2)))
private theorem c_65 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-720896) (688128) (65536) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨8,25⟩ ⟨148,20⟩ ⟨0,0⟩ 5) .skip)) (.leaf ⟨3,12⟩ ⟨166,36⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨11,9⟩ ⟨218,-18⟩ ⟨1,-1⟩ 5) (.leaf ⟨11,9⟩ ⟨218,-8⟩ ⟨1,-1⟩ 3)) (.leaf ⟨3,12⟩ ⟨188,68⟩ ⟨0,0⟩ 3)))
private theorem c_66 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-720896) (753664) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-720896) (720896) (65536) (65536) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨10,18⟩ ⟨218,58⟩ ⟨1,-1⟩ 6) (.leaf ⟨3,3⟩ ⟨40,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,5⟩ ⟨160,48⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨9,9⟩ ⟨148,2⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))
private theorem c_68 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-720896) (688128) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨7,9⟩ ⟨108,0⟩ ⟨0,0⟩ 4) (.leaf ⟨3,12⟩ ⟨128,52⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,5⟩ ⟨142,34⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨7,9⟩ ⟨110,0⟩ ⟨0,0⟩ 4) (.leaf ⟨3,12⟩ ⟨120,32⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,3⟩ ⟨124,28⟩ ⟨0,0⟩ 3)))
private theorem c_69 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-720896) (753664) (65536) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-720896) (720896) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY2 t_67 t_70
private theorem c_71 : checkTwoVarTree true (819200) (622592) (32768) (32768) (-720896) (720896) (65536) (65536) t_71 = true := combine_splitY2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,6⟩ ⟨176,24⟩ ⟨0,0⟩ 3) (.leaf ⟨7,6⟩ ⟨168,24⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_72 : checkTwoVarTree true (884736) (622592) (32768) (32768) (-720896) (720896) (65536) (65536) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-720896) (720896) (65536) (65536) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,3⟩ ⟨26,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨8,11⟩ ⟨126,-6⟩ ⟨0,0⟩ 5) (.leaf ⟨3,3⟩ ⟨64,12⟩ ⟨0,0⟩ 2)) (.leaf ⟨12,9⟩ ⟨104,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨9,9⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_74 : checkTwoVarTree true (819200) (622592) (32768) (32768) (-589824) (720896) (65536) (65536) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)
private theorem c_75 : checkTwoVarTree true (884736) (622592) (32768) (32768) (-589824) (720896) (65536) (65536) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-589824) (720896) (65536) (65536) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX3 t_73 t_76
private theorem c_77 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-655360) (720896) (131072) (65536) t_77 = true := combine_splitX3 (by decide) c_73 c_76
private def t_78 : TwoVarTree := .splitY3 t_64 t_77
private theorem c_78 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-655360) (655360) (131072) (131072) t_78 = true := combine_splitY3 (by decide) c_64 c_77
private def t_79 : TwoVarTree := .splitY2 t_59 t_78
private theorem c_79 : checkTwoVarTree true (851968) (589824) (65536) (65536) (-655360) (655360) (131072) (131072) t_79 = true := combine_splitY2 (by decide) c_59 c_78
private def t_80 : TwoVarTree := .skip
private theorem c_80 : checkTwoVarTree true (983040) (589824) (65536) (65536) (-655360) (655360) (131072) (131072) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-655360) (655360) (131072) (131072) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX3 t_30 t_81
private theorem c_82 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-786432) (655360) (262144) (131072) t_82 = true := combine_splitX3 (by decide) c_30 c_81
private def t_83 : TwoVarTree := .skip
private theorem c_83 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-917504) (917504) (131072) (131072) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨5,8⟩ ⟨152,-32⟩ ⟨0,0⟩ 5) (.leaf ⟨1,3⟩ ⟨32,0⟩ ⟨0,0⟩ 3)))) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨3,4⟩ ⟨192,-46⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip)))
private theorem c_84 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-720896) (851968) (65536) (65536) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨4,5⟩ ⟨50,-8⟩ ⟨0,0⟩ 3))) .skip)) (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨4,11⟩ ⟨168,8⟩ ⟨0,0⟩ 2)) (.leaf ⟨4,11⟩ ⟨200,36⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨3,13⟩ ⟨164,32⟩ ⟨0,0⟩ 8) (.splitX3 .skip (.leaf ⟨1,9⟩ ⟨128,12⟩ ⟨0,0⟩ 7)))))
private theorem c_85 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-622592) (819200) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,4⟩ ⟨41,-8⟩ ⟨0,0⟩ 6) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨2,2⟩ ⟨31,-8⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨2,2⟩ ⟨29,-4⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨5,7⟩ ⟨118,-16⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨5,7⟩ ⟨120,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨4,4⟩ ⟨73,-20⟩ ⟨0,0⟩ 2))))) (.splitY2 (.leaf ⟨4,11⟩ ⟨184,8⟩ ⟨0,0⟩ 5) (.leaf ⟨4,6⟩ ⟨109,-10⟩ ⟨0,0⟩ 3)))
private theorem c_86 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-557056) (819200) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-589824) (819200) (65536) (32768) t_87 = true := combine_splitX3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,9⟩ ⟨128,16⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,9⟩ ⟨128,12⟩ ⟨0,0⟩ 6) (.leaf ⟨1,10⟩ ⟨144,12⟩ ⟨0,0⟩ 4)) .skip))))
private theorem c_88 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-589824) (884736) (65536) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-589824) (851968) (65536) (65536) t_89 = true := combine_splitY3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨9,24⟩ ⟨164,16⟩ ⟨0,0⟩ 8)) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,4⟩ ⟨184,72⟩ ⟨1,-1⟩ 2)) (.leaf ⟨2,4⟩ ⟨33,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,16⟩ ⟨212,4⟩ ⟨1,-1⟩ 4))) (.splitY2 (.leaf ⟨5,8⟩ ⟨136,-34⟩ ⟨0,0⟩ 4) (.leaf ⟨1,3⟩ ⟨32,0⟩ ⟨0,0⟩ 3)))
private theorem c_90 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-622592) (819200) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨9,8⟩ ⟨144,-18⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨4,11⟩ ⟨118,18⟩ ⟨0,0⟩ 2)) (.leaf ⟨4,11⟩ ⟨120,16⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨9,8⟩ ⟨168,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨4,8⟩ ⟨136,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨4,8⟩ ⟨208,10⟩ ⟨0,-1⟩ 2)) (.leaf ⟨3,12⟩ ⟨158,56⟩ ⟨0,0⟩ 3)))) (.leaf ⟨6,11⟩ ⟨194,22⟩ ⟨0,0⟩ 3))
private theorem c_91 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-557056) (819200) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-589824) (819200) (65536) (32768) t_92 = true := combine_splitX3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,9⟩ ⟨168,-48⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨34,0⟩ ⟨0,0⟩ 3))) .skip)) (.splitY2 (.leaf ⟨5,9⟩ ⟨152,-58⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨71,6⟩ ⟨0,0⟩ 3))))
private theorem c_93 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-589824) (884736) (65536) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-589824) (851968) (65536) (65536) t_94 = true := combine_splitY3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY2 t_89 t_94
private theorem c_95 : checkTwoVarTree true (819200) (557056) (32768) (32768) (-589824) (851968) (65536) (65536) t_95 = true := combine_splitY2 (by decide) c_89 c_94
private def t_96 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,5⟩ ⟨200,-46⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,5⟩ ⟨152,8⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨5,8⟩ ⟨208,-72⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,8⟩ ⟨214,-80⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_96 : checkTwoVarTree true (884736) (540672) (32768) (16384) (-589824) (851968) (65536) (65536) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨13,8⟩ ⟨176,-8⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨7,6⟩ ⟨200,-74⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,6⟩ ⟨212,-52⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_97 : checkTwoVarTree true (884736) (573440) (32768) (16384) (-589824) (851968) (65536) (65536) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY2 t_96 t_97
private theorem c_98 : checkTwoVarTree true (884736) (557056) (32768) (32768) (-589824) (851968) (65536) (65536) t_98 = true := combine_splitY2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitX2 t_95 t_98
private theorem c_99 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-589824) (851968) (65536) (65536) t_99 = true := combine_splitX2 (by decide) c_95 c_98
private def t_100 : TwoVarTree := .splitX3 t_84 t_99
private theorem c_100 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-655360) (851968) (131072) (65536) t_100 = true := combine_splitX3 (by decide) c_84 c_99
private def t_101 : TwoVarTree := .skip
private theorem c_101 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-655360) (983040) (131072) (65536) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY3 t_100 t_101
private theorem c_102 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-655360) (917504) (131072) (131072) t_102 = true := combine_splitY3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,8⟩ ⟨188,90⟩ ⟨1,-1⟩ 7)) (.leaf ⟨4,9⟩ ⟨212,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨7,10⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨3,12⟩ ⟨164,32⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6))) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨7,6⟩ ⟨176,16⟩ ⟨0,0⟩ 2)) .skip) .skip))
private theorem c_103 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-720896) (851968) (65536) (65536) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,4⟩ ⟨180,76⟩ ⟨1,-1⟩ 4) (.leaf ⟨8,9⟩ ⟨124,-16⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨3,9⟩ ⟨214,8⟩ ⟨0,-1⟩ 3)))) (.splitY3 (.splitX3 (.leaf ⟨8,17⟩ ⟨154,0⟩ ⟨0,0⟩ 4) (.leaf ⟨8,9⟩ ⟨172,-24⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,6⟩ ⟨60,20⟩ ⟨0,0⟩ 6))) (.leaf ⟨3,7⟩ ⟨140,12⟩ ⟨0,0⟩ 3))
private theorem c_104 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-622592) (819200) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨8,9⟩ ⟨130,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨1,6⟩ ⟨80,30⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,5⟩ ⟨106,30⟩ ⟨0,0⟩ 2))
private theorem c_105 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-557056) (819200) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX3 t_104 t_105
private theorem c_106 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-589824) (819200) (65536) (32768) t_106 = true := combine_splitX3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨65,3⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨2,4⟩ ⟨104,0⟩ ⟨0,-1⟩ 2)) (.leaf ⟨2,4⟩ ⟨106,0⟩ ⟨0,-1⟩ 3)) .skip) (.splitY3 (.leaf ⟨3,6⟩ ⟨142,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨3,6⟩ ⟨128,0⟩ ⟨0,0⟩ 6))) (.leaf ⟨2,5⟩ ⟨152,4⟩ ⟨0,0⟩ 3)))
private theorem c_107 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-589824) (884736) (65536) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY3 t_106 t_107
private theorem c_108 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-589824) (851968) (65536) (65536) t_108 = true := combine_splitY3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,6⟩ ⟨76,24⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨3,4⟩ ⟨168,40⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_109 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-589824) (819200) (65536) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨66,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,3⟩ ⟨86,-1⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,3⟩ ⟨154,-18⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨72,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,3⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,3⟩ ⟨148,4⟩ ⟨0,0⟩ 2)))
private theorem c_110 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-589824) (884736) (65536) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY3 t_109 t_110
private theorem c_111 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-589824) (851968) (65536) (65536) t_111 = true := combine_splitY3 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitY2 t_108 t_111
private theorem c_112 : checkTwoVarTree true (819200) (622592) (32768) (32768) (-589824) (851968) (65536) (65536) t_112 = true := combine_splitY2 (by decide) c_108 c_111
private def t_113 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,6⟩ ⟨184,32⟩ ⟨0,0⟩ 6) (.splitX3 (.leaf ⟨7,6⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.leaf ⟨7,6⟩ ⟨176,16⟩ ⟨0,0⟩ 4))) .skip)
private theorem c_113 : checkTwoVarTree true (884736) (622592) (32768) (32768) (-589824) (851968) (65536) (65536) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX2 t_112 t_113
private theorem c_114 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-589824) (851968) (65536) (65536) t_114 = true := combine_splitX2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitX3 t_103 t_114
private theorem c_115 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-655360) (851968) (131072) (65536) t_115 = true := combine_splitX3 (by decide) c_103 c_114
private def t_116 : TwoVarTree := .skip
private theorem c_116 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-655360) (983040) (131072) (65536) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitY3 t_115 t_116
private theorem c_117 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-655360) (917504) (131072) (131072) t_117 = true := combine_splitY3 (by decide) c_115 c_116
private def t_118 : TwoVarTree := .splitY2 t_102 t_117
private theorem c_118 : checkTwoVarTree true (851968) (589824) (65536) (65536) (-655360) (917504) (131072) (131072) t_118 = true := combine_splitY2 (by decide) c_102 c_117
private def t_119 : TwoVarTree := .skip
private theorem c_119 : checkTwoVarTree true (983040) (589824) (65536) (65536) (-655360) (917504) (131072) (131072) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX2 t_118 t_119
private theorem c_120 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-655360) (917504) (131072) (131072) t_120 = true := combine_splitX2 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitX3 t_83 t_120
private theorem c_121 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-786432) (917504) (262144) (131072) t_121 = true := combine_splitX3 (by decide) c_83 c_120
private def t_122 : TwoVarTree := .splitY3 t_82 t_121
private theorem c_122 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-786432) (786432) (262144) (262144) t_122 = true := combine_splitY3 (by decide) c_82 c_121
private def t_123 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨8,9⟩ ⟨72,-10⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨4,5⟩ ⟨44,-2⟩ ⟨0,0⟩ 2) .skip)) (.splitX3 (.splitX2 (.leaf ⟨4,5⟩ ⟨52,0⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨4,5⟩ ⟨51,-2⟩ ⟨0,0⟩ 3) .skip))) (.splitY3 (.splitX3 (.leaf ⟨8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨5,6⟩ ⟨184,48⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨5,14⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,14⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) .skip))
private theorem c_123 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-917504) (589824) (131072) (65536) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨4,5⟩ ⟨70,0⟩ ⟨0,0⟩ 3) .skip)) .skip) (.splitY3 (.leaf ⟨5,14⟩ ⟨128,0⟩ ⟨0,0⟩ 6) .skip)) .skip))
private theorem c_124 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-917504) (720896) (131072) (65536) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitY3 t_123 t_124
private theorem c_125 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-917504) (655360) (131072) (131072) t_125 = true := combine_splitY3 (by decide) c_123 c_124
private def t_126 : TwoVarTree := .skip
private theorem c_126 : checkTwoVarTree true (851968) (753664) (65536) (32768) (-917504) (655360) (131072) (131072) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitY2 t_125 t_126
private theorem c_127 : checkTwoVarTree true (851968) (720896) (65536) (65536) (-917504) (655360) (131072) (131072) t_127 = true := combine_splitY2 (by decide) c_125 c_126
private def t_128 : TwoVarTree := .skip
private theorem c_128 : checkTwoVarTree true (983040) (720896) (65536) (65536) (-917504) (655360) (131072) (131072) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitX2 t_127 t_128
private theorem c_129 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-917504) (655360) (131072) (131072) t_129 = true := combine_splitX2 (by decide) c_127 c_128
private def t_130 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨3,7⟩ ⟨72,40⟩ ⟨0,0⟩ 6)) (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 4)) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_130 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-655360) (589824) (131072) (65536) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨4,5⟩ ⟨70,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨3,7⟩ ⟨88,48⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨2,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨2,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip))) (.splitY3 (.leaf ⟨5,14⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨5,6⟩ ⟨176,24⟩ ⟨0,0⟩ 6))) .skip)
private theorem c_131 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-720896) (720896) (65536) (65536) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨3,7⟩ ⟨96,48⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,6⟩ ⟨184,48⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_132 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-589824) (720896) (65536) (65536) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitX3 t_131 t_132
private theorem c_133 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-655360) (720896) (131072) (65536) t_133 = true := combine_splitX3 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitY3 t_130 t_133
private theorem c_134 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-655360) (655360) (131072) (131072) t_134 = true := combine_splitY3 (by decide) c_130 c_133
private def t_135 : TwoVarTree := .skip
private theorem c_135 : checkTwoVarTree true (851968) (753664) (65536) (32768) (-655360) (655360) (131072) (131072) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := .splitY2 t_134 t_135
private theorem c_136 : checkTwoVarTree true (851968) (720896) (65536) (65536) (-655360) (655360) (131072) (131072) t_136 = true := combine_splitY2 (by decide) c_134 c_135
private def t_137 : TwoVarTree := .skip
private theorem c_137 : checkTwoVarTree true (983040) (720896) (65536) (65536) (-655360) (655360) (131072) (131072) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := .splitX2 t_136 t_137
private theorem c_138 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-655360) (655360) (131072) (131072) t_138 = true := combine_splitX2 (by decide) c_136 c_137
private def t_139 : TwoVarTree := .splitX3 t_129 t_138
private theorem c_139 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-786432) (655360) (262144) (131072) t_139 = true := combine_splitX3 (by decide) c_129 c_138
private def t_140 : TwoVarTree := .skip
private theorem c_140 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-917504) (917504) (131072) (131072) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) .skip)) .skip) (.splitY3 (.leaf ⟨5,6⟩ ⟨192,4⟩ ⟨0,0⟩ 8) .skip)) .skip)
private theorem c_141 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-720896) (851968) (65536) (65536) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3) .skip) (.leaf ⟨3,3⟩ ⟨96,16⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨120,16⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨5,6⟩ ⟨200,-32⟩ ⟨0,0⟩ 3) .skip))) (.splitY3 (.splitX3 (.leaf ⟨5,6⟩ ⟨176,24⟩ ⟨0,0⟩ 3) (.leaf ⟨5,6⟩ ⟨176,32⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨5,6⟩ ⟨204,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,4⟩ ⟨184,8⟩ ⟨0,0⟩ 4)))) .skip)
private theorem c_142 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-589824) (851968) (65536) (65536) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := .splitX3 t_141 t_142
private theorem c_143 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-655360) (851968) (131072) (65536) t_143 = true := combine_splitX3 (by decide) c_141 c_142
private def t_144 : TwoVarTree := .skip
private theorem c_144 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-655360) (983040) (131072) (65536) t_144 = true := by decide +kernel
private def t_145 : TwoVarTree := .splitY3 t_143 t_144
private theorem c_145 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-655360) (917504) (131072) (131072) t_145 = true := combine_splitY3 (by decide) c_143 c_144
private def t_146 : TwoVarTree := .skip
private theorem c_146 : checkTwoVarTree true (851968) (753664) (65536) (32768) (-655360) (917504) (131072) (131072) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := .splitY2 t_145 t_146
private theorem c_147 : checkTwoVarTree true (851968) (720896) (65536) (65536) (-655360) (917504) (131072) (131072) t_147 = true := combine_splitY2 (by decide) c_145 c_146
private def t_148 : TwoVarTree := .skip
private theorem c_148 : checkTwoVarTree true (983040) (720896) (65536) (65536) (-655360) (917504) (131072) (131072) t_148 = true := by decide +kernel
private def t_149 : TwoVarTree := .splitX2 t_147 t_148
private theorem c_149 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-655360) (917504) (131072) (131072) t_149 = true := combine_splitX2 (by decide) c_147 c_148
private def t_150 : TwoVarTree := .splitX3 t_140 t_149
private theorem c_150 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-786432) (917504) (262144) (131072) t_150 = true := combine_splitX3 (by decide) c_140 c_149
private def t_151 : TwoVarTree := .splitY3 t_139 t_150
private theorem c_151 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-786432) (786432) (262144) (262144) t_151 = true := combine_splitY3 (by decide) c_139 c_150
private def t_152 : TwoVarTree := .splitY2 t_122 t_151
private theorem c_152 : checkTwoVarTree true (917504) (655360) (131072) (131072) (-786432) (786432) (262144) (262144) t_152 = true := combine_splitY2 (by decide) c_122 c_151

def s3_tree_268 : TwoVarTree := t_152
theorem s3_cert_268 : checkTwoVarTree true (917504) (655360) (131072) (131072) (-786432) (786432) (262144) (262144) s3_tree_268 = true := c_152

end DualSmale
