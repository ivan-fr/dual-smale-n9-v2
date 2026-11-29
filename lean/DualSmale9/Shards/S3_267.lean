import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-917504) (917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨8,9⟩ ⟨188,-20⟩ ⟨1,-2⟩ 4))))))) .skip))
private theorem c_1 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-720896) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,4⟩ ⟨124,-10⟩ ⟨0,-1⟩ 3)))))) .skip)))) .skip)
private theorem c_2 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-720896) (851968) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨7,10⟩ ⟨218,-4⟩ ⟨1,-1⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨52,0⟩ ⟨0,-1⟩ 5))) .skip) (.leaf ⟨7,10⟩ ⟨218,-42⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨0,-1⟩ 5))) .skip)))
private theorem c_3 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-720896) (851968) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨132,0⟩ ⟨0,-1⟩ 3))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨3,5⟩ ⟨154,6⟩ ⟨0,-1⟩ 4)) .skip)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨5,10⟩ ⟨218,32⟩ ⟨1,-4⟩ 4) (.splitY2 (.leaf ⟨4,7⟩ ⟨144,-12⟩ ⟨0,-2⟩ 2) (.leaf ⟨1,4⟩ ⟨192,66⟩ ⟨0,-1⟩ 3)))) .skip))
private theorem c_4 : checkTwoVarTree true (688128) (753664) (32768) (32768) (-720896) (851968) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨5,6⟩ ⟨142,-12⟩ ⟨0,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨0,-1⟩ 2)) (.leaf ⟨5,7⟩ ⟨204,-16⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨0,-1⟩ 3) .skip)) .skip))
private theorem c_5 : checkTwoVarTree true (753664) (753664) (32768) (32768) (-720896) (851968) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-720896) (851968) (65536) (65536) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-720896) (851968) (65536) (65536) t_7 = true := combine_splitY2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitX2 t_2 t_7
private theorem c_8 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-720896) (851968) (65536) (65536) t_8 = true := combine_splitX2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .splitY2 t_1 t_8
private theorem c_9 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-720896) (851968) (65536) (65536) t_9 = true := combine_splitY2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-589824) (851968) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨14,18⟩ ⟨192,-8⟩ ⟨1,-1⟩ 3))))) .skip))
private theorem c_11 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-622592) (819200) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨15,17⟩ ⟨218,-6⟩ ⟨1,-2⟩ 3)) .skip) (.splitY3 (.leaf ⟨13,17⟩ ⟨218,-32⟩ ⟨1,-1⟩ 6) .skip))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨11,19⟩ ⟨218,12⟩ ⟨1,-1⟩ 2))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨14,19⟩ ⟨218,-6⟩ ⟨1,-2⟩ 2) (.leaf ⟨4,5⟩ ⟨112,0⟩ ⟨0,-1⟩ 5))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨9,17⟩ ⟨218,6⟩ ⟨1,-1⟩ 3) (.leaf ⟨9,18⟩ ⟨218,12⟩ ⟨1,-3⟩ 4)) (.leaf ⟨8,9⟩ ⟨198,-18⟩ ⟨1,-1⟩ 4)))))
private theorem c_12 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-622592) (819200) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-622592) (819200) (32768) (32768) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-557056) (819200) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 (.splitX3 .skip (.leaf ⟨13,14⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨21,35⟩ ⟨212,12⟩ ⟨1,-1⟩ 3))) (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨20,34⟩ ⟨180,28⟩ ⟨1,-2⟩ 4)) (.splitX3 .skip (.leaf ⟨21,26⟩ ⟨212,10⟩ ⟨1,-1⟩ 2))) (.splitY2 (.leaf ⟨16,17⟩ ⟨206,6⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨10,21⟩ ⟨176,48⟩ ⟨1,-1⟩ 2) (.leaf ⟨9,13⟩ ⟨148,12⟩ ⟨0,-1⟩ 3)) (.leaf ⟨13,15⟩ ⟨200,26⟩ ⟨0,-1⟩ 3)))))
private theorem c_15 : checkTwoVarTree true (753664) (557056) (32768) (32768) (-557056) (802816) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨13,18⟩ ⟨196,0⟩ ⟨1,-1⟩ 4) (.splitX2 .skip (.leaf ⟨6,23⟩ ⟨136,36⟩ ⟨0,0⟩ 3))))))
private theorem c_16 : checkTwoVarTree true (753664) (557056) (32768) (32768) (-557056) (835584) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (753664) (557056) (32768) (32768) (-557056) (819200) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX2 t_14 t_17
private theorem c_18 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-557056) (819200) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_14 c_17
private def t_19 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨11,27⟩ ⟨190,46⟩ ⟨1,-1⟩ 5)))) (.splitX2 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨19,23⟩ ⟨218,-6⟩ ⟨1,-2⟩ 2)))) (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨23,28⟩ ⟨218,0⟩ ⟨1,-3⟩ 2) (.leaf ⟨21,25⟩ ⟨174,2⟩ ⟨0,-4⟩ 2))) (.splitX3 (.leaf ⟨18,19⟩ ⟨142,-16⟩ ⟨0,-4⟩ 4) (.leaf ⟨23,33⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨10,13⟩ ⟨218,8⟩ ⟨0,-3⟩ 5)))))))
private theorem c_19 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-557056) (819200) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨23,22⟩ ⟨218,-42⟩ ⟨1,-1⟩ 3) (.leaf ⟨24,31⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨11,27⟩ ⟨192,40⟩ ⟨1,-2⟩ 3) (.leaf ⟨8,10⟩ ⟨148,0⟩ ⟨0,-1⟩ 5)) (.leaf ⟨13,19⟩ ⟨184,12⟩ ⟨0,-1⟩ 5))) (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.leaf ⟨13,18⟩ ⟨218,-4⟩ ⟨1,-1⟩ 2)))))
private theorem c_20 : checkTwoVarTree true (737280) (606208) (16384) (16384) (-557056) (819200) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨15,18⟩ ⟨138,-16⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨15,17⟩ ⟨208,-28⟩ ⟨1,-2⟩ 4) (.leaf ⟨15,18⟩ ⟨154,-20⟩ ⟨0,-2⟩ 2))) (.splitY3 (.leaf ⟨7,9⟩ ⟨96,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨122,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨7,11⟩ ⟨200,16⟩ ⟨0,-1⟩ 3))))
private theorem c_21 : checkTwoVarTree true (770048) (606208) (16384) (16384) (-557056) (819200) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-557056) (819200) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨15,17⟩ ⟨190,-40⟩ ⟨0,-1⟩ 3) (.leaf ⟨6,9⟩ ⟨144,16⟩ ⟨0,-1⟩ 3)) (.leaf ⟨11,13⟩ ⟨200,18⟩ ⟨0,-1⟩ 3)) (.splitX3 .skip (.leaf ⟨13,13⟩ ⟨112,-26⟩ ⟨0,-2⟩ 2))) (.splitY3 (.leaf ⟨13,15⟩ ⟨140,-10⟩ ⟨0,-2⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨15,14⟩ ⟨150,-24⟩ ⟨0,-4⟩ 2)) (.leaf ⟨13,14⟩ ⟨134,-28⟩ ⟨0,-2⟩ 2))))
private theorem c_23 : checkTwoVarTree true (737280) (638976) (16384) (16384) (-557056) (819200) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,11⟩ ⟨130,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨6,9⟩ ⟨208,-16⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨192,64⟩ ⟨0,-1⟩ 7))) (.leaf ⟨8,9⟩ ⟨212,-16⟩ ⟨0,-1⟩ 3))
private theorem c_24 : checkTwoVarTree true (770048) (638976) (16384) (16384) (-557056) (819200) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-557056) (819200) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-557056) (819200) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitX2 t_19 t_26
private theorem c_27 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-557056) (819200) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_19 c_26
private def t_28 : TwoVarTree := .splitY2 t_18 t_27
private theorem c_28 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-557056) (819200) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_18 c_27
private def t_29 : TwoVarTree := .splitX3 t_13 t_28
private theorem c_29 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-589824) (819200) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_13 c_28
private def t_30 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨162,-16⟩ ⟨1,-1⟩ 2))))) .skip) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨6,9⟩ ⟨156,-2⟩ ⟨1,-1⟩ 3)) .skip) (.leaf ⟨6,9⟩ ⟨138,-16⟩ ⟨0,-2⟩ 3)))))))
private theorem c_30 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-589824) (884736) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-589824) (851968) (65536) (65536) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitX2 t_10 t_31
private theorem c_32 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-589824) (851968) (65536) (65536) t_32 = true := combine_splitX2 (by decide) c_10 c_31
private def t_33 : TwoVarTree := .skip
private theorem c_33 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-622592) (819200) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨4,19⟩ ⟨218,-2⟩ ⟨0,-4⟩ 3)) .skip)))) .skip)
private theorem c_34 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-622592) (819200) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨9,13⟩ ⟨218,-4⟩ ⟨1,-5⟩ 2))) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨2,10⟩ ⟨208,74⟩ ⟨1,-1⟩ 3)) (.splitX2 (.leaf ⟨0,4⟩ ⟨212,78⟩ ⟨1,-1⟩ 3) (.leaf ⟨3,4⟩ ⟨142,-8⟩ ⟨0,-1⟩ 3)))))
private theorem c_35 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-638976) (802816) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨6,12⟩ ⟨198,20⟩ ⟨0,-3⟩ 4))) (.leaf ⟨7,11⟩ ⟨218,18⟩ ⟨1,-2⟩ 3))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨5,6⟩ ⟨122,-14⟩ ⟨0,-2⟩ 2)) (.leaf ⟨4,12⟩ ⟨218,38⟩ ⟨1,-1⟩ 5)) (.leaf ⟨5,7⟩ ⟨178,4⟩ ⟨0,-2⟩ 4)))
private theorem c_36 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-606208) (802816) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-622592) (802816) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨5,11⟩ ⟨218,38⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,4⟩ ⟨212,86⟩ ⟨1,-2⟩ 3)))))
private theorem c_38 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-622592) (835584) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-622592) (819200) (32768) (32768) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX2 t_34 t_39
private theorem c_40 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-622592) (819200) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_34 c_39
private def t_41 : TwoVarTree := .splitY2 t_33 t_40
private theorem c_41 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-622592) (819200) (32768) (32768) t_41 = true := combine_splitY2 (by decide) c_33 c_40
private def t_42 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨8,13⟩ ⟨154,8⟩ ⟨1,-2⟩ 2)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨19,29⟩ ⟨218,-2⟩ ⟨1,-5⟩ 4))) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨13,26⟩ ⟨218,30⟩ ⟨2,-5⟩ 2))) (.splitY2 (.leaf ⟨18,25⟩ ⟨218,2⟩ ⟨1,-5⟩ 3) (.splitX2 (.leaf ⟨8,21⟩ ⟨170,-4⟩ ⟨0,-2⟩ 2) (.leaf ⟨5,9⟩ ⟨148,20⟩ ⟨0,-1⟩ 3)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨4,15⟩ ⟨166,56⟩ ⟨0,-4⟩ 6))) .skip))))))
private theorem c_42 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-557056) (819200) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨5,21⟩ ⟨218,54⟩ ⟨3,-6⟩ 3)) .skip) (.splitY2 (.leaf ⟨3,9⟩ ⟨154,26⟩ ⟨1,-2⟩ 3) (.leaf ⟨6,9⟩ ⟨218,2⟩ ⟨0,-3⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨7,9⟩ ⟨154,-2⟩ ⟨0,-3⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,13⟩ ⟨216,2⟩ ⟨0,-3⟩ 6) .skip) (.leaf ⟨2,13⟩ ⟨216,64⟩ ⟨2,-2⟩ 3)) (.leaf ⟨7,13⟩ ⟨218,18⟩ ⟨1,-3⟩ 3))))
private theorem c_43 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-557056) (802816) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,6⟩ ⟨144,50⟩ ⟨1,-1⟩ 4) (.leaf ⟨3,7⟩ ⟨212,84⟩ ⟨1,-2⟩ 3))))))
private theorem c_44 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-557056) (835584) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-557056) (819200) (32768) (32768) t_45 = true := combine_splitY3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨11,19⟩ ⟨218,14⟩ ⟨2,-3⟩ 2)) (.splitX2 (.leaf ⟨8,12⟩ ⟨216,24⟩ ⟨0,-3⟩ 5) (.leaf ⟨6,19⟩ ⟨178,8⟩ ⟨0,-2⟩ 2))) (.leaf ⟨1,17⟩ ⟨212,90⟩ ⟨2,-1⟩ 3)) (.splitY2 (.leaf ⟨9,16⟩ ⟨218,30⟩ ⟨1,-3⟩ 3) (.leaf ⟨4,9⟩ ⟨154,34⟩ ⟨0,-2⟩ 4)))
private theorem c_46 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-557056) (802816) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨8,15⟩ ⟨218,40⟩ ⟨2,-5⟩ 2)))) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨216,-18⟩ ⟨0,-2⟩ 4))) (.leaf ⟨8,13⟩ ⟨218,18⟩ ⟨1,-3⟩ 4)))
private theorem c_47 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-557056) (835584) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-557056) (819200) (32768) (32768) t_48 = true := combine_splitY3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,10⟩ ⟨154,24⟩ ⟨1,-2⟩ 2) (.splitX3 .skip (.leaf ⟨3,9⟩ ⟨154,32⟩ ⟨0,-3⟩ 3))) (.leaf ⟨7,9⟩ ⟨218,-18⟩ ⟨0,-3⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨3,7⟩ ⟨176,48⟩ ⟨0,-1⟩ 5) (.leaf ⟨4,8⟩ ⟨154,26⟩ ⟨0,-3⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨0,-1⟩ 3) (.leaf ⟨2,7⟩ ⟨214,62⟩ ⟨0,-2⟩ 5))))
private theorem c_49 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-557056) (819200) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-557056) (819200) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX2 t_45 t_50
private theorem c_51 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-557056) (819200) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_45 c_50
private def t_52 : TwoVarTree := .splitY2 t_42 t_51
private theorem c_52 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-557056) (819200) (32768) (32768) t_52 = true := combine_splitY2 (by decide) c_42 c_51
private def t_53 : TwoVarTree := .splitX3 t_41 t_52
private theorem c_53 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-589824) (819200) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_41 c_52
private def t_54 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,7⟩ ⟨212,60⟩ ⟨0,-3⟩ 5)))) (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨3,7⟩ ⟨212,52⟩ ⟨0,-3⟩ 5)) .skip) (.splitY2 (.splitX2 (.leaf ⟨8,14⟩ ⟨218,24⟩ ⟨-1,-8⟩ 2) (.leaf ⟨0,12⟩ ⟨214,90⟩ ⟨2,-1⟩ 2)) (.leaf ⟨2,5⟩ ⟨218,48⟩ ⟨0,-3⟩ 3))))) .skip))))
private theorem c_54 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-589824) (884736) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-589824) (851968) (65536) (65536) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨9,12⟩ ⟨218,-26⟩ ⟨1,-1⟩ 4) (.leaf ⟨9,11⟩ ⟨146,-8⟩ ⟨0,-4⟩ 5))))
private theorem c_56 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-638976) (802816) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨9,18⟩ ⟨158,-14⟩ ⟨0,-2⟩ 7)) (.leaf ⟨10,17⟩ ⟨218,14⟩ ⟨1,-2⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨12,19⟩ ⟨218,28⟩ ⟨2,-4⟩ 8) (.splitX2 (.splitY2 .skip (.leaf ⟨7,9⟩ ⟨214,12⟩ ⟨0,-3⟩ 8)) (.leaf ⟨5,14⟩ ⟨214,76⟩ ⟨1,-3⟩ 3))) (.splitY2 (.leaf ⟨10,17⟩ ⟨218,28⟩ ⟨1,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 5))))
private theorem c_57 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-606208) (802816) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-622592) (802816) (32768) (16384) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,10⟩ ⟨108,26⟩ ⟨0,-1⟩ 4))))))
private theorem c_59 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-622592) (835584) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-622592) (819200) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨15,13⟩ ⟨144,-54⟩ ⟨0,-1⟩ 4) (.leaf ⟨9,13⟩ ⟨70,-8⟩ ⟨0,-2⟩ 2))) (.splitX3 (.leaf ⟨12,23⟩ ⟨218,34⟩ ⟨1,-4⟩ 5) (.leaf ⟨5,11⟩ ⟨83,4⟩ ⟨0,-1⟩ 3)))
private theorem c_61 : checkTwoVarTree true (671744) (671744) (16384) (16384) (-557056) (802816) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨20,33⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨12,11⟩ ⟨212,-36⟩ ⟨0,-1⟩ 3)) (.leaf ⟨10,14⟩ ⟨200,22⟩ ⟨0,-1⟩ 4)) (.splitX3 (.leaf ⟨11,12⟩ ⟨212,-24⟩ ⟨0,-1⟩ 5) (.leaf ⟨7,13⟩ ⟨200,52⟩ ⟨0,-1⟩ 3)))
private theorem c_62 : checkTwoVarTree true (704512) (671744) (16384) (16384) (-557056) (802816) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-557056) (802816) (32768) (16384) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨10,11⟩ ⟨206,-20⟩ ⟨1,-2⟩ 3))) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨16,27⟩ ⟨178,8⟩ ⟨0,-8⟩ 3))) (.leaf ⟨11,15⟩ ⟨218,8⟩ ⟨1,-2⟩ 5)))
private theorem c_64 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-557056) (835584) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-557056) (819200) (32768) (32768) t_65 = true := combine_splitY3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨12,19⟩ ⟨218,20⟩ ⟨1,-3⟩ 3) (.splitX3 .skip (.leaf ⟨6,17⟩ ⟨214,76⟩ ⟨1,-4⟩ 5))) (.splitY3 (.leaf ⟨12,20⟩ ⟨218,14⟩ ⟨1,-3⟩ 2) (.splitX3 (.leaf ⟨11,17⟩ ⟨218,8⟩ ⟨1,-5⟩ 3) (.leaf ⟨12,20⟩ ⟨218,14⟩ ⟨1,-5⟩ 2)))) (.splitY2 (.leaf ⟨10,13⟩ ⟨218,-2⟩ ⟨0,-3⟩ 4) (.splitY3 (.leaf ⟨7,10⟩ ⟨200,32⟩ ⟨0,-1⟩ 3) (.leaf ⟨7,10⟩ ⟨212,-18⟩ ⟨0,-1⟩ 5))))
private theorem c_66 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-557056) (819200) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-557056) (819200) (32768) (32768) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX3 t_60 t_67
private theorem c_68 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-589824) (819200) (65536) (32768) t_68 = true := combine_splitX3 (by decide) c_60 c_67
private def t_69 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨212,-20⟩ ⟨0,-3⟩ 2))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨6,11⟩ ⟨218,32⟩ ⟨0,-5⟩ 2)) (.leaf ⟨7,9⟩ ⟨214,-12⟩ ⟨0,-3⟩ 2))))) .skip))
private theorem c_69 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-589824) (884736) (65536) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-589824) (851968) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨13,18⟩ ⟨218,-20⟩ ⟨1,-2⟩ 3) (.leaf ⟨13,18⟩ ⟨218,-42⟩ ⟨1,-2⟩ 3)) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨12,15⟩ ⟨218,-26⟩ ⟨1,-2⟩ 2) (.leaf ⟨1,3⟩ ⟨104,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨0,-1⟩ 3)) (.splitX3 .skip (.leaf ⟨9,12⟩ ⟨158,-6⟩ ⟨0,-4⟩ 3)))) (.splitY2 (.leaf ⟨8,9⟩ ⟨108,-16⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨0,-1⟩ 4)))
private theorem c_71 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-622592) (819200) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,11⟩ ⟨200,42⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨14,15⟩ ⟨150,-22⟩ ⟨0,-4⟩ 3) (.leaf ⟨7,9⟩ ⟨200,8⟩ ⟨0,-1⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨0,-1⟩ 5) (.leaf ⟨3,5⟩ ⟨154,12⟩ ⟨0,-1⟩ 6))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 7))
private theorem c_72 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-557056) (819200) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-589824) (819200) (65536) (32768) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨176,32⟩ ⟨0,-1⟩ 4))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨192,-48⟩ ⟨0,-1⟩ 2))) .skip) (.leaf ⟨3,5⟩ ⟨120,-16⟩ ⟨0,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨136,16⟩ ⟨0,-1⟩ 3) (.leaf ⟨3,12⟩ ⟨218,16⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,4⟩ ⟨53,17⟩ ⟨0,0⟩ 4))))
private theorem c_74 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-589824) (884736) (65536) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-589824) (851968) (65536) (65536) t_75 = true := combine_splitY3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,4⟩ ⟨132,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨3,6⟩ ⟨168,16⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨160,32⟩ ⟨0,-1⟩ 4)) (.splitX3 (.leaf ⟨1,2⟩ ⟨88,0⟩ ⟨0,-1⟩ 4) (.splitX2 (.leaf ⟨2,4⟩ ⟨180,16⟩ ⟨0,-3⟩ 3) (.leaf ⟨2,4⟩ ⟨154,12⟩ ⟨0,-1⟩ 2)))) (.leaf ⟨4,5⟩ ⟨76,2⟩ ⟨0,-2⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3))
private theorem c_76 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-622592) (819200) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨3,5⟩ ⟨148,32⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨208,84⟩ ⟨0,-1⟩ 4)) (.leaf ⟨5,7⟩ ⟨184,20⟩ ⟨0,0⟩ 3))
private theorem c_77 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-557056) (819200) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-589824) (819200) (65536) (32768) t_78 = true := combine_splitX3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨154,36⟩ ⟨0,-1⟩ 7)) (.leaf ⟨1,6⟩ ⟨160,40⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨3,8⟩ ⟨218,48⟩ ⟨0,-4⟩ 4) (.leaf ⟨1,6⟩ ⟨136,44⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,4⟩ ⟨164,54⟩ ⟨0,0⟩ 4)))
private theorem c_79 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-589824) (884736) (65536) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-589824) (851968) (65536) (65536) t_80 = true := combine_splitY3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitY2 t_75 t_80
private theorem c_81 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-589824) (851968) (65536) (65536) t_81 = true := combine_splitY2 (by decide) c_75 c_80
private def t_82 : TwoVarTree := .splitX2 t_70 t_81
private theorem c_82 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-589824) (851968) (65536) (65536) t_82 = true := combine_splitX2 (by decide) c_70 c_81
private def t_83 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨6,13⟩ ⟨210,20⟩ ⟨0,-3⟩ 4))) (.leaf ⟨11,12⟩ ⟨218,-22⟩ ⟨1,-2⟩ 2)) .skip) (.leaf ⟨4,7⟩ ⟨134,-10⟩ ⟨0,-2⟩ 4)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨5,8⟩ ⟨170,-12⟩ ⟨0,-1⟩ 6) (.leaf ⟨3,8⟩ ⟨200,54⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨3,5⟩ ⟨148,-4⟩ ⟨0,-1⟩ 6) (.leaf ⟨3,5⟩ ⟨154,2⟩ ⟨0,-1⟩ 4))) (.leaf ⟨3,5⟩ ⟨154,12⟩ ⟨0,-1⟩ 4)))
private theorem c_83 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-622592) (819200) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨11,16⟩ ⟨218,4⟩ ⟨1,-5⟩ 2) (.leaf ⟨1,2⟩ ⟨124,32⟩ ⟨0,-1⟩ 5))) (.leaf ⟨6,7⟩ ⟨158,-14⟩ ⟨0,-2⟩ 3)) (.splitY2 (.leaf ⟨3,5⟩ ⟨150,32⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨0,-1⟩ 3)))
private theorem c_84 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-557056) (819200) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-589824) (819200) (65536) (32768) t_85 = true := combine_splitX3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨158,14⟩ ⟨0,-2⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨7,8⟩ ⟨154,-10⟩ ⟨0,-4⟩ 3)) .skip) (.leaf ⟨5,10⟩ ⟨218,20⟩ ⟨1,-3⟩ 3)) (.splitY2 (.leaf ⟨3,5⟩ ⟨150,6⟩ ⟨0,-2⟩ 3) (.leaf ⟨6,7⟩ ⟨158,-4⟩ ⟨0,-4⟩ 3))))
private theorem c_86 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-589824) (884736) (65536) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-589824) (851968) (65536) (65536) t_87 = true := combine_splitY3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨4,7⟩ ⟨218,36⟩ ⟨1,-1⟩ 2) (.leaf ⟨5,8⟩ ⟨214,22⟩ ⟨0,-1⟩ 3)) (.leaf ⟨4,7⟩ ⟨218,32⟩ ⟨1,-2⟩ 2)) (.leaf ⟨3,5⟩ ⟨154,28⟩ ⟨0,-2⟩ 3)) (.splitY2 (.leaf ⟨1,4⟩ ⟨200,68⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨176,48⟩ ⟨0,-1⟩ 2))) (.splitX2 (.leaf ⟨5,6⟩ ⟨122,-12⟩ ⟨0,-2⟩ 7) (.leaf ⟨1,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_88 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-589824) (819200) (65536) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,5⟩ ⟨214,68⟩ ⟨1,-5⟩ 3)) (.leaf ⟨2,3⟩ ⟨152,0⟩ ⟨0,-1⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,7⟩ ⟨218,20⟩ ⟨1,-3⟩ 2) (.leaf ⟨3,7⟩ ⟨218,32⟩ ⟨-1,-4⟩ 4)) (.leaf ⟨0,4⟩ ⟨212,86⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,13⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))
private theorem c_89 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-589824) (884736) (65536) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY3 t_88 t_89
private theorem c_90 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-589824) (851968) (65536) (65536) t_90 = true := combine_splitY3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitY2 t_87 t_90
private theorem c_91 : checkTwoVarTree true (688128) (753664) (32768) (32768) (-589824) (851968) (65536) (65536) t_91 = true := combine_splitY2 (by decide) c_87 c_90
private def t_92 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨5,7⟩ ⟨200,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨1,4⟩ ⟨76,14⟩ ⟨0,0⟩ 6) (.leaf ⟨5,7⟩ ⟨212,-28⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,13⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_92 : checkTwoVarTree true (753664) (737280) (32768) (16384) (-589824) (851968) (65536) (65536) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨4,5⟩ ⟨202,10⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨4,5⟩ ⟨176,40⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨4,5⟩ ⟨204,-8⟩ ⟨0,0⟩ 6) (.leaf ⟨4,5⟩ ⟨200,12⟩ ⟨0,0⟩ 5)))
private theorem c_93 : checkTwoVarTree true (753664) (770048) (32768) (16384) (-589824) (851968) (65536) (65536) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (753664) (753664) (32768) (32768) (-589824) (851968) (65536) (65536) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX2 t_91 t_94
private theorem c_95 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-589824) (851968) (65536) (65536) t_95 = true := combine_splitX2 (by decide) c_91 c_94
private def t_96 : TwoVarTree := .splitY2 t_82 t_95
private theorem c_96 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-589824) (851968) (65536) (65536) t_96 = true := combine_splitY2 (by decide) c_82 c_95
private def t_97 : TwoVarTree := .splitX2 t_55 t_96
private theorem c_97 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-589824) (851968) (65536) (65536) t_97 = true := combine_splitX2 (by decide) c_55 c_96
private def t_98 : TwoVarTree := .splitY2 t_32 t_97
private theorem c_98 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-589824) (851968) (65536) (65536) t_98 = true := combine_splitY2 (by decide) c_32 c_97
private def t_99 : TwoVarTree := .splitX3 t_9 t_98
private theorem c_99 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-655360) (851968) (131072) (65536) t_99 = true := combine_splitX3 (by decide) c_9 c_98
private def t_100 : TwoVarTree := .skip
private theorem c_100 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-655360) (983040) (131072) (65536) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-655360) (917504) (131072) (131072) t_101 = true := combine_splitY3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitX3 t_0 t_101
private theorem c_102 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-786432) (917504) (262144) (131072) t_102 = true := combine_splitX3 (by decide) c_0 c_101

def s3_tree_267 : TwoVarTree := t_102
theorem s3_cert_267 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-786432) (917504) (262144) (131072) s3_tree_267 = true := c_102

end DualSmale
