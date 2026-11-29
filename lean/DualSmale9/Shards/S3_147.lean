import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (589824) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨21,60⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨12,13⟩ ⟨1,0⟩ ⟨176,-56⟩ 4)) (.splitY3 (.leaf ⟨7,14⟩ ⟨1,0⟩ ⟨194,20⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3)) (.leafQ3 6))))
private theorem c_1 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (557056) (802816) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨11,30⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.leaf ⟨12,17⟩ ⟨1,0⟩ ⟨202,-34⟩ 4)) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) (.leaf ⟨8,15⟩ ⟨1,0⟩ ⟨216,34⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) (.leaf ⟨4,13⟩ ⟨1,0⟩ ⟨208,80⟩ 4))))
private theorem c_2 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (557056) (802816) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (557056) (802816) (32768) (16384) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨9,9⟩ ⟨1,-1⟩ ⟨208,-64⟩ 4)) .skip) (.splitY2 (.leaf ⟨7,6⟩ ⟨1,-1⟩ ⟨206,-58⟩ 6) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 8)) .skip) (.leafQ3 5)))
private theorem c_4 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (557056) (802816) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨11,9⟩ ⟨1,-1⟩ ⟨218,-78⟩ 7) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨142,6⟩ 8) (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨212,18⟩ 5)) (.leafQ3 6))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨5,9⟩ ⟨1,-1⟩ ⟨172,24⟩ 5) (.leaf ⟨5,11⟩ ⟨1,-1⟩ ⟨194,32⟩ 4)) (.leaf ⟨5,9⟩ ⟨1,-1⟩ ⟨188,24⟩ 8)) (.leaf ⟨5,5⟩ ⟨1,-1⟩ ⟨218,-30⟩ 4)))
private theorem c_5 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (557056) (802816) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (557056) (802816) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (557056) (802816) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,4⟩ ⟨1,-2⟩ ⟨128,0⟩ 6) (.leaf ⟨4,6⟩ ⟨1,-2⟩ ⟨146,0⟩ 5)) (.leaf ⟨11,14⟩ ⟨1,0⟩ ⟨200,-48⟩ 3)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.leafQ3 5) (.leafQ3 3)))
private theorem c_8 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (540672) (835584) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) (.leafQ3 3)) (.leaf ⟨4,9⟩ ⟨1,0⟩ ⟨154,22⟩ 2))
private theorem c_9 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (573440) (835584) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (557056) (835584) (32768) (16384) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨11,14⟩ ⟨1,0⟩ ⟨216,-26⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-2⟩ ⟨128,0⟩ 4) (.leaf ⟨1,6⟩ ⟨1,-1⟩ ⟨172,52⟩ 5))) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) (.leafQ3 3))) (.splitY3 (.leaf ⟨9,14⟩ ⟨1,0⟩ ⟨218,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5)))
private theorem c_11 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (557056) (835584) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (557056) (835584) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨2,3⟩ ⟨1,-1⟩ ⟨178,2⟩ 6) .skip) (.leaf ⟨5,6⟩ ⟨1,-1⟩ ⟨218,-20⟩ 4)) (.leafQ3 5)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨178,18⟩ 3)) (.leaf ⟨5,7⟩ ⟨1,-1⟩ ⟨218,10⟩ 3)) (.leafQ3 5)))
private theorem c_13 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (557056) (835584) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (557056) (835584) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY3 t_7 t_14
private theorem c_15 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (557056) (819200) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_7 c_14
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 7)) (.leaf ⟨3,9⟩ ⟨1,0⟩ ⟨154,66⟩ 3)) (.leafQ3 6)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) (.leaf ⟨5,16⟩ ⟨1,0⟩ ⟨218,58⟩ 3)) (.leafQ3 6)))
private theorem c_16 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (622592) (802816) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨3,9⟩ ⟨1,0⟩ ⟨154,34⟩ 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨7,10⟩ ⟨1,-1⟩ ⟨218,6⟩ 3)) (.leafQ3 3)))
private theorem c_17 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (622592) (802816) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (622592) (802816) (32768) (16384) t_18 = true := combine_splitY2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leaf ⟨4,12⟩ ⟨1,0⟩ ⟨218,78⟩ 3)) (.splitX3 (.leafQ3 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 8))) (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨4,6⟩ ⟨1,-1⟩ ⟨218,42⟩ 4)) (.splitX3 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨214,90⟩ 6))))
private theorem c_19 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (622592) (835584) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (622592) (819200) (32768) (32768) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX3 t_15 t_20
private theorem c_21 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (589824) (819200) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_15 c_20
private def t_22 : TwoVarTree := .splitX2 t_0 t_21
private theorem c_22 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (589824) (819200) (65536) (32768) t_22 = true := combine_splitX2 (by decide) c_0 c_21
private def t_23 : TwoVarTree := .skip
private theorem c_23 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (589824) (819200) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨200,2⟩ 5)) (.leafQ3 4)) (.leafQ3 5)) (.splitY3 (.leaf ⟨6,7⟩ ⟨1,-1⟩ ⟨218,-10⟩ 5) (.leafQ3 3)))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 5) (.leafQ3 3))) .skip))
private theorem c_24 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (557056) (819200) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 3))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 2))) .skip))
private theorem c_25 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (622592) (819200) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (589824) (819200) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_23 t_26
private theorem c_27 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (589824) (819200) (65536) (32768) t_27 = true := combine_splitX2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := .splitY2 t_22 t_27
private theorem c_28 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (589824) (819200) (65536) (32768) t_28 = true := combine_splitY2 (by decide) c_22 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (589824) (884736) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨2,9⟩ ⟨1,0⟩ ⟨208,50⟩ 3) (.leafQ3 3)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leaf ⟨3,11⟩ ⟨1,0⟩ ⟨218,72⟩ 3) (.leaf ⟨2,10⟩ ⟨1,0⟩ ⟨218,74⟩ 3)) (.leafQ3 3)))
private theorem c_30 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (557056) (868352) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leaf ⟨3,5⟩ ⟨1,-1⟩ ⟨218,42⟩ 4)))
private theorem c_31 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (557056) (868352) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (557056) (868352) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨4,8⟩ ⟨1,0⟩ ⟨218,10⟩ 3) (.leaf ⟨5,12⟩ ⟨0,0⟩ ⟨136,0⟩ 5)) (.splitX3 (.leafQ3 3) .skip)) (.splitX2 (.leafQ3 6) (.leafQ3 8)))
private theorem c_33 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (557056) (901120) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (557056) (884736) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨5,10⟩ ⟨1,0⟩ ⟨218,34⟩ 2) .skip) (.splitX3 (.leaf ⟨3,6⟩ ⟨1,-1⟩ ⟨218,42⟩ 2) .skip)) (.splitX2 (.leafQ3 4) (.leafQ3 4))) .skip)
private theorem c_35 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (622592) (884736) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (589824) (884736) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX2 t_29 t_36
private theorem c_37 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (589824) (884736) (65536) (32768) t_37 = true := combine_splitX2 (by decide) c_29 c_36
private def t_38 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leaf ⟨3,4⟩ ⟨1,-1⟩ ⟨218,10⟩ 3))) .skip) (.splitY2 (.splitX2 .skip (.leafQ3 3)) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) .skip) .skip)))
private theorem c_38 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (589824) (884736) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (589824) (884736) (65536) (32768) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY3 t_28 t_39
private theorem c_40 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (589824) (851968) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_28 c_39
private def t_41 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) (.leaf ⟨7,11⟩ ⟨0,0⟩ ⟨116,0⟩ 3)) (.splitX3 (.leaf ⟨7,12⟩ ⟨1,-1⟩ ⟨218,34⟩ 6) .skip)) (.splitX2 (.leafQ3 4) (.leafQ3 4))) .skip) .skip)) (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) .skip) .skip) .skip))) .skip)
private theorem c_41 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (720896) (851968) (65536) (65536) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (655360) (851968) (131072) (65536) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨23,61⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨13,22⟩ ⟨1,0⟩ ⟨218,-24⟩ 4)) (.splitY3 (.leaf ⟨9,22⟩ ⟨1,0⟩ ⟨218,38⟩ 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3)))) .skip)
private theorem c_43 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (557056) (802816) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨4,13⟩ ⟨1,-1⟩ ⟨186,40⟩ 4) (.leaf ⟨6,16⟩ ⟨1,-1⟩ ⟨218,38⟩ 3)) (.splitX2 (.splitX3 (.leaf ⟨2,6⟩ ⟨1,-2⟩ ⟨200,32⟩ 3) (.leaf ⟨2,6⟩ ⟨1,-2⟩ ⟨202,40⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,-2⟩ ⟨128,0⟩ 8))) (.splitY2 (.leaf ⟨8,12⟩ ⟨1,-1⟩ ⟨218,6⟩ 3) (.leafQ3 6)))
private theorem c_44 : checkTwoVarTree true (-753664) (622592) (32768) (32768) (540672) (802816) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.leaf ⟨8,12⟩ ⟨1,-1⟩ ⟨218,24⟩ 4) (.leafQ3 6))
private theorem c_45 : checkTwoVarTree true (-753664) (622592) (32768) (32768) (573440) (802816) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-753664) (622592) (32768) (32768) (557056) (802816) (32768) (16384) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨12,11⟩ ⟨0,-1⟩ ⟨154,-76⟩ 4) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨0,-1⟩ ⟨116,-28⟩ 5) (.leaf ⟨7,9⟩ ⟨0,-1⟩ ⟨146,-36⟩ 4))) (.splitY2 .skip (.leafQ3 6))) (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip))
private theorem c_47 : checkTwoVarTree true (-688128) (622592) (32768) (32768) (557056) (802816) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (557056) (802816) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY2 t_43 t_48
private theorem c_49 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (557056) (802816) (32768) (16384) t_49 = true := combine_splitY2 (by decide) c_43 c_48
private def t_50 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨5,14⟩ ⟨1,-1⟩ ⟨218,50⟩ 6) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.leaf ⟨4,9⟩ ⟨1,-1⟩ ⟨218,26⟩ 3)) (.leafQ3 6)) (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨7,6⟩ ⟨0,-1⟩ ⟨178,-56⟩ 5)) .skip) .skip)))
private theorem c_50 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (557056) (835584) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (557056) (819200) (32768) (32768) t_51 = true := combine_splitY3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4)) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨8,12⟩ ⟨1,-1⟩ ⟨218,32⟩ 3) (.leaf ⟨5,12⟩ ⟨1,-1⟩ ⟨218,42⟩ 3)) (.leaf ⟨8,12⟩ ⟨1,-1⟩ ⟨218,20⟩ 7)) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip)))
private theorem c_52 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (622592) (819200) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (589824) (819200) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .skip
private theorem c_54 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (589824) (819200) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (589824) (819200) (65536) (32768) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨2,6⟩ ⟨1,-2⟩ ⟨208,28⟩ 5) (.leafQ3 3)) (.leafQ3 4)) (.leafQ3 5)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_56 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (557056) (802816) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨0,-1⟩ ⟨64,0⟩ 5)) (.leafQ3 4)) (.leafQ3 5)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_57 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (557056) (802816) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (557056) (802816) (32768) (16384) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨7,6⟩ ⟨0,-1⟩ ⟨140,-80⟩ 7)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨7,6⟩ ⟨0,-1⟩ ⟨156,-80⟩ 5)) (.leafQ3 3)))
private theorem c_59 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (557056) (802816) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (557056) (802816) (32768) (16384) t_60 = true := combine_splitY2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 3)) (.splitX3 (.leafQ3 5) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_61 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (557056) (835584) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (557056) (819200) (32768) (32768) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leaf ⟨4,11⟩ ⟨1,-1⟩ ⟨154,32⟩ 4) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_63 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (622592) (802816) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_64 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (622592) (835584) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (622592) (819200) (32768) (32768) t_65 = true := combine_splitY3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX3 t_62 t_65
private theorem c_66 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (589824) (819200) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_62 c_65
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨4,12⟩ ⟨0,-1⟩ ⟨152,-10⟩ 4) .skip) (.leafQ3 4)) (.leafQ3 5)) (.splitY3 (.leafQ3 4) .skip)) .skip)
private theorem c_67 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (557056) (802816) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leaf ⟨3,7⟩ ⟨0,-4⟩ ⟨218,68⟩ 7)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leaf ⟨4,5⟩ ⟨0,-1⟩ ⟨154,-30⟩ 6) (.leaf ⟨4,3⟩ ⟨0,-1⟩ ⟨154,-40⟩ 4)) (.leafQ3 3)))
private theorem c_68 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (557056) (802816) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (557056) (802816) (32768) (16384) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) .skip)))
private theorem c_70 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (557056) (835584) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (557056) (819200) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 2) .skip))) (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)))
private theorem c_72 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (622592) (819200) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (589824) (819200) (65536) (32768) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX2 t_66 t_73
private theorem c_74 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (589824) (819200) (65536) (32768) t_74 = true := combine_splitX2 (by decide) c_66 c_73
private def t_75 : TwoVarTree := .splitY2 t_55 t_74
private theorem c_75 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (589824) (819200) (65536) (32768) t_75 = true := combine_splitY2 (by decide) c_55 c_74
private def t_76 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip)) .skip) .skip) .skip)
private theorem c_76 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (589824) (884736) (65536) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.leafQ3 4) (.leafQ3 4)))
private theorem c_77 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (557056) (868352) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 2) (.leafQ3 2)))
private theorem c_78 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (557056) (901120) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (557056) (884736) (32768) (32768) t_79 = true := combine_splitY3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leafQ3 5)) .skip)
private theorem c_80 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (622592) (884736) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (589824) (884736) (65536) (32768) t_81 = true := combine_splitX3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) .skip)) .skip) .skip)
private theorem c_82 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (589824) (884736) (65536) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (589824) (884736) (65536) (32768) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY2 t_76 t_83
private theorem c_84 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (589824) (884736) (65536) (32768) t_84 = true := combine_splitY2 (by decide) c_76 c_83
private def t_85 : TwoVarTree := .splitY3 t_75 t_84
private theorem c_85 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (589824) (851968) (65536) (65536) t_85 = true := combine_splitY3 (by decide) c_75 c_84
private def t_86 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) .skip)) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leafQ3 7)) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 5)) .skip) .skip))) .skip)
private theorem c_86 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (720896) (851968) (65536) (65536) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (655360) (851968) (131072) (65536) t_87 = true := combine_splitX3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitX2 t_42 t_87
private theorem c_88 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (655360) (851968) (131072) (65536) t_88 = true := combine_splitX2 (by decide) c_42 c_87
private def t_89 : TwoVarTree := .skip
private theorem c_89 : checkTwoVarTree true (-917504) (917504) (131072) (131072) (655360) (851968) (131072) (65536) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 4) (.leafQ3 3))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 2))) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 4)) .skip) (.splitY2 (.splitX2 .skip (.leafQ3 2)) .skip)))
private theorem c_90 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (589824) (819200) (65536) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_91 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (557056) (802816) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4)))
private theorem c_92 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (557056) (835584) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (557056) (819200) (32768) (32768) t_93 = true := combine_splitY3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 3) (.leafQ3 2))))
private theorem c_94 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (622592) (819200) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (589824) (819200) (65536) (32768) t_95 = true := combine_splitX3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitX2 t_90 t_95
private theorem c_96 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (589824) (819200) (65536) (32768) t_96 = true := combine_splitX2 (by decide) c_90 c_95
private def t_97 : TwoVarTree := .skip
private theorem c_97 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (589824) (819200) (65536) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY2 t_96 t_97
private theorem c_98 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (589824) (819200) (65536) (32768) t_98 = true := combine_splitY2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) .skip) (.splitY2 (.splitX2 .skip (.leafQ3 2)) .skip)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) .skip))
private theorem c_99 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (589824) (884736) (65536) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 4) (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 3) (.leafQ3 2))))
private theorem c_100 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (557056) (884736) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) .skip)
private theorem c_101 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (622592) (884736) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX3 t_100 t_101
private theorem c_102 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (589824) (884736) (65536) (32768) t_102 = true := combine_splitX3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitX2 t_99 t_102
private theorem c_103 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (589824) (884736) (65536) (32768) t_103 = true := combine_splitX2 (by decide) c_99 c_102
private def t_104 : TwoVarTree := .skip
private theorem c_104 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (589824) (884736) (65536) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (589824) (884736) (65536) (32768) t_105 = true := combine_splitY2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitY3 t_98 t_105
private theorem c_106 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (589824) (851968) (65536) (65536) t_106 = true := combine_splitY3 (by decide) c_98 c_105
private def t_107 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) .skip) .skip)) .skip) .skip)
private theorem c_107 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (720896) (851968) (65536) (65536) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX3 t_106 t_107
private theorem c_108 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (655360) (851968) (131072) (65536) t_108 = true := combine_splitX3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitX2 t_89 t_108
private theorem c_109 : checkTwoVarTree true (-786432) (917504) (262144) (131072) (655360) (851968) (131072) (65536) t_109 = true := combine_splitX2 (by decide) c_89 c_108
private def t_110 : TwoVarTree := .splitY2 t_88 t_109
private theorem c_110 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (655360) (851968) (131072) (65536) t_110 = true := combine_splitY2 (by decide) c_88 c_109
private def t_111 : TwoVarTree := .skip
private theorem c_111 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (655360) (983040) (131072) (65536) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY3 t_110 t_111
private theorem c_112 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (655360) (917504) (131072) (131072) t_112 = true := combine_splitY3 (by decide) c_110 c_111
private def t_113 : TwoVarTree := .skip
private theorem c_113 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (917504) (917504) (131072) (131072) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX3 t_112 t_113
private theorem c_114 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (786432) (917504) (262144) (131072) t_114 = true := combine_splitX3 (by decide) c_112 c_113

def s3_tree_147 : TwoVarTree := t_114
theorem s3_cert_147 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (786432) (917504) (262144) (131072) s3_tree_147 = true := c_114

end DualSmale
