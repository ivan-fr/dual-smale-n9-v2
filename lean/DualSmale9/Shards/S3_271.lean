import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (655360) (851968) (131072) (65536) (-917504) (917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨214,70⟩ ⟨1,-1⟩ 3))))) .skip)) .skip) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨3,3⟩ ⟨190,-16⟩ ⟨1,-2⟩ 4)) (.splitY2 (.leaf ⟨3,5⟩ ⟨218,2⟩ ⟨1,-1⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨3,5⟩ ⟨210,-6⟩ ⟨-1,-3⟩ 5) (.leaf ⟨3,5⟩ ⟨218,14⟩ ⟨-1,-3⟩ 6)) .skip)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,3⟩ ⟨162,10⟩ ⟨0,-2⟩ 4) (.splitY2 (.leaf ⟨1,3⟩ ⟨212,84⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨60,0⟩ ⟨0,-1⟩ 3)))) .skip)))
private theorem c_1 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-720896) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨2,9⟩ ⟨218,74⟩ ⟨2,-2⟩ 5) .skip)) (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨7,13⟩ ⟨218,34⟩ ⟨3,-5⟩ 2)) .skip) (.splitY2 (.leaf ⟨5,13⟩ ⟨218,50⟩ ⟨2,-5⟩ 3) (.leaf ⟨10,13⟩ ⟨170,-18⟩ ⟨0,-6⟩ 2)))) (.splitX3 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨4,5⟩ ⟨178,-24⟩ ⟨-1,-3⟩ 4)) .skip))))
private theorem c_2 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-622592) (819200) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,12⟩ ⟨218,86⟩ ⟨1,-4⟩ 3) (.leaf ⟨3,9⟩ ⟨218,44⟩ ⟨-1,-5⟩ 4)) (.leaf ⟨5,9⟩ ⟨218,42⟩ ⟨1,-3⟩ 2)) (.leaf ⟨2,5⟩ ⟨154,8⟩ ⟨1,-1⟩ 5)) (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,7⟩ ⟨216,74⟩ ⟨1,-3⟩ 4)) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨2,6⟩ ⟨154,32⟩ ⟨-1,-4⟩ 4)) (.splitX2 (.leaf ⟨3,6⟩ ⟨218,28⟩ ⟨-1,-4⟩ 3) (.leaf ⟨2,7⟩ ⟨218,84⟩ ⟨2,-1⟩ 2)))))
private theorem c_3 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-557056) (819200) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,11⟩ ⟨218,86⟩ ⟨1,-2⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨4,11⟩ ⟨218,14⟩ ⟨1,-2⟩ 2)) (.leaf ⟨1,5⟩ ⟨154,18⟩ ⟨1,-1⟩ 3))) (.splitY3 (.leaf ⟨1,2⟩ ⟨148,32⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,4⟩ ⟨154,50⟩ ⟨1,-1⟩ 4)))
private theorem c_4 : checkTwoVarTree true (573440) (802816) (16384) (16384) (-557056) (819200) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-557056) (819200) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-589824) (819200) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨2,5⟩ ⟨218,34⟩ ⟨1,-2⟩ 4) .skip) (.leaf ⟨2,6⟩ ⟨218,48⟩ ⟨0,-3⟩ 8)) .skip) (.splitY3 (.leaf ⟨1,4⟩ ⟨214,58⟩ ⟨1,-2⟩ 6) (.leaf ⟨1,4⟩ ⟨212,76⟩ ⟨1,-3⟩ 4))) (.splitY2 (.leaf ⟨-1,9⟩ ⟨218,90⟩ ⟨2,-1⟩ 3) (.leaf ⟨2,3⟩ ⟨212,12⟩ ⟨0,-2⟩ 3)))
private theorem c_7 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-622592) (819200) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,6⟩ ⟨214,36⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨1,4⟩ ⟨162,14⟩ ⟨0,-2⟩ 6) (.leaf ⟨2,6⟩ ⟨218,40⟩ ⟨0,-3⟩ 2))) (.leaf ⟨3,5⟩ ⟨218,-8⟩ ⟨1,-2⟩ 3)) (.leaf ⟨2,7⟩ ⟨218,22⟩ ⟨1,-2⟩ 3))
private theorem c_8 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-557056) (819200) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-589824) (819200) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY2 t_6 t_9
private theorem c_10 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-589824) (819200) (65536) (32768) t_10 = true := combine_splitY2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨214,56⟩ ⟨0,-2⟩ 3))))) .skip)
private theorem c_11 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-622592) (884736) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨2,4⟩ ⟨216,44⟩ ⟨0,-3⟩ 2))) (.splitY2 (.leaf ⟨2,3⟩ ⟨210,-20⟩ ⟨0,-2⟩ 3) (.leaf ⟨4,7⟩ ⟨218,20⟩ ⟨2,-4⟩ 2)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨154,32⟩ ⟨1,-2⟩ 2))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨170,4⟩ ⟨0,-2⟩ 4) .skip) (.leaf ⟨2,5⟩ ⟨218,56⟩ ⟨1,-3⟩ 2)) (.leaf ⟨2,3⟩ ⟨218,6⟩ ⟨1,-2⟩ 4)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨4,7⟩ ⟨218,-10⟩ ⟨2,-4⟩ 3)))))
private theorem c_12 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-557056) (884736) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-589824) (884736) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY3 t_10 t_13
private theorem c_14 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-589824) (851968) (65536) (65536) t_14 = true := combine_splitY3 (by decide) c_10 c_13
private def t_15 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨8,13⟩ ⟨218,10⟩ ⟨2,-5⟩ 3) (.leaf ⟨2,5⟩ ⟨86,10⟩ ⟨0,-2⟩ 2)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨2,3⟩ ⟨86,12⟩ ⟨0,-2⟩ 2)))) (.leaf ⟨3,5⟩ ⟨218,22⟩ ⟨1,-1⟩ 4)) (.leaf ⟨5,9⟩ ⟨218,26⟩ ⟨1,-3⟩ 3))
private theorem c_15 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-622592) (819200) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,5⟩ ⟨212,-24⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨8,12⟩ ⟨218,6⟩ ⟨1,-6⟩ 2) (.leaf ⟨4,3⟩ ⟨200,-40⟩ ⟨0,-1⟩ 3))) (.leaf ⟨4,3⟩ ⟨212,-32⟩ ⟨0,-1⟩ 5)) (.leaf ⟨3,5⟩ ⟨214,20⟩ ⟨0,-1⟩ 5))
private theorem c_16 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-557056) (819200) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-589824) (819200) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨1,3⟩ ⟨204,6⟩ ⟨1,-2⟩ 5) (.leaf ⟨-1,6⟩ ⟨148,72⟩ ⟨0,-1⟩ 5))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,7⟩ ⟨218,44⟩ ⟨1,-3⟩ 3) .skip) (.splitY3 (.leaf ⟨0,5⟩ ⟨214,78⟩ ⟨1,-1⟩ 4) (.leaf ⟨3,3⟩ ⟨154,-18⟩ ⟨-1,-2⟩ 4))) (.leaf ⟨3,5⟩ ⟨154,2⟩ ⟨0,-2⟩ 3)))
private theorem c_18 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-589824) (884736) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-589824) (851968) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,5⟩ ⟨218,48⟩ ⟨0,-3⟩ 3) (.leaf ⟨1,5⟩ ⟨210,70⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,3⟩ ⟨200,72⟩ ⟨0,-1⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨2,4⟩ ⟨212,32⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,32⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨212,48⟩ ⟨0,-1⟩ 2)))
private theorem c_20 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-589824) (819200) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨2,4⟩ ⟨218,4⟩ ⟨-1,-3⟩ 5) (.leaf ⟨1,3⟩ ⟨212,76⟩ ⟨0,-1⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,4⟩ ⟨214,68⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,4⟩ ⟨57,10⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨200,72⟩ ⟨0,-1⟩ 4)))
private theorem c_21 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-589824) (884736) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-589824) (851968) (65536) (65536) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-589824) (851968) (65536) (65536) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitX2 t_14 t_23
private theorem c_24 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-589824) (851968) (65536) (65536) t_24 = true := combine_splitX2 (by decide) c_14 c_23
private def t_25 : TwoVarTree := .splitX3 t_1 t_24
private theorem c_25 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-655360) (851968) (131072) (65536) t_25 = true := combine_splitX3 (by decide) c_1 c_24
private def t_26 : TwoVarTree := .skip
private theorem c_26 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-655360) (983040) (131072) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-655360) (917504) (131072) (131072) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨2,5⟩ ⟨218,42⟩ ⟨2,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨132,26⟩ ⟨0,-1⟩ 4)) (.leaf ⟨2,4⟩ ⟨218,72⟩ ⟨1,-1⟩ 3))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨132,24⟩ ⟨0,-3⟩ 3) (.leaf ⟨-1,1⟩ ⟨218,40⟩ ⟨0,-2⟩ 2)) (.leaf ⟨0,0⟩ ⟨64,-8⟩ ⟨0,-1⟩ 4))) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨148,56⟩ ⟨0,-1⟩ 3) .skip)) .skip) .skip))
private theorem c_28 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-720896) (851968) (65536) (65536) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨3,4⟩ ⟨218,6⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,4⟩ ⟨212,84⟩ ⟨1,-2⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨148,-40⟩ ⟨0,-1⟩ 6) (.splitY2 (.leaf ⟨1,2⟩ ⟨212,16⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-64⟩ ⟨0,-1⟩ 2))))
private theorem c_29 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-589824) (819200) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨152,48⟩ ⟨1,-2⟩ 3) (.splitY2 (.leaf ⟨1,2⟩ ⟨109,2⟩ ⟨0,-1⟩ 2) (.leaf ⟨1,2⟩ ⟨212,56⟩ ⟨1,-2⟩ 2))) (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨154,12⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,3⟩ ⟨212,72⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,2⟩ ⟨214,32⟩ ⟨0,-2⟩ 4)))
private theorem c_30 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-589824) (884736) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-589824) (851968) (65536) (65536) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨200,-48⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,32⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-64⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨218,-32⟩ ⟨1,-2⟩ 2) (.leaf ⟨1,1⟩ ⟨96,-32⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨212,-48⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨176,-48⟩ ⟨0,-1⟩ 3))))
private theorem c_32 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-589824) (851968) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (557056) (884736) (32768) (32768) (-589824) (851968) (65536) (65536) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨160,16⟩ ⟨0,-1⟩ 4) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,16⟩ ⟨0,-1⟩ 2) .skip)) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨200,16⟩ ⟨0,-1⟩ 2) .skip) (.splitX2 (.leaf ⟨1,2⟩ ⟨200,0⟩ ⟨0,-1⟩ 2) .skip))) .skip)
private theorem c_34 : checkTwoVarTree true (622592) (884736) (32768) (32768) (-589824) (851968) (65536) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-589824) (851968) (65536) (65536) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX3 t_28 t_35
private theorem c_36 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-655360) (851968) (131072) (65536) t_36 = true := combine_splitX3 (by decide) c_28 c_35
private def t_37 : TwoVarTree := .skip
private theorem c_37 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-655360) (983040) (131072) (65536) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-655360) (917504) (131072) (131072) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_27 t_38
private theorem c_39 : checkTwoVarTree true (589824) (851968) (65536) (65536) (-655360) (917504) (131072) (131072) t_39 = true := combine_splitY2 (by decide) c_27 c_38
private def t_40 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨2,5⟩ ⟨208,46⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,3⟩ ⟨200,80⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨0,-1⟩ 3))) .skip) .skip) .skip)
private theorem c_40 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-720896) (851968) (65536) (65536) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨200,72⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨212,16⟩ ⟨-1,-1⟩ 8)) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_41 : checkTwoVarTree true (688128) (802816) (32768) (16384) (-589824) (819200) (65536) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨2,5⟩ ⟨200,48⟩ ⟨0,-1⟩ 3) (.leaf ⟨2,3⟩ ⟨176,16⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨0,4⟩ ⟨58,21⟩ ⟨0,0⟩ 3) (.leaf ⟨1,3⟩ ⟨200,64⟩ ⟨0,-1⟩ 2)) (.leaf ⟨4,3⟩ ⟨204,-28⟩ ⟨0,0⟩ 2)))
private theorem c_42 : checkTwoVarTree true (688128) (802816) (32768) (16384) (-589824) (884736) (65536) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (688128) (802816) (32768) (16384) (-589824) (851968) (65536) (65536) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (688128) (835584) (32768) (16384) (-589824) (851968) (65536) (65536) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (688128) (819200) (32768) (32768) (-589824) (851968) (65536) (65536) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .skip
private theorem c_46 : checkTwoVarTree true (753664) (819200) (32768) (32768) (-589824) (851968) (65536) (65536) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-589824) (851968) (65536) (65536) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX3 t_40 t_47
private theorem c_48 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-655360) (851968) (131072) (65536) t_48 = true := combine_splitX3 (by decide) c_40 c_47
private def t_49 : TwoVarTree := .skip
private theorem c_49 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-655360) (983040) (131072) (65536) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-655360) (917504) (131072) (131072) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .skip
private theorem c_51 : checkTwoVarTree true (720896) (884736) (65536) (32768) (-655360) (917504) (131072) (131072) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (720896) (851968) (65536) (65536) (-655360) (917504) (131072) (131072) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitX2 t_39 t_52
private theorem c_53 : checkTwoVarTree true (655360) (851968) (131072) (65536) (-655360) (917504) (131072) (131072) t_53 = true := combine_splitX2 (by decide) c_39 c_52
private def t_54 : TwoVarTree := .splitX3 t_0 t_53
private theorem c_54 : checkTwoVarTree true (655360) (851968) (131072) (65536) (-786432) (917504) (262144) (131072) t_54 = true := combine_splitX3 (by decide) c_0 c_53

def s3_tree_271 : TwoVarTree := t_54
theorem s3_cert_271 : checkTwoVarTree true (655360) (851968) (131072) (65536) (-786432) (917504) (262144) (131072) s3_tree_271 = true := c_54

end DualSmale
