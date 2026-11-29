import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨154,30⟩ ⟨1,-2⟩ 2))))) .skip) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,7⟩ ⟨218,36⟩ ⟨3,-6⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,3⟩ ⟨218,-8⟩ ⟨1,-2⟩ 6) (.leaf ⟨1,2⟩ ⟨214,44⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨1,2⟩ ⟨212,12⟩ ⟨0,-2⟩ 3) (.leaf ⟨1,3⟩ ⟨218,22⟩ ⟨0,-2⟩ 2))))))) .skip))
private theorem c_0 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-720896) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨154,32⟩ ⟨2,-3⟩ 2)) .skip) (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨218,60⟩ ⟨1,-3⟩ 4) .skip) (.leaf ⟨2,2⟩ ⟨218,-42⟩ ⟨1,-4⟩ 3))))) .skip)))
private theorem c_1 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-622592) (819200) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-557056) (819200) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨218,12⟩ ⟨2,-5⟩ 3))) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨-2,10⟩ ⟨218,40⟩ ⟨5,-4⟩ 3)) .skip))) (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,5⟩ ⟨148,-28⟩ ⟨1,-4⟩ 4) .skip) (.splitX2 (.leaf ⟨1,2⟩ ⟨218,-14⟩ ⟨1,-7⟩ 2) (.leaf ⟨0,8⟩ ⟨174,-8⟩ ⟨1,-3⟩ 2))) (.splitY2 (.splitX2 (.leaf ⟨-1,4⟩ ⟨210,-8⟩ ⟨0,-4⟩ 5) (.leaf ⟨-1,3⟩ ⟨218,30⟩ ⟨2,-5⟩ 3)) (.leaf ⟨1,3⟩ ⟨182,-4⟩ ⟨2,-4⟩ 3)))))
private theorem c_3 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-557056) (802816) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨218,2⟩ ⟨2,-5⟩ 7)) .skip))))
private theorem c_4 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-557056) (835584) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-557056) (819200) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨218,54⟩ ⟨2,-3⟩ 3)) .skip)) (.splitX2 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,2⟩ ⟨109,5⟩ ⟨1,-2⟩ 2) .skip) (.leaf ⟨0,3⟩ ⟨154,6⟩ ⟨0,-3⟩ 2)) (.leaf ⟨0,3⟩ ⟨154,28⟩ ⟨2,-3⟩ 2)) (.splitY2 (.leaf ⟨-1,5⟩ ⟨218,58⟩ ⟨3,-3⟩ 3) (.leaf ⟨1,2⟩ ⟨154,20⟩ ⟨1,-2⟩ 2))))
private theorem c_6 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-573440) (802816) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨-2,5⟩ ⟨154,36⟩ ⟨2,-3⟩ 5)) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨-1,4⟩ ⟨142,24⟩ ⟨1,-2⟩ 3) .skip) (.leaf ⟨0,4⟩ ⟨200,28⟩ ⟨1,-3⟩ 3)) (.leaf ⟨1,2⟩ ⟨218,24⟩ ⟨1,-4⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨154,-12⟩ ⟨1,-3⟩ 3) (.leaf ⟨1,2⟩ ⟨154,-22⟩ ⟨1,-3⟩ 2)) (.leaf ⟨1,1⟩ ⟨214,4⟩ ⟨1,-3⟩ 4)))
private theorem c_7 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-540672) (802816) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-557056) (802816) (32768) (16384) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨0,3⟩ ⟨218,68⟩ ⟨3,-4⟩ 6) .skip))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨154,14⟩ ⟨2,-4⟩ 3)) (.leaf ⟨0,4⟩ ⟨218,20⟩ ⟨2,-5⟩ 4))))
private theorem c_9 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-557056) (835584) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-557056) (819200) (32768) (32768) t_10 = true := combine_splitY3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_5 t_10
private theorem c_11 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-557056) (819200) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitY2 t_2 t_11
private theorem c_12 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-557056) (819200) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_2 c_11
private def t_13 : TwoVarTree := .splitX3 t_1 t_12
private theorem c_13 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-589824) (819200) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_1 c_12
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-589824) (884736) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-589824) (851968) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨218,-6⟩ ⟨0,-3⟩ 3))) .skip) (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨1,4⟩ ⟨212,52⟩ ⟨1,-2⟩ 2)) .skip) (.splitX2 (.leaf ⟨1,5⟩ ⟨148,20⟩ ⟨1,-1⟩ 3) (.leaf ⟨2,3⟩ ⟨162,6⟩ ⟨0,-2⟩ 2)))))) .skip))
private theorem c_16 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-622592) (819200) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨154,58⟩ ⟨2,-2⟩ 2)) .skip) (.leaf ⟨1,7⟩ ⟨218,40⟩ ⟨3,-4⟩ 7))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨-1,10⟩ ⟨218,86⟩ ⟨4,-3⟩ 4) (.splitX3 .skip (.leaf ⟨1,4⟩ ⟨216,88⟩ ⟨2,-3⟩ 5)))) (.splitX2 (.leaf ⟨0,3⟩ ⟨154,70⟩ ⟨2,-2⟩ 3) (.leaf ⟨1,2⟩ ⟨216,12⟩ ⟨1,-2⟩ 4))))
private theorem c_17 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-622592) (802816) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨218,52⟩ ⟨2,-3⟩ 2))) .skip) (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨218,-28⟩ ⟨0,-4⟩ 3) .skip) (.leaf ⟨2,2⟩ ⟨218,-4⟩ ⟨1,-3⟩ 2)))))
private theorem c_18 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-622592) (835584) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-622592) (819200) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨1,5⟩ ⟨214,2⟩ ⟨0,-2⟩ 4)) .skip) (.leaf ⟨1,3⟩ ⟨218,20⟩ ⟨0,-4⟩ 4)) (.splitX3 .skip (.splitY3 (.leaf ⟨0,5⟩ ⟨218,54⟩ ⟨2,-3⟩ 4) .skip))) (.splitY2 (.leaf ⟨1,3⟩ ⟨154,52⟩ ⟨1,-2⟩ 5) (.leaf ⟨2,3⟩ ⟨214,6⟩ ⟨0,-3⟩ 3))) (.splitX2 (.leaf ⟨0,3⟩ ⟨218,56⟩ ⟨1,-3⟩ 5) (.leaf ⟨0,3⟩ ⟨214,66⟩ ⟨1,-1⟩ 6)))
private theorem c_20 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-622592) (819200) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-622592) (819200) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_16 t_21
private theorem c_22 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-622592) (819200) (32768) (32768) t_22 = true := combine_splitY2 (by decide) c_16 c_21
private def t_23 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨2,3⟩ ⟨218,10⟩ ⟨0,-3⟩ 3))) .skip))) (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨2,12⟩ ⟨109,-4⟩ ⟨2,-4⟩ 3)) .skip) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨2,7⟩ ⟨218,20⟩ ⟨1,-4⟩ 2) .skip) (.leaf ⟨1,6⟩ ⟨218,24⟩ ⟨0,-3⟩ 4)) (.leaf ⟨0,5⟩ ⟨154,18⟩ ⟨1,-2⟩ 3))))) .skip)
private theorem c_23 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-557056) (819200) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨2,7⟩ ⟨216,68⟩ ⟨1,-3⟩ 3)) .skip)) (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨4,9⟩ ⟨218,-20⟩ ⟨0,-4⟩ 2) (.leaf ⟨2,6⟩ ⟨214,52⟩ ⟨1,-2⟩ 2))) .skip) (.splitY2 (.leaf ⟨1,6⟩ ⟨98,2⟩ ⟨0,-2⟩ 3) (.leaf ⟨1,10⟩ ⟨218,84⟩ ⟨2,-2⟩ 3))))
private theorem c_24 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-557056) (802816) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitY3 (.leaf ⟨-1,5⟩ ⟨150,84⟩ ⟨1,-2⟩ 6) .skip) (.splitX2 (.leaf ⟨0,7⟩ ⟨202,40⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,5⟩ ⟨212,52⟩ ⟨1,-2⟩ 2))) (.leaf ⟨1,5⟩ ⟨154,2⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨2,7⟩ ⟨154,8⟩ ⟨1,-2⟩ 3) (.leaf ⟨2,5⟩ ⟨216,56⟩ ⟨0,-2⟩ 5)))
private theorem c_25 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-557056) (802816) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-557056) (802816) (32768) (16384) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨214,56⟩ ⟨1,-2⟩ 3)) .skip))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,8⟩ ⟨218,56⟩ ⟨2,-2⟩ 3))) .skip)) (.splitX2 (.splitY3 (.leaf ⟨1,7⟩ ⟨218,24⟩ ⟨2,-3⟩ 5) .skip) (.splitY2 (.leaf ⟨1,3⟩ ⟨218,32⟩ ⟨0,-4⟩ 4) (.leaf ⟨4,3⟩ ⟨214,-56⟩ ⟨1,-2⟩ 4)))))
private theorem c_27 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-557056) (835584) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-557056) (819200) (32768) (32768) t_28 = true := combine_splitY3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX2 t_23 t_28
private theorem c_29 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-557056) (819200) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_23 c_28
private def t_30 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitY3 (.leaf ⟨0,4⟩ ⟨212,48⟩ ⟨1,-3⟩ 3) .skip) (.leaf ⟨2,3⟩ ⟨218,-4⟩ ⟨0,-4⟩ 3)) (.leaf ⟨1,3⟩ ⟨218,0⟩ ⟨0,-4⟩ 3)) (.splitY2 (.leaf ⟨-1,6⟩ ⟨218,86⟩ ⟨1,-4⟩ 3) (.leaf ⟨1,5⟩ ⟨218,40⟩ ⟨2,-2⟩ 3)))
private theorem c_30 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-557056) (802816) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨2,4⟩ ⟨218,26⟩ ⟨1,-4⟩ 4) .skip)) (.splitX2 (.splitY3 (.leaf ⟨1,4⟩ ⟨218,40⟩ ⟨2,-4⟩ 6) .skip) (.splitY2 (.leaf ⟨-1,6⟩ ⟨218,88⟩ ⟨3,-3⟩ 3) (.leaf ⟨1,3⟩ ⟨218,24⟩ ⟨2,-3⟩ 3))))
private theorem c_31 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-557056) (835584) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-557056) (819200) (32768) (32768) t_32 = true := combine_splitY3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨210,0⟩ ⟨0,-2⟩ 5) (.leaf ⟨-1,5⟩ ⟨218,32⟩ ⟨2,-4⟩ 4)) (.leaf ⟨1,1⟩ ⟨109,-4⟩ ⟨0,-2⟩ 3)) (.splitY2 (.leaf ⟨1,3⟩ ⟨218,-12⟩ ⟨0,-4⟩ 3) (.leaf ⟨1,2⟩ ⟨154,40⟩ ⟨1,-2⟩ 2)))
private theorem c_33 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-557056) (819200) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-557056) (819200) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,5⟩ ⟨204,88⟩ ⟨2,-1⟩ 5) (.leaf ⟨2,2⟩ ⟨154,-10⟩ ⟨0,-3⟩ 4)) (.leaf ⟨1,5⟩ ⟨218,88⟩ ⟨2,-3⟩ 3)) (.splitY2 (.leaf ⟨2,3⟩ ⟨218,28⟩ ⟨1,-2⟩ 5) (.leaf ⟨2,3⟩ ⟨214,40⟩ ⟨0,-2⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,3⟩ ⟨214,72⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨216,16⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,1⟩ ⟨148,-64⟩ ⟨0,-1⟩ 4)))
private theorem c_35 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-557056) (819200) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-557056) (819200) (32768) (32768) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitY2 t_29 t_36
private theorem c_37 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-557056) (819200) (32768) (32768) t_37 = true := combine_splitY2 (by decide) c_29 c_36
private def t_38 : TwoVarTree := .splitX3 t_22 t_37
private theorem c_38 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-589824) (819200) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_22 c_37
private def t_39 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨154,-2⟩ ⟨1,-2⟩ 2)) (.leaf ⟨2,3⟩ ⟨218,-52⟩ ⟨1,-2⟩ 3)))))
private theorem c_39 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-622592) (884736) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨216,72⟩ ⟨1,-3⟩ 3)) .skip)))) .skip))
private theorem c_40 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-557056) (884736) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨218,40⟩ ⟨2,-3⟩ 4)))) (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨154,-22⟩ ⟨0,-3⟩ 2)) .skip) (.splitY2 (.leaf ⟨1,3⟩ ⟨216,-10⟩ ⟨2,-3⟩ 5) (.leaf ⟨1,1⟩ ⟨109,4⟩ ⟨1,-2⟩ 2))))) .skip)
private theorem c_41 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-557056) (884736) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY3 (.leaf ⟨0,2⟩ ⟨140,20⟩ ⟨1,-3⟩ 4) .skip)) .skip) (.splitY2 (.leaf ⟨2,3⟩ ⟨216,-30⟩ ⟨1,-3⟩ 6) (.leaf ⟨2,3⟩ ⟨214,-22⟩ ⟨0,-3⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨154,-12⟩ ⟨1,-2⟩ 3) .skip) (.leaf ⟨0,3⟩ ⟨214,-12⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨1,2⟩ ⟨216,40⟩ ⟨2,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨212,24⟩ ⟨1,-1⟩ 3))))
private theorem c_42 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-557056) (884736) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-557056) (884736) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitY2 t_40 t_43
private theorem c_44 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-557056) (884736) (32768) (32768) t_44 = true := combine_splitY2 (by decide) c_40 c_43
private def t_45 : TwoVarTree := .splitX3 t_39 t_44
private theorem c_45 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-589824) (884736) (65536) (32768) t_45 = true := combine_splitX3 (by decide) c_39 c_44
private def t_46 : TwoVarTree := .splitY3 t_38 t_45
private theorem c_46 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-589824) (851968) (65536) (65536) t_46 = true := combine_splitY3 (by decide) c_38 c_45
private def t_47 : TwoVarTree := .splitX2 t_15 t_46
private theorem c_47 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-589824) (851968) (65536) (65536) t_47 = true := combine_splitX2 (by decide) c_15 c_46
private def t_48 : TwoVarTree := .splitX3 t_0 t_47
private theorem c_48 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-655360) (851968) (131072) (65536) t_48 = true := combine_splitX3 (by decide) c_0 c_47
private def t_49 : TwoVarTree := .skip
private theorem c_49 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-655360) (983040) (131072) (65536) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-655360) (917504) (131072) (131072) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,2⟩ ⟨214,-62⟩ ⟨2,-4⟩ 5) .skip)) (.splitY2 .skip (.splitY3 (.leaf ⟨-1,3⟩ ⟨218,20⟩ ⟨3,-3⟩ 4) .skip)))) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨210,-36⟩ ⟨1,-2⟩ 5)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨218,72⟩ ⟨4,-3⟩ 3) .skip) (.leaf ⟨-1,2⟩ ⟨218,38⟩ ⟨2,-3⟩ 5)) (.leaf ⟨0,2⟩ ⟨214,30⟩ ⟨1,-2⟩ 4))) .skip)))
private theorem c_51 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-720896) (851968) (65536) (65536) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨3,3⟩ ⟨218,-60⟩ ⟨2,-7⟩ 2))) .skip)) (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨-1,2⟩ ⟨194,52⟩ ⟨3,-3⟩ 6)) .skip) (.splitY2 (.splitY3 (.leaf ⟨-1,3⟩ ⟨154,16⟩ ⟨1,-3⟩ 3) .skip) (.leaf ⟨0,2⟩ ⟨82,2⟩ ⟨1,-3⟩ 2)))) .skip)
private theorem c_52 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-622592) (819200) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,4⟩ ⟨218,26⟩ ⟨3,-5⟩ 4) (.leaf ⟨0,4⟩ ⟨170,-8⟩ ⟨2,-5⟩ 2)) (.leaf ⟨0,2⟩ ⟨154,-18⟩ ⟨1,-4⟩ 3)) (.splitY2 (.leaf ⟨1,2⟩ ⟨154,-26⟩ ⟨0,-3⟩ 4) (.leaf ⟨1,2⟩ ⟨182,16⟩ ⟨2,-3⟩ 3)))
private theorem c_53 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-557056) (802816) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨214,-22⟩ ⟨1,-4⟩ 3)) .skip) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨214,26⟩ ⟨2,-5⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨154,-22⟩ ⟨1,-5⟩ 6) (.leaf ⟨0,4⟩ ⟨212,-4⟩ ⟨2,-5⟩ 3)) (.splitY2 (.leaf ⟨1,8⟩ ⟨218,-18⟩ ⟨4,-8⟩ 3) (.leaf ⟨1,4⟩ ⟨218,-10⟩ ⟨3,-7⟩ 2))))
private theorem c_54 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-557056) (835584) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-557056) (819200) (32768) (32768) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX3 t_52 t_55
private theorem c_56 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-589824) (819200) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_52 c_55
private def t_57 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨97,-26⟩ ⟨0,-2⟩ 6)) .skip))) .skip))
private theorem c_57 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-589824) (884736) (65536) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-589824) (851968) (65536) (65536) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨218,-26⟩ ⟨1,-4⟩ 4) (.leaf ⟨-1,5⟩ ⟨218,-36⟩ ⟨1,-4⟩ 5)) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨218,-10⟩ ⟨3,-7⟩ 3))) (.splitY3 (.leaf ⟨1,1⟩ ⟨214,-38⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,2⟩ ⟨218,-2⟩ ⟨1,-3⟩ 8))) (.splitY2 (.leaf ⟨1,1⟩ ⟨154,-38⟩ ⟨0,-3⟩ 5) (.splitY3 (.leaf ⟨1,2⟩ ⟨204,-84⟩ ⟨1,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨214,-16⟩ ⟨1,-3⟩ 3))))
private theorem c_59 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-622592) (819200) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨212,-48⟩ ⟨1,-5⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨212,-46⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,2⟩ ⟨212,-52⟩ ⟨1,-6⟩ 3))) (.leaf ⟨0,1⟩ ⟨212,-24⟩ ⟨1,-5⟩ 6)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨156,0⟩ ⟨1,-2⟩ 2) (.leaf ⟨1,3⟩ ⟨218,-2⟩ ⟨3,-6⟩ 3)) (.leaf ⟨0,1⟩ ⟨124,4⟩ ⟨1,-2⟩ 3)))
private theorem c_60 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-557056) (819200) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-589824) (819200) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨212,-54⟩ ⟨2,-5⟩ 4) .skip))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,3⟩ ⟨152,8⟩ ⟨3,-5⟩ 4)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,3⟩ ⟨212,-44⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,2⟩ ⟨212,-28⟩ ⟨2,-7⟩ 3)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨218,-10⟩ ⟨3,-7⟩ 4) .skip) (.leaf ⟨-2,4⟩ ⟨154,-4⟩ ⟨1,-3⟩ 8))))
private theorem c_62 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-589824) (884736) (65536) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-589824) (851968) (65536) (65536) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY2 t_58 t_63
private theorem c_64 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-589824) (851968) (65536) (65536) t_64 = true := combine_splitY2 (by decide) c_58 c_63
private def t_65 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨2,7⟩ ⟨218,-30⟩ ⟨3,-6⟩ 2)) (.leaf ⟨1,2⟩ ⟨154,-42⟩ ⟨0,-3⟩ 3)) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨-2,4⟩ ⟨216,28⟩ ⟨3,-3⟩ 5)))) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,4⟩ ⟨218,22⟩ ⟨1,-4⟩ 2) (.leaf ⟨0,3⟩ ⟨218,72⟩ ⟨2,-3⟩ 2)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨206,38⟩ ⟨1,-3⟩ 2)))) (.splitY3 (.leaf ⟨0,3⟩ ⟨218,-20⟩ ⟨1,-4⟩ 3) (.leaf ⟨1,2⟩ ⟨210,6⟩ ⟨1,-3⟩ 3))))
private theorem c_65 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-622592) (819200) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨154,-26⟩ ⟨1,-3⟩ 3) (.splitX3 (.leaf ⟨3,6⟩ ⟨218,-12⟩ ⟨4,-9⟩ 3) (.leaf ⟨1,2⟩ ⟨150,-32⟩ ⟨0,-2⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨212,-32⟩ ⟨1,-3⟩ 3) (.leaf ⟨2,4⟩ ⟨218,-18⟩ ⟨3,-6⟩ 4))) (.splitY2 (.leaf ⟨0,2⟩ ⟨218,36⟩ ⟨1,-4⟩ 5) (.leaf ⟨0,2⟩ ⟨208,32⟩ ⟨1,-2⟩ 3)))
private theorem c_66 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-557056) (819200) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-589824) (819200) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitY3 (.leaf ⟨1,2⟩ ⟨154,-42⟩ ⟨0,-4⟩ 3) .skip)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨186,6⟩ ⟨1,-4⟩ 3)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨-1,4⟩ ⟨218,6⟩ ⟨2,-5⟩ 4) .skip) (.leaf ⟨0,2⟩ ⟨216,44⟩ ⟨3,-3⟩ 5))))
private theorem c_68 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-589824) (884736) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-589824) (851968) (65536) (65536) t_69 = true := combine_splitY3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨214,-62⟩ ⟨0,-3⟩ 3) (.splitY3 (.leaf ⟨1,4⟩ ⟨218,6⟩ ⟨3,-5⟩ 2) (.leaf ⟨-1,3⟩ ⟨218,-48⟩ ⟨2,-3⟩ 4))) (.leaf ⟨2,4⟩ ⟨218,-18⟩ ⟨3,-5⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨192,-24⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨200,0⟩ ⟨1,-2⟩ 2)) (.splitY2 (.leaf ⟨0,1⟩ ⟨128,-40⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨112,-60⟩ ⟨0,-1⟩ 3))))
private theorem c_70 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-589824) (819200) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-1,3⟩ ⟨218,-16⟩ ⟨3,-5⟩ 4)) (.leaf ⟨0,2⟩ ⟨218,-14⟩ ⟨2,-5⟩ 6)) (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨184,4⟩ ⟨2,-3⟩ 5) (.leaf ⟨1,1⟩ ⟨214,-68⟩ ⟨2,-6⟩ 3)) (.splitY2 (.leaf ⟨1,2⟩ ⟨212,-86⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,1⟩ ⟨148,-16⟩ ⟨1,-2⟩ 3))))
private theorem c_71 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-589824) (884736) (65536) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY3 t_70 t_71
private theorem c_72 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-589824) (851968) (65536) (65536) t_72 = true := combine_splitY3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY2 t_69 t_72
private theorem c_73 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-589824) (851968) (65536) (65536) t_73 = true := combine_splitY2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := .splitX2 t_64 t_73
private theorem c_74 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-589824) (851968) (65536) (65536) t_74 = true := combine_splitX2 (by decide) c_64 c_73
private def t_75 : TwoVarTree := .splitX3 t_51 t_74
private theorem c_75 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-655360) (851968) (131072) (65536) t_75 = true := combine_splitX3 (by decide) c_51 c_74
private def t_76 : TwoVarTree := .skip
private theorem c_76 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-655360) (983040) (131072) (65536) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY3 t_75 t_76
private theorem c_77 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-655360) (917504) (131072) (131072) t_77 = true := combine_splitY3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨188,76⟩ ⟨4,-3⟩ 4) .skip) (.leaf ⟨0,1⟩ ⟨212,80⟩ ⟨5,-3⟩ 3)) (.leaf ⟨0,3⟩ ⟨218,-72⟩ ⟨1,-2⟩ 5))) .skip) .skip) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨52,8⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨128,16⟩ ⟨0,0⟩ 3))) .skip) .skip))
private theorem c_78 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-720896) (851968) (65536) (65536) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,5⟩ ⟨200,-32⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,3⟩ ⟨210,-56⟩ ⟨2,-4⟩ 3)) (.leaf ⟨0,1⟩ ⟨208,-54⟩ ⟨-1,-2⟩ 3)) (.splitY2 (.leaf ⟨0,3⟩ ⟨208,-48⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨212,-56⟩ ⟨1,-2⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨200,-64⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨176,-80⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨1,-2⟩ 5)))
private theorem c_79 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-589824) (819200) (65536) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨154,-40⟩ ⟨3,-5⟩ 5) (.leaf ⟨0,1⟩ ⟨200,-32⟩ ⟨3,-5⟩ 4)) (.leaf ⟨0,2⟩ ⟨154,-2⟩ ⟨3,-5⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,3⟩ ⟨212,-48⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨200,-64⟩ ⟨1,-3⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨214,-70⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨120,-32⟩ ⟨1,-3⟩ 4))))
private theorem c_80 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-589824) (884736) (65536) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-589824) (851968) (65536) (65536) t_81 = true := combine_splitY3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .skip
private theorem c_82 : checkTwoVarTree true (294912) (1032192) (32768) (16384) (-589824) (851968) (65536) (65536) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (-589824) (851968) (65536) (65536) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨148,-72⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨112,32⟩ ⟨1,-1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,-32⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨200,40⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨200,-32⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨200,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨128,16⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨204,40⟩ ⟨3,-3⟩ 4)))) .skip)
private theorem c_84 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (-589824) (851968) (65536) (65536) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-589824) (851968) (65536) (65536) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitX3 t_78 t_85
private theorem c_86 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-655360) (851968) (131072) (65536) t_86 = true := combine_splitX3 (by decide) c_78 c_85
private def t_87 : TwoVarTree := .skip
private theorem c_87 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-655360) (983040) (131072) (65536) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-655360) (917504) (131072) (131072) t_88 = true := combine_splitY3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitY2 t_77 t_88
private theorem c_89 : checkTwoVarTree true (327680) (983040) (65536) (65536) (-655360) (917504) (131072) (131072) t_89 = true := combine_splitY2 (by decide) c_77 c_88
private def t_90 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,3⟩ ⟨218,36⟩ ⟨1,-3⟩ 4) (.leaf ⟨1,2⟩ ⟨212,-78⟩ ⟨0,-2⟩ 3)) (.leaf ⟨-1,2⟩ ⟨154,54⟩ ⟨1,-2⟩ 3))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨214,-48⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨216,-32⟩ ⟨1,-1⟩ 2))) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨218,-32⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨212,40⟩ ⟨0,-1⟩ 3))) .skip) .skip))
private theorem c_90 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-720896) (851968) (65536) (65536) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,3⟩ ⟨218,48⟩ ⟨2,-3⟩ 5) (.splitY2 (.leaf ⟨1,3⟩ ⟨218,48⟩ ⟨1,-3⟩ 2) (.leaf ⟨1,2⟩ ⟨214,56⟩ ⟨1,-2⟩ 2))) (.splitX2 (.leaf ⟨1,2⟩ ⟨218,56⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨212,-76⟩ ⟨0,-3⟩ 3)))
private theorem c_91 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-589824) (819200) (65536) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨212,16⟩ ⟨3,-3⟩ 4)) (.leaf ⟨1,2⟩ ⟨218,26⟩ ⟨2,-2⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨0,3⟩ ⟨202,24⟩ ⟨2,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨204,-76⟩ ⟨1,-4⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨214,-54⟩ ⟨0,-3⟩ 5) (.leaf ⟨1,2⟩ ⟨212,-48⟩ ⟨2,-3⟩ 2))))
private theorem c_92 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-589824) (884736) (65536) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-589824) (851968) (65536) (65536) t_93 = true := combine_splitY3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨212,-32⟩ ⟨1,-3⟩ 2) (.splitY2 (.leaf ⟨1,2⟩ ⟨214,-64⟩ ⟨0,-1⟩ 2) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨168,16⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨1,-1⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨212,-48⟩ ⟨2,-4⟩ 2) (.leaf ⟨0,1⟩ ⟨112,32⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨200,-72⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨112,32⟩ ⟨0,0⟩ 3))))
private theorem c_94 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-589824) (851968) (65536) (65536) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (425984) (950272) (32768) (32768) (-589824) (851968) (65536) (65536) t_95 = true := combine_splitY2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨218,16⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨200,-48⟩ ⟨0,-1⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-72⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨214,-24⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨200,0⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨212,-56⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨64,2⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_96 : checkTwoVarTree true (491520) (950272) (32768) (32768) (-589824) (851968) (65536) (65536) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-589824) (851968) (65536) (65536) t_97 = true := combine_splitX2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitX3 t_90 t_97
private theorem c_98 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-655360) (851968) (131072) (65536) t_98 = true := combine_splitX3 (by decide) c_90 c_97
private def t_99 : TwoVarTree := .skip
private theorem c_99 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-655360) (983040) (131072) (65536) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-655360) (917504) (131072) (131072) t_100 = true := combine_splitY3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .skip
private theorem c_101 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (-655360) (917504) (131072) (131072) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (458752) (983040) (65536) (65536) (-655360) (917504) (131072) (131072) t_102 = true := combine_splitY2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitX2 t_89 t_102
private theorem c_103 : checkTwoVarTree true (393216) (983040) (131072) (65536) (-655360) (917504) (131072) (131072) t_103 = true := combine_splitX2 (by decide) c_89 c_102
private def t_104 : TwoVarTree := .splitY2 t_50 t_103
private theorem c_104 : checkTwoVarTree true (393216) (917504) (131072) (131072) (-655360) (917504) (131072) (131072) t_104 = true := combine_splitY2 (by decide) c_50 c_103

def s3_tree_258 : TwoVarTree := t_104
theorem s3_cert_258 : checkTwoVarTree true (393216) (917504) (131072) (131072) (-655360) (917504) (131072) (131072) s3_tree_258 = true := c_104

end DualSmale
