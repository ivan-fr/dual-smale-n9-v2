import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨92,-38⟩ ⟨0,-1⟩ 2)))) .skip)))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨3,6⟩ ⟨108,-44⟩ ⟨0,-1⟩ 3) .skip) (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨98,-22⟩ ⟨0,-1⟩ 2) .skip) (.leaf ⟨1,6⟩ ⟨218,80⟩ ⟨3,-2⟩ 2)))) (.splitY2 (.splitY3 (.leaf ⟨0,7⟩ ⟨218,52⟩ ⟨2,-1⟩ 3) .skip) (.leaf ⟨-1,3⟩ ⟨132,74⟩ ⟨1,-1⟩ 4))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨216,88⟩ ⟨2,-1⟩ 3))) .skip)))))))
private theorem c_0 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-753664) (688128) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨154,38⟩ ⟨0,-5⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨196,40⟩ ⟨-1,-6⟩ 5) .skip) (.leaf ⟨1,3⟩ ⟨218,36⟩ ⟨-1,-6⟩ 4))))))) .skip))
private theorem c_1 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-688128) (688128) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨-1,4⟩ ⟨218,42⟩ ⟨1,-3⟩ 3) .skip) (.leaf ⟨1,2⟩ ⟨218,40⟩ ⟨0,-5⟩ 3))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨-1,22⟩ ⟨158,-14⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨2,3⟩ ⟨62,-48⟩ ⟨0,-1⟩ 2) (.leaf ⟨-1,11⟩ ⟨218,18⟩ ⟨2,-3⟩ 2))) (.leaf ⟨1,2⟩ ⟨218,28⟩ ⟨0,-3⟩ 4))))
private theorem c_2 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-704512) (671744) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨218,12⟩ ⟨0,-5⟩ 2)) .skip) (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨214,12⟩ ⟨-1,-5⟩ 2)))) (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨0,11⟩ ⟨218,66⟩ ⟨3,-2⟩ 2)) .skip) (.splitX2 (.leaf ⟨-5,13⟩ ⟨216,70⟩ ⟨2,-2⟩ 3) (.leaf ⟨-1,11⟩ ⟨218,52⟩ ⟨3,-2⟩ 2))))
private theorem c_3 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-671744) (671744) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨218,2⟩ ⟨-1,-5⟩ 5) (.leaf ⟨0,3⟩ ⟨218,78⟩ ⟨1,-3⟩ 2)) (.splitY2 (.leaf ⟨-3,11⟩ ⟨218,40⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,2⟩ ⟨152,50⟩ ⟨1,-1⟩ 2)))
private theorem c_4 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-671744) (671744) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-671744) (671744) (16384) (16384) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-688128) (671744) (32768) (16384) t_6 = true := combine_splitX3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,5⟩ ⟨180,-44⟩ ⟨1,-2⟩ 3))) .skip))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨-3,22⟩ ⟨160,8⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨154,-14⟩ ⟨-1,-3⟩ 3))) (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨-2,5⟩ ⟨182,64⟩ ⟨1,-3⟩ 2) .skip)) (.leaf ⟨-1,5⟩ ⟨218,64⟩ ⟨1,-3⟩ 3)) (.leaf ⟨-2,6⟩ ⟨218,48⟩ ⟨1,-3⟩ 3)))))
private theorem c_7 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-688128) (704512) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-688128) (688128) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨0,9⟩ ⟨218,86⟩ ⟨3,-2⟩ 2)) .skip) (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨2,17⟩ ⟨120,-22⟩ ⟨0,-1⟩ 4)) .skip) (.splitX2 (.leaf ⟨0,7⟩ ⟨192,40⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,2⟩ ⟨194,60⟩ ⟨1,-2⟩ 3))))
private theorem c_9 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-704512) (671744) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨-5,61⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,7⟩ ⟨174,44⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,3⟩ ⟨218,60⟩ ⟨1,-3⟩ 3)) (.splitY2 (.leaf ⟨0,2⟩ ⟨154,36⟩ ⟨0,-3⟩ 6) (.leaf ⟨0,2⟩ ⟨218,38⟩ ⟨0,-3⟩ 3)))
private theorem c_10 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-671744) (671744) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-688128) (671744) (32768) (16384) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨1,7⟩ ⟨218,82⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,3⟩ ⟨218,48⟩ ⟨1,-2⟩ 2)) (.leaf ⟨1,3⟩ ⟨218,62⟩ ⟨1,-3⟩ 2)) (.splitY2 (.leaf ⟨2,7⟩ ⟨128,-40⟩ ⟨0,-1⟩ 6) (.leaf ⟨1,2⟩ ⟨218,84⟩ ⟨0,-3⟩ 3)))
private theorem c_12 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-688128) (671744) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-688128) (671744) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨1,7⟩ ⟨218,50⟩ ⟨3,-3⟩ 4) (.splitX3 .skip (.leaf ⟨1,7⟩ ⟨218,44⟩ ⟨3,-4⟩ 3))) (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨218,-4⟩ ⟨1,-2⟩ 4) .skip) (.leaf ⟨1,3⟩ ⟨218,-30⟩ ⟨1,-2⟩ 3))))
private theorem c_14 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-704512) (704512) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨2,7⟩ ⟨218,16⟩ ⟨2,-3⟩ 2)) .skip) (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨3,3⟩ ⟨80,-48⟩ ⟨0,-1⟩ 3)) .skip) (.splitX2 (.leaf ⟨1,3⟩ ⟨120,16⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,2⟩ ⟨218,34⟩ ⟨-1,-5⟩ 3)))) (.splitX2 (.splitY2 (.leaf ⟨-1,2⟩ ⟨154,80⟩ ⟨1,-2⟩ 8) (.leaf ⟨-1,5⟩ ⟨192,62⟩ ⟨2,-1⟩ 3)) (.leaf ⟨1,2⟩ ⟨218,-20⟩ ⟨1,-2⟩ 4)))
private theorem c_15 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-671744) (704512) (16384) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-688128) (704512) (32768) (16384) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY3 t_13 t_16
private theorem c_17 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-688128) (688128) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .splitX2 t_8 t_17
private theorem c_18 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-688128) (688128) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_8 c_17
private def t_19 : TwoVarTree := .splitY2 t_1 t_18
private theorem c_19 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-688128) (688128) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_1 c_18
private def t_20 : TwoVarTree := .splitX3 t_0 t_19
private theorem c_20 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-720896) (688128) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_0 c_19
private def t_21 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨218,14⟩ ⟨2,-3⟩ 2))) .skip)))) .skip) (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨218,52⟩ ⟨1,-2⟩ 3))) .skip))) (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨170,12⟩ ⟨0,-2⟩ 3)) .skip) (.leaf ⟨-1,6⟩ ⟨218,90⟩ ⟨3,-2⟩ 7)))) .skip))))
private theorem c_21 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-720896) (753664) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-720896) (720896) (65536) (65536) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨2,6⟩ ⟨138,32⟩ ⟨1,-1⟩ 2)))) .skip))) (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,9⟩ ⟨218,82⟩ ⟨2,-1⟩ 3) (.leaf ⟨1,5⟩ ⟨218,64⟩ ⟨1,-3⟩ 5))) .skip) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨0,9⟩ ⟨208,36⟩ ⟨1,-3⟩ 3)) (.leaf ⟨7,7⟩ ⟨110,-68⟩ ⟨0,-1⟩ 4)) (.leaf ⟨3,7⟩ ⟨218,38⟩ ⟨1,-3⟩ 4))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,5⟩ ⟨218,60⟩ ⟨1,-3⟩ 4))) .skip))))))
private theorem c_23 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-753664) (688128) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨162,42⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨210,80⟩ ⟨1,-2⟩ 3)))) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨2,3⟩ ⟨104,-52⟩ ⟨0,-1⟩ 3) .skip) (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨104,-28⟩ ⟨0,-1⟩ 2) .skip) (.leaf ⟨1,2⟩ ⟨104,-34⟩ ⟨0,-1⟩ 2))) (.leaf ⟨0,7⟩ ⟨136,-34⟩ ⟨0,-1⟩ 5))))
private theorem c_24 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-770048) (671744) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,3⟩ ⟨218,82⟩ ⟨1,-5⟩ 4) (.splitY2 (.leaf ⟨7,14⟩ ⟨128,-76⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,2⟩ ⟨154,46⟩ ⟨0,-5⟩ 3)))) .skip)
private theorem c_25 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-737280) (671744) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨2,21⟩ ⟨128,-44⟩ ⟨0,-1⟩ 5) (.splitY2 (.leaf ⟨6,21⟩ ⟨144,-40⟩ ⟨0,-1⟩ 3) (.leaf ⟨5,39⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨218,64⟩ ⟨0,-6⟩ 7) .skip) (.splitY3 (.leaf ⟨1,3⟩ ⟨112,-22⟩ ⟨0,-1⟩ 2) (.leaf ⟨1,6⟩ ⟨112,-40⟩ ⟨0,-1⟩ 2))) (.leaf ⟨1,3⟩ ⟨104,-16⟩ ⟨0,-1⟩ 3)))
private theorem c_26 : checkTwoVarTree true (442368) (868352) (16384) (16384) (-737280) (671744) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-737280) (671744) (16384) (16384) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨2,3⟩ ⟨104,-56⟩ ⟨0,-1⟩ 5) (.leaf ⟨-1,6⟩ ⟨214,74⟩ ⟨0,-3⟩ 4)) (.splitY2 (.leaf ⟨1,4⟩ ⟨136,-36⟩ ⟨0,-1⟩ 3) (.leaf ⟨3,4⟩ ⟨184,-72⟩ ⟨0,-1⟩ 2)))
private theorem c_28 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-737280) (671744) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-737280) (671744) (16384) (16384) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX3 t_24 t_29
private theorem c_30 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-753664) (671744) (32768) (16384) t_30 = true := combine_splitX3 (by decide) c_24 c_29
private def t_31 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨116,-34⟩ ⟨0,-1⟩ 4)))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨104,-38⟩ ⟨0,-1⟩ 3))) .skip)) (.splitX2 (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨174,44⟩ ⟨0,-3⟩ 6)) (.leaf ⟨1,2⟩ ⟨218,84⟩ ⟨1,-3⟩ 3)) (.splitX3 .skip (.leaf ⟨2,3⟩ ⟨154,-6⟩ ⟨1,-2⟩ 3))) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,7⟩ ⟨120,-26⟩ ⟨0,-1⟩ 3) .skip) (.leaf ⟨2,5⟩ ⟨114,-62⟩ ⟨0,-1⟩ 3)) (.leaf ⟨2,7⟩ ⟨156,-42⟩ ⟨0,-1⟩ 4)))))
private theorem c_31 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-753664) (704512) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-753664) (688128) (32768) (32768) t_32 = true := combine_splitY3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,3⟩ ⟨150,64⟩ ⟨1,-2⟩ 4) (.leaf ⟨3,3⟩ ⟨120,-52⟩ ⟨0,-1⟩ 3))) (.leaf ⟨0,7⟩ ⟨218,90⟩ ⟨2,-1⟩ 5)) (.splitX3 .skip (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨154,50⟩ ⟨1,-2⟩ 3)) .skip) (.leaf ⟨1,4⟩ ⟨154,34⟩ ⟨1,-2⟩ 3))))
private theorem c_33 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-753664) (688128) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,5⟩ ⟨218,82⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨98,0⟩ ⟨0,-1⟩ 5)) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨-1,5⟩ ⟨208,68⟩ ⟨1,-3⟩ 4) (.leaf ⟨2,5⟩ ⟨218,80⟩ ⟨1,-4⟩ 3)) (.leaf ⟨3,2⟩ ⟨116,-64⟩ ⟨0,-1⟩ 3))))
private theorem c_34 : checkTwoVarTree true (507904) (860160) (16384) (8192) (-753664) (688128) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,3⟩ ⟨126,-66⟩ ⟨0,-1⟩ 3) (.leaf ⟨-2,6⟩ ⟨208,80⟩ ⟨1,-1⟩ 2)) (.leaf ⟨4,3⟩ ⟨192,-72⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨3,7⟩ ⟨218,36⟩ ⟨2,-1⟩ 2) (.leaf ⟨1,3⟩ ⟨218,90⟩ ⟨1,-2⟩ 4)))
private theorem c_35 : checkTwoVarTree true (507904) (876544) (16384) (8192) (-753664) (688128) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-753664) (688128) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX2 t_33 t_36
private theorem c_37 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-753664) (688128) (32768) (32768) t_37 = true := combine_splitX2 (by decide) c_33 c_36
private def t_38 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨4,5⟩ ⟨136,-68⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨150,-4⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨192,-4⟩ ⟨-2,-9⟩ 5)) (.splitX2 (.leaf ⟨3,7⟩ ⟨136,-76⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,3⟩ ⟨218,66⟩ ⟨1,-2⟩ 2)))) (.leaf ⟨1,2⟩ ⟨144,-28⟩ ⟨0,-1⟩ 4)) (.splitY2 (.leaf ⟨1,3⟩ ⟨212,90⟩ ⟨1,-1⟩ 3) (.leaf ⟨3,2⟩ ⟨210,-76⟩ ⟨0,-1⟩ 3)))
private theorem c_38 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-753664) (688128) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-753664) (688128) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX2 t_32 t_39
private theorem c_40 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-753664) (688128) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_32 c_39
private def t_41 : TwoVarTree := .splitY2 t_23 t_40
private theorem c_41 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-753664) (688128) (32768) (32768) t_41 = true := combine_splitY2 (by decide) c_23 c_40
private def t_42 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,13⟩ ⟨104,-16⟩ ⟨0,-1⟩ 3)))) .skip) (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨1,7⟩ ⟨148,60⟩ ⟨1,-2⟩ 3)) .skip)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-11,61⟩ ⟨156,32⟩ ⟨0,0⟩ 5) .skip) (.leaf ⟨4,21⟩ ⟨128,-48⟩ ⟨0,-1⟩ 3)) (.leaf ⟨7,21⟩ ⟨144,-46⟩ ⟨0,-1⟩ 4)))))
private theorem c_42 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-704512) (671744) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,8⟩ ⟨154,58⟩ ⟨1,-4⟩ 4)) (.splitY2 (.leaf ⟨0,16⟩ ⟨218,64⟩ ⟨1,-4⟩ 7) (.leaf ⟨2,10⟩ ⟨218,74⟩ ⟨1,-4⟩ 4)))))
private theorem c_43 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-671744) (671744) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨-1,60⟩ ⟨138,2⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.leaf ⟨5,41⟩ ⟨144,-30⟩ ⟨0,-1⟩ 3) (.leaf ⟨4,59⟩ ⟨136,-14⟩ ⟨0,0⟩ 5))) (.splitX2 (.leaf ⟨-1,31⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,3⟩ ⟨86,0⟩ ⟨0,-1⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨9,60⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,6⟩ ⟨216,86⟩ ⟨1,-3⟩ 3)) (.leaf ⟨1,7⟩ ⟨218,60⟩ ⟨1,-2⟩ 3)))
private theorem c_44 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-671744) (671744) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-671744) (671744) (16384) (16384) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX3 t_42 t_45
private theorem c_46 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-688128) (671744) (32768) (16384) t_46 = true := combine_splitX3 (by decide) c_42 c_45
private def t_47 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨5,21⟩ ⟨128,-50⟩ ⟨0,-1⟩ 4))) .skip) (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨8,20⟩ ⟨128,-58⟩ ⟨0,-1⟩ 4)) .skip) (.splitX2 (.leaf ⟨1,9⟩ ⟨212,50⟩ ⟨2,-1⟩ 3) (.leaf ⟨3,4⟩ ⟨218,-10⟩ ⟨-1,-4⟩ 4))))))
private theorem c_47 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-688128) (704512) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-688128) (688128) (32768) (32768) t_48 = true := combine_splitY3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,14⟩ ⟨214,48⟩ ⟨1,-3⟩ 6))) .skip) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨7,41⟩ ⟨140,-28⟩ ⟨0,-1⟩ 3)) (.leaf ⟨12,39⟩ ⟨150,-44⟩ ⟨0,-1⟩ 5)) (.splitX2 (.leaf ⟨3,10⟩ ⟨218,58⟩ ⟨1,-3⟩ 4) (.leaf ⟨4,21⟩ ⟨136,-20⟩ ⟨0,-1⟩ 3))))
private theorem c_49 : checkTwoVarTree true (475136) (802816) (16384) (16384) (-688128) (671744) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨-4,57⟩ ⟨128,38⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨-11,60⟩ ⟨144,62⟩ ⟨0,0⟩ 3) .skip))) (.splitX2 (.leaf ⟨-7,59⟩ ⟨136,38⟩ ⟨0,0⟩ 6) (.leaf ⟨3,17⟩ ⟨216,30⟩ ⟨1,-1⟩ 3)))
private theorem c_50 : checkTwoVarTree true (507904) (794624) (16384) (8192) (-688128) (671744) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-7⟩ 4) .skip) (.leaf ⟨3,2⟩ ⟨82,-16⟩ ⟨0,-1⟩ 3)) (.leaf ⟨9,9⟩ ⟨124,-74⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨1,7⟩ ⟨196,32⟩ ⟨0,-3⟩ 4) (.leaf ⟨1,2⟩ ⟨120,0⟩ ⟨0,-1⟩ 3)))
private theorem c_51 : checkTwoVarTree true (507904) (811008) (16384) (8192) (-688128) (671744) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (507904) (802816) (16384) (16384) (-688128) (671744) (32768) (16384) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitX2 t_49 t_52
private theorem c_53 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-688128) (671744) (32768) (16384) t_53 = true := combine_splitX2 (by decide) c_49 c_52
private def t_54 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨5,2⟩ ⟨86,-72⟩ ⟨0,-1⟩ 4) (.splitY2 (.leaf ⟨2,6⟩ ⟨218,56⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,2⟩ ⟨212,80⟩ ⟨1,-3⟩ 3))) (.leaf ⟨5,10⟩ ⟨218,28⟩ ⟨0,-4⟩ 3)) (.splitX3 (.leaf ⟨0,10⟩ ⟨196,56⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,2⟩ ⟨126,16⟩ ⟨0,-1⟩ 3)))
private theorem c_54 : checkTwoVarTree true (475136) (835584) (16384) (16384) (-688128) (671744) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨7,12⟩ ⟨130,-54⟩ ⟨0,-1⟩ 2) (.leaf ⟨3,6⟩ ⟨218,48⟩ ⟨0,-5⟩ 5)) (.leaf ⟨2,3⟩ ⟨200,22⟩ ⟨0,-3⟩ 4)) (.leaf ⟨1,2⟩ ⟨142,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨4,3⟩ ⟨154,-32⟩ ⟨0,-1⟩ 4))
private theorem c_55 : checkTwoVarTree true (507904) (835584) (16384) (16384) (-688128) (671744) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-688128) (671744) (32768) (16384) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitY2 t_53 t_56
private theorem c_57 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-688128) (671744) (32768) (16384) t_57 = true := combine_splitY2 (by decide) c_53 c_56
private def t_58 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,11⟩ ⟨218,70⟩ ⟨2,-1⟩ 2)) (.leaf ⟨-1,6⟩ ⟨204,68⟩ ⟨1,-2⟩ 3))) .skip) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨4,5⟩ ⟨98,-54⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨3,9⟩ ⟨204,28⟩ ⟨0,-4⟩ 3) .skip) (.splitY3 (.leaf ⟨3,6⟩ ⟨218,54⟩ ⟨0,-5⟩ 5) (.splitX3 .skip (.leaf ⟨2,3⟩ ⟨104,-8⟩ ⟨0,-1⟩ 2))))) (.leaf ⟨3,2⟩ ⟨116,-48⟩ ⟨0,-1⟩ 6))))
private theorem c_58 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-704512) (704512) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,3⟩ ⟨96,-32⟩ ⟨0,-1⟩ 2)))) .skip) (.splitY2 (.splitX2 .skip (.splitY2 (.leaf ⟨4,17⟩ ⟨218,54⟩ ⟨2,-3⟩ 2) (.splitY3 (.leaf ⟨5,4⟩ ⟨112,-48⟩ ⟨0,-1⟩ 3) .skip))) (.splitX2 (.leaf ⟨3,2⟩ ⟨90,-24⟩ ⟨0,-1⟩ 4) (.leaf ⟨9,21⟩ ⟨158,-54⟩ ⟨0,-1⟩ 3))))
private theorem c_59 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-671744) (704512) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨3,31⟩ ⟨148,-24⟩ ⟨0,-1⟩ 5) (.leaf ⟨2,5⟩ ⟨184,56⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,3⟩ ⟨82,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨2,5⟩ ⟨154,38⟩ ⟨0,-3⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨4,10⟩ ⟨218,54⟩ ⟨0,-5⟩ 4) (.leaf ⟨5,6⟩ ⟨148,-64⟩ ⟨0,-1⟩ 2)) (.leaf ⟨1,2⟩ ⟨116,16⟩ ⟨0,-1⟩ 3)))
private theorem c_60 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-671744) (704512) (16384) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-671744) (704512) (16384) (16384) t_61 = true := combine_splitY2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitX3 t_58 t_61
private theorem c_62 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-688128) (704512) (32768) (16384) t_62 = true := combine_splitX3 (by decide) c_58 c_61
private def t_63 : TwoVarTree := .splitY3 t_57 t_62
private theorem c_63 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-688128) (688128) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_57 c_62
private def t_64 : TwoVarTree := .splitX2 t_48 t_63
private theorem c_64 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-688128) (688128) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_48 c_63
private def t_65 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,17⟩ ⟨118,-16⟩ ⟨0,-1⟩ 3) .skip) (.splitY3 (.leaf ⟨0,2⟩ ⟨154,58⟩ ⟨0,-5⟩ 4) .skip)) (.leaf ⟨0,1⟩ ⟨74,0⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leaf ⟨1,4⟩ ⟨208,4⟩ ⟨-1,-3⟩ 3) (.leaf ⟨1,1⟩ ⟨218,56⟩ ⟨-1,-5⟩ 3))) (.splitX3 (.leaf ⟨1,3⟩ ⟨154,18⟩ ⟨0,-3⟩ 3) (.leaf ⟨1,2⟩ ⟨218,56⟩ ⟨0,-3⟩ 2)))
private theorem c_65 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-688128) (671744) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨154,42⟩ ⟨0,-3⟩ 4) (.leaf ⟨5,6⟩ ⟨120,-60⟩ ⟨0,-1⟩ 3))) .skip) (.splitY2 (.leaf ⟨-2,15⟩ ⟨218,24⟩ ⟨1,-3⟩ 3) (.leaf ⟨5,4⟩ ⟨218,-86⟩ ⟨1,-2⟩ 3)))
private theorem c_66 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-688128) (704512) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-688128) (688128) (32768) (32768) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,20⟩ ⟨142,-40⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨132,-4⟩ ⟨-1,-9⟩ 5)) (.leaf ⟨0,0⟩ ⟨152,-26⟩ ⟨-2,-9⟩ 7)) (.leaf ⟨3,7⟩ ⟨168,-32⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨3,22⟩ ⟨144,-36⟩ ⟨0,-1⟩ 4) (.splitY2 (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨212,74⟩ ⟨1,-2⟩ 2)) (.leaf ⟨-11,39⟩ ⟨144,48⟩ ⟨0,0⟩ 4))) .skip) (.leaf ⟨1,3⟩ ⟨218,58⟩ ⟨1,-2⟩ 3)))
private theorem c_68 : checkTwoVarTree true (442368) (860160) (16384) (8192) (-688128) (688128) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.leaf ⟨1,5⟩ ⟨154,42⟩ ⟨1,-2⟩ 3)
private theorem c_69 : checkTwoVarTree true (442368) (876544) (16384) (8192) (-688128) (688128) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (442368) (868352) (16384) (16384) (-688128) (688128) (32768) (32768) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitX2 t_67 t_70
private theorem c_71 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-688128) (688128) (32768) (32768) t_71 = true := combine_splitX2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨2,5⟩ ⟨154,8⟩ ⟨1,-2⟩ 3) (.splitY3 (.leaf ⟨1,2⟩ ⟨154,-24⟩ ⟨0,-1⟩ 2) (.leaf ⟨-1,7⟩ ⟨148,8⟩ ⟨0,-1⟩ 4))) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨154,16⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨-1,4⟩ ⟨118,12⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨154,0⟩ ⟨0,-1⟩ 2))) (.leaf ⟨1,1⟩ ⟨154,16⟩ ⟨0,-1⟩ 3)))
private theorem c_72 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-688128) (688128) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-688128) (688128) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,7⟩ ⟨166,-76⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨2,5⟩ ⟨178,24⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨109,38⟩ ⟨0,-2⟩ 3))) (.leaf ⟨5,7⟩ ⟨164,-76⟩ ⟨0,-1⟩ 6))
private theorem c_74 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-688128) (688128) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨176,16⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨154,46⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨109,39⟩ ⟨0,-2⟩ 3)) (.leaf ⟨1,2⟩ ⟨176,32⟩ ⟨0,-1⟩ 2))) (.leaf ⟨2,3⟩ ⟨208,-56⟩ ⟨0,-1⟩ 3))
private theorem c_75 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-688128) (688128) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-688128) (688128) (32768) (32768) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitX2 (.leaf ⟨1,2⟩ ⟨154,-4⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨204,80⟩ ⟨0,-1⟩ 4))
private theorem c_77 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-688128) (688128) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-688128) (688128) (32768) (32768) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX2 t_73 t_78
private theorem c_79 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-688128) (688128) (32768) (32768) t_79 = true := combine_splitX2 (by decide) c_73 c_78
private def t_80 : TwoVarTree := .splitY2 t_64 t_79
private theorem c_80 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-688128) (688128) (32768) (32768) t_80 = true := combine_splitY2 (by decide) c_64 c_79
private def t_81 : TwoVarTree := .splitX3 t_41 t_80
private theorem c_81 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-720896) (688128) (65536) (32768) t_81 = true := combine_splitX3 (by decide) c_41 c_80
private def t_82 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨166,-48⟩ ⟨0,-3⟩ 2)))))) .skip) (.splitY2 (.splitY3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨154,34⟩ ⟨1,-1⟩ 3))) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,9⟩ ⟨158,-8⟩ ⟨0,-2⟩ 4) .skip) (.leaf ⟨1,2⟩ ⟨148,-64⟩ ⟨0,-1⟩ 4)) (.splitY2 (.leaf ⟨3,4⟩ ⟨168,-68⟩ ⟨0,-1⟩ 4) (.splitY3 (.leaf ⟨1,4⟩ ⟨44,0⟩ ⟨0,0⟩ 6) (.leaf ⟨2,3⟩ ⟨218,22⟩ ⟨0,-3⟩ 2)))))))
private theorem c_82 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-753664) (753664) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .skip
private theorem c_83 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-688128) (753664) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨108,-52⟩ ⟨0,-1⟩ 3))) .skip))) (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨-1,10⟩ ⟨210,68⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,3⟩ ⟨154,34⟩ ⟨0,-3⟩ 3))) .skip) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨3,34⟩ ⟨140,0⟩ ⟨0,-2⟩ 2) .skip) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-8⟩ 7) .skip) (.splitY3 (.leaf ⟨2,3⟩ ⟨112,-12⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,9⟩ ⟨218,90⟩ ⟨2,-1⟩ 2)))) (.leaf ⟨1,6⟩ ⟨218,82⟩ ⟨1,-3⟩ 3)))))
private theorem c_84 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-688128) (737280) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨218,90⟩ ⟨2,-1⟩ 3))) .skip))))
private theorem c_85 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-688128) (770048) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-688128) (753664) (32768) (32768) t_86 = true := combine_splitY3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitX2 t_83 t_86
private theorem c_87 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-688128) (753664) (32768) (32768) t_87 = true := combine_splitX2 (by decide) c_83 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨154,26⟩ ⟨1,-1⟩ 3))) .skip)) (.splitX2 (.splitY3 (.leaf ⟨0,9⟩ ⟨142,-16⟩ ⟨0,-2⟩ 4) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨154,48⟩ ⟨1,-1⟩ 3)))) (.splitY2 (.leaf ⟨1,3⟩ ⟨218,90⟩ ⟨2,-2⟩ 3) (.leaf ⟨1,3⟩ ⟨218,-10⟩ ⟨-1,-3⟩ 3))))
private theorem c_88 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-704512) (737280) (16384) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨154,16⟩ ⟨-1,-4⟩ 3)) .skip) (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨0,2⟩ ⟨154,82⟩ ⟨1,-3⟩ 3) (.leaf ⟨1,3⟩ ⟨218,34⟩ ⟨1,-2⟩ 3)) .skip) (.leaf ⟨1,3⟩ ⟨154,26⟩ ⟨1,-1⟩ 4))) (.splitX2 (.leaf ⟨0,9⟩ ⟨158,-8⟩ ⟨0,-2⟩ 4) (.leaf ⟨3,4⟩ ⟨218,-36⟩ ⟨1,-2⟩ 3)))
private theorem c_89 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-671744) (737280) (16384) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX3 t_88 t_89
private theorem c_90 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-688128) (737280) (32768) (16384) t_90 = true := combine_splitX3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨218,50⟩ ⟨0,-3⟩ 4)))) (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨146,32⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨150,30⟩ ⟨1,-3⟩ 3))) (.splitY2 (.leaf ⟨1,3⟩ ⟨218,90⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,3⟩ ⟨218,0⟩ ⟨0,-3⟩ 2)))))
private theorem c_91 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-688128) (770048) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-688128) (753664) (32768) (32768) t_92 = true := combine_splitY3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.splitX3 (.splitY3 (.leaf ⟨2,5⟩ ⟨218,42⟩ ⟨1,-3⟩ 4) .skip) (.leaf ⟨-1,8⟩ ⟨218,80⟩ ⟨1,-3⟩ 3)) (.leaf ⟨1,4⟩ ⟨218,56⟩ ⟨1,-3⟩ 4)) (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨218,36⟩ ⟨0,-3⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,2⟩ ⟨218,8⟩ ⟨0,-3⟩ 3)))))) (.splitY2 (.leaf ⟨1,3⟩ ⟨154,26⟩ ⟨1,-2⟩ 3) (.splitY3 (.leaf ⟨-1,4⟩ ⟨208,84⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,4⟩ ⟨190,64⟩ ⟨1,-1⟩ 5))))
private theorem c_93 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-688128) (753664) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX2 (.leaf ⟨1,3⟩ ⟨218,76⟩ ⟨1,-3⟩ 6) (.leaf ⟨3,8⟩ ⟨218,18⟩ ⟨2,-3⟩ 3))
private theorem c_94 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-688128) (753664) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-688128) (753664) (32768) (32768) t_95 = true := combine_splitY2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitX2 t_92 t_95
private theorem c_96 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-688128) (753664) (32768) (32768) t_96 = true := combine_splitX2 (by decide) c_92 c_95
private def t_97 : TwoVarTree := .splitY2 t_87 t_96
private theorem c_97 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-688128) (753664) (32768) (32768) t_97 = true := combine_splitY2 (by decide) c_87 c_96
private def t_98 : TwoVarTree := .splitX3 t_82 t_97
private theorem c_98 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-720896) (753664) (65536) (32768) t_98 = true := combine_splitX3 (by decide) c_82 c_97
private def t_99 : TwoVarTree := .splitY3 t_81 t_98
private theorem c_99 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-720896) (720896) (65536) (65536) t_99 = true := combine_splitY3 (by decide) c_81 c_98
private def t_100 : TwoVarTree := .splitX2 t_22 t_99
private theorem c_100 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-720896) (720896) (65536) (65536) t_100 = true := combine_splitX2 (by decide) c_22 c_99

def s3_tree_252 : TwoVarTree := t_100
theorem s3_cert_252 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-720896) (720896) (65536) (65536) s3_tree_252 = true := c_100

end DualSmale
