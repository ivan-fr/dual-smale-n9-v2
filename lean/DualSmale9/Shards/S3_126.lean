import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨12,-63⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-3,-128⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨25,-125⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,-128⟩ 3)))
private theorem c_0 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (425984) (802816) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨12,-63⟩ 3) (.splitY3 (.leaf ⟨96,12⟩ ⟨0,0⟩ ⟨53,-164⟩ 3) (.leaf ⟨12,61⟩ ⟨0,0⟩ ⟨128,-12⟩ 4))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,-125⟩ 3) (.splitY3 (.leaf ⟨-1,76⟩ ⟨0,0⟩ ⟨136,24⟩ 3) (.leaf ⟨13,62⟩ ⟨0,0⟩ ⟨132,-14⟩ 4))))
private theorem c_1 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (425984) (802816) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (425984) (802816) (32768) (16384) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,62⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨-1,64⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨11,62⟩ ⟨0,0⟩ ⟨128,-16⟩ 5) (.leaf ⟨9,64⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨3,62⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨1,64⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨6,31⟩ ⟨0,0⟩ ⟨64,-10⟩ 6) .skip)))
private theorem c_3 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (425984) (835584) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,63⟩ ⟨0,0⟩ ⟨140,4⟩ 5) (.splitY2 (.leaf ⟨-1,49⟩ ⟨0,0⟩ ⟨120,2⟩ 5) (.splitX2 (.leaf ⟨0,3⟩ ⟨1,-1⟩ ⟨140,52⟩ 3) (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨212,52⟩ 3)))) (.splitY3 (.leaf ⟨10,63⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨5,23⟩ ⟨0,-1⟩ ⟨144,-28⟩ 4) (.leaf ⟨7,21⟩ ⟨0,-1⟩ ⟨158,-42⟩ 4)) (.leaf ⟨5,15⟩ ⟨0,-1⟩ ⟨136,-36⟩ 6))))
private theorem c_4 : checkTwoVarTree true (-753664) (622592) (32768) (32768) (425984) (835584) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨3,63⟩ ⟨0,0⟩ ⟨144,2⟩ 6) (.leaf ⟨1,66⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨12,63⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.leaf ⟨6,7⟩ ⟨0,-1⟩ ⟨144,-66⟩ 4) (.leaf ⟨6,7⟩ ⟨0,-1⟩ ⟨136,-80⟩ 4))))
private theorem c_5 : checkTwoVarTree true (-688128) (622592) (32768) (32768) (425984) (835584) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (425984) (835584) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (425984) (835584) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitY3 t_2 t_7
private theorem c_8 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (425984) (819200) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨9,68⟩ ⟨0,0⟩ ⟨124,2⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,-64⟩ 3)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,-128⟩ 3) (.leaf ⟨13,62⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitX3 (.splitY3 (.leaf ⟨13,24⟩ ⟨1,-1⟩ ⟨218,-6⟩ 5) (.leaf ⟨5,63⟩ ⟨0,0⟩ ⟨128,0⟩ 8)) (.splitY3 (.splitY2 .skip (.leaf ⟨16,61⟩ ⟨0,0⟩ ⟨130,-22⟩ 5)) .skip)))
private theorem c_9 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (491520) (802816) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.leaf ⟨3,31⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.splitY2 (.leaf ⟨5,62⟩ ⟨0,0⟩ ⟨144,2⟩ 6) (.splitX2 (.leaf ⟨4,37⟩ ⟨0,-1⟩ ⟨140,-8⟩ 5) (.leaf ⟨12,29⟩ ⟨0,-1⟩ ⟨160,-46⟩ 4))))
private theorem c_10 : checkTwoVarTree true (-753664) (622592) (32768) (32768) (475136) (802816) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.leaf ⟨15,61⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨3,10⟩ ⟨1,-1⟩ ⟨194,34⟩ 4) (.leaf ⟨3,12⟩ ⟨1,-1⟩ ⟨192,62⟩ 4)) (.splitX2 (.leaf ⟨3,8⟩ ⟨1,-1⟩ ⟨198,20⟩ 3) (.splitX3 (.leaf ⟨1,6⟩ ⟨1,-3⟩ ⟨218,60⟩ 3) (.leaf ⟨1,1⟩ ⟨0,-3⟩ ⟨184,0⟩ 4)))))
private theorem c_11 : checkTwoVarTree true (-753664) (622592) (32768) (32768) (507904) (802816) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-753664) (622592) (32768) (32768) (491520) (802816) (32768) (16384) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨7,62⟩ ⟨0,0⟩ ⟨132,-2⟩ 6) (.leaf ⟨5,64⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨8,31⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨78,0⟩ 4) (.leaf ⟨5,7⟩ ⟨0,-1⟩ ⟨122,-16⟩ 3)) .skip) (.splitX2 (.leaf ⟨4,3⟩ ⟨0,-1⟩ ⟨124,-34⟩ 5) (.leaf ⟨9,6⟩ ⟨0,-1⟩ ⟨148,-84⟩ 3)))))
private theorem c_13 : checkTwoVarTree true (-688128) (622592) (32768) (32768) (491520) (802816) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (491520) (802816) (32768) (16384) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_9 t_14
private theorem c_15 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (491520) (802816) (32768) (16384) t_15 = true := combine_splitY2 (by decide) c_9 c_14
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨19,62⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨1,6⟩ ⟨1,-2⟩ ⟨208,40⟩ 3) (.leaf ⟨1,6⟩ ⟨1,-1⟩ ⟨180,52⟩ 3)) (.leaf ⟨6,5⟩ ⟨0,-1⟩ ⟨124,-60⟩ 4))) (.leaf ⟨-4,19⟩ ⟨1,0⟩ ⟨192,78⟩ 4)) (.splitY3 (.leaf ⟨5,14⟩ ⟨1,-1⟩ ⟨218,34⟩ 6) (.leaf ⟨7,12⟩ ⟨1,-1⟩ ⟨218,16⟩ 3))) .skip)
private theorem c_16 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (491520) (835584) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨5,36⟩ ⟨0,-1⟩ ⟨160,-20⟩ 6) (.leaf ⟨3,22⟩ ⟨0,-1⟩ ⟨128,-8⟩ 5)) (.splitX2 (.leaf ⟨3,8⟩ ⟨0,-1⟩ ⟨98,-20⟩ 4) (.leaf ⟨3,22⟩ ⟨0,-1⟩ ⟨140,-12⟩ 5))) (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 4)) (.leafQ3 4)))
private theorem c_17 : checkTwoVarTree true (-753664) (622592) (32768) (32768) (475136) (835584) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨2,6⟩ ⟨1,-1⟩ ⟨154,50⟩ 3) (.leafQ3 5)) (.leafQ3 6)) (.splitY2 (.leafQ3 4) (.leaf ⟨3,7⟩ ⟨0,-1⟩ ⟨132,-32⟩ 7)))
private theorem c_18 : checkTwoVarTree true (-753664) (622592) (32768) (32768) (507904) (835584) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-753664) (622592) (32768) (32768) (491520) (835584) (32768) (16384) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨6,5⟩ ⟨0,-1⟩ ⟨138,-62⟩ 4) .skip) (.splitX2 (.leafQ3 5) (.leafQ3 6))) (.splitY2 .skip (.leafQ3 4))) (.splitY3 (.splitY2 .skip (.leafQ3 6)) (.leaf ⟨-1,13⟩ ⟨1,0⟩ ⟨184,90⟩ 4)))
private theorem c_20 : checkTwoVarTree true (-688128) (622592) (32768) (32768) (491520) (835584) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (491520) (835584) (32768) (16384) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_16 t_21
private theorem c_22 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (491520) (835584) (32768) (16384) t_22 = true := combine_splitY2 (by decide) c_16 c_21
private def t_23 : TwoVarTree := .splitY3 t_15 t_22
private theorem c_23 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (491520) (819200) (32768) (32768) t_23 = true := combine_splitY3 (by decide) c_15 c_22
private def t_24 : TwoVarTree := .splitX3 t_8 t_23
private theorem c_24 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (458752) (819200) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_8 c_23
private def t_25 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,-125⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,-125⟩ 3) (.splitY3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨1,-32⟩ 2) (.leaf ⟨7,31⟩ ⟨0,0⟩ ⟨68,-6⟩ 5))) (.splitX3 (.leaf ⟨3,23⟩ ⟨0,0⟩ ⟨32,0⟩ 7) .skip))) (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,16⟩ ⟨0,0⟩ ⟨32,0⟩ 4) (.splitY2 .skip (.leaf ⟨1,8⟩ ⟨1,-1⟩ ⟨188,64⟩ 4))) (.splitY3 (.leaf ⟨13,64⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip)) .skip)))
private theorem c_25 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (425984) (819200) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨4,31⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.leaf ⟨3,32⟩ ⟨0,0⟩ ⟨64,0⟩ 4)) .skip) .skip)) .skip)
private theorem c_26 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (491520) (819200) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (458752) (819200) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX2 t_24 t_27
private theorem c_28 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (458752) (819200) (65536) (32768) t_28 = true := combine_splitX2 (by decide) c_24 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨12,-63⟩ 4) (.splitY3 (.leaf ⟨7,30⟩ ⟨0,0⟩ ⟨64,-6⟩ 4) (.leaf ⟨6,31⟩ ⟨0,0⟩ ⟨64,0⟩ 3))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-128⟩ 7) (.splitY3 (.leaf ⟨15,61⟩ ⟨0,0⟩ ⟨132,-16⟩ 4) (.leaf ⟨13,63⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_29 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (425984) (802816) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨2,31⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.leaf ⟨1,32⟩ ⟨0,0⟩ ⟨64,0⟩ 3)) (.splitY3 (.leaf ⟨13,61⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.leaf ⟨3,4⟩ ⟨1,-2⟩ ⟨218,-54⟩ 5) (.leafQ3 4))))
private theorem c_30 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (425984) (802816) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨80,16⟩ ⟨0,0⟩ ⟨66,-183⟩ 4) (.leaf ⟨1,16⟩ ⟨0,0⟩ ⟨32,0⟩ 3)) (.splitY3 (.leaf ⟨7,31⟩ ⟨0,0⟩ ⟨80,-10⟩ 7) (.splitY2 (.leaf ⟨4,3⟩ ⟨0,-1⟩ ⟨96,-58⟩ 5) (.leaf ⟨2,7⟩ ⟨2,-3⟩ ⟨216,42⟩ 2))))
private theorem c_31 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (425984) (802816) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (425984) (802816) (32768) (16384) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY2 t_29 t_32
private theorem c_33 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (425984) (802816) (32768) (16384) t_33 = true := combine_splitY2 (by decide) c_29 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,65⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.leafQ3 5) (.leafQ3 3))) (.splitY3 (.splitY2 (.leaf ⟨3,3⟩ ⟨0,-1⟩ ⟨100,-48⟩ 7) (.leaf ⟨6,23⟩ ⟨0,-1⟩ ⟨144,-34⟩ 6)) (.splitY2 (.leafQ3 4) (.leafQ3 3))))
private theorem c_34 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (425984) (835584) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨2,65⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.leafQ3 6) (.leafQ3 3))) (.splitY3 (.splitY2 (.leaf ⟨7,23⟩ ⟨0,-1⟩ ⟨162,-36⟩ 6) (.leaf ⟨0,9⟩ ⟨2,-1⟩ ⟨212,82⟩ 3)) (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨218,46⟩ 4)))
private theorem c_35 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (425984) (835584) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (425984) (835584) (32768) (16384) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨2,5⟩ ⟨0,-4⟩ ⟨184,-4⟩ 5) (.leafQ3 6)) (.splitY3 (.leafQ3 5) (.leaf ⟨1,3⟩ ⟨0,-3⟩ ⟨212,-12⟩ 8))) (.splitX3 (.splitY3 (.leaf ⟨10,35⟩ ⟨0,-2⟩ ⟨130,-38⟩ 2) (.leaf ⟨1,3⟩ ⟨0,-3⟩ ⟨212,-20⟩ 4)) (.splitY3 (.leaf ⟨2,7⟩ ⟨1,-2⟩ ⟨218,18⟩ 4) (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨154,48⟩ 3))))
private theorem c_37 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (425984) (835584) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (425984) (835584) (32768) (16384) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY3 t_33 t_38
private theorem c_39 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (425984) (819200) (32768) (32768) t_39 = true := combine_splitY3 (by decide) c_33 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨5,63⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,6⟩ ⟨3,-5⟩ ⟨212,90⟩ 4)) (.splitY3 (.leaf ⟨9,8⟩ ⟨1,-1⟩ ⟨196,-72⟩ 8) (.splitY2 (.splitX2 (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨188,18⟩ 3) (.leafQ3 3)) (.leaf ⟨3,9⟩ ⟨1,-1⟩ ⟨206,8⟩ 4))))
private theorem c_40 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (491520) (802816) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.leaf ⟨7,63⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨3,9⟩ ⟨1,-2⟩ ⟨216,44⟩ 8))
private theorem c_41 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (475136) (802816) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨9,11⟩ ⟨0,-1⟩ ⟨134,-50⟩ 4) (.leaf ⟨3,3⟩ ⟨0,-1⟩ ⟨122,-30⟩ 8)) (.splitX2 (.leaf ⟨9,10⟩ ⟨0,-1⟩ ⟨132,-68⟩ 4) (.leaf ⟨5,3⟩ ⟨0,-1⟩ ⟨120,-48⟩ 4))) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_42 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (507904) (802816) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (491520) (802816) (32768) (16384) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX2 t_40 t_43
private theorem c_44 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (491520) (802816) (32768) (16384) t_44 = true := combine_splitX2 (by decide) c_40 c_43
private def t_45 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,4⟩ ⟨4,-7⟩ ⟨212,90⟩ 3) (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨0,-4⟩ ⟨196,-16⟩ 4))) (.splitY2 (.leaf ⟨1,5⟩ ⟨2,-3⟩ ⟨212,62⟩ 3) (.leafQ3 3))) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨184,40⟩ 5)) (.leafQ3 4)) (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨176,34⟩ 5)))
private theorem c_45 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (491520) (802816) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨3,6⟩ ⟨1,-2⟩ ⟨154,16⟩ 3) (.leaf ⟨1,4⟩ ⟨1,-2⟩ ⟨154,16⟩ 3)) (.splitY3 (.splitY2 (.leafQ3 7) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_46 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (491520) (802816) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (491520) (802816) (32768) (16384) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitY2 t_44 t_47
private theorem c_48 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (491520) (802816) (32768) (16384) t_48 = true := combine_splitY2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,3⟩ ⟨1,-1⟩ ⟨150,54⟩ 4) (.leafQ3 3)) (.leaf ⟨1,7⟩ ⟨1,-2⟩ ⟨216,40⟩ 5)) (.leafQ3 4)) (.splitY3 (.leafQ3 5) (.leaf ⟨4,3⟩ ⟨0,-1⟩ ⟨138,-72⟩ 5)))
private theorem c_49 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (491520) (835584) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨3,6⟩ ⟨0,-4⟩ ⟨218,22⟩ 4) (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨216,50⟩ 3)) (.leafQ3 4)) (.splitY3 (.leafQ3 5) (.leaf ⟨4,3⟩ ⟨0,-1⟩ ⟨154,-48⟩ 6)))
private theorem c_50 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (491520) (835584) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (491520) (835584) (32768) (16384) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨3,3⟩ ⟨0,-1⟩ ⟨120,-52⟩ 6)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨154,42⟩ 3) (.leaf ⟨0,2⟩ ⟨1,-3⟩ ⟨208,70⟩ 4)) (.leafQ3 4)))
private theorem c_52 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (491520) (835584) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (491520) (835584) (32768) (16384) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY3 t_48 t_53
private theorem c_54 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (491520) (819200) (32768) (32768) t_54 = true := combine_splitY3 (by decide) c_48 c_53
private def t_55 : TwoVarTree := .splitX3 t_39 t_54
private theorem c_55 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (458752) (819200) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_39 c_54
private def t_56 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨7,45⟩ ⟨0,-1⟩ ⟨160,8⟩ 5) (.leaf ⟨5,63⟩ ⟨0,0⟩ ⟨150,0⟩ 5)) (.splitY3 (.leaf ⟨6,15⟩ ⟨0,-4⟩ ⟨218,16⟩ 4) (.leaf ⟨5,11⟩ ⟨0,-4⟩ ⟨218,24⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨80,6⟩ ⟨0,0⟩ ⟨41,-157⟩ 3) (.leaf ⟨7,63⟩ ⟨0,0⟩ ⟨152,-6⟩ 5)) (.splitY3 (.leaf ⟨1,62⟩ ⟨0,0⟩ ⟨138,12⟩ 4) (.splitY2 .skip (.leaf ⟨9,22⟩ ⟨1,-1⟩ ⟨170,-32⟩ 5)))))
private theorem c_56 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (425984) (802816) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨72,0⟩ ⟨0,0⟩ ⟨25,-175⟩ 5) (.leaf ⟨3,5⟩ ⟨0,-3⟩ ⟨204,-40⟩ 4)) (.splitY3 (.leaf ⟨7,10⟩ ⟨1,-3⟩ ⟨214,-34⟩ 3) (.splitY2 (.leaf ⟨4,3⟩ ⟨0,-1⟩ ⟨104,-52⟩ 5) (.leaf ⟨0,11⟩ ⟨1,-1⟩ ⟨174,22⟩ 5))))
private theorem c_57 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (425984) (802816) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨36,-8⟩ ⟨0,0⟩ ⟨-8,-93⟩ 5) (.leaf ⟨3,6⟩ ⟨0,-3⟩ ⟨154,-12⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨5,13⟩ ⟨1,-3⟩ ⟨218,20⟩ 2) (.leaf ⟨2,8⟩ ⟨1,-3⟩ ⟨154,40⟩ 2)) (.leaf ⟨4,12⟩ ⟨1,-3⟩ ⟨218,0⟩ 2)))
private theorem c_58 : checkTwoVarTree true (-557056) (753664) (32768) (32768) (425984) (802816) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (425984) (802816) (32768) (16384) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY2 t_56 t_59
private theorem c_60 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (425984) (802816) (32768) (16384) t_60 = true := combine_splitY2 (by decide) c_56 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨2,10⟩ ⟨1,-2⟩ ⟨218,34⟩ 4) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨3,9⟩ ⟨0,-3⟩ ⟨218,24⟩ 2)) (.leaf ⟨2,8⟩ ⟨1,-3⟩ ⟨218,26⟩ 2))) (.splitY3 (.splitY2 (.leaf ⟨6,7⟩ ⟨0,-1⟩ ⟨130,-70⟩ 4) (.leafQ3 6)) (.leaf ⟨3,7⟩ ⟨0,-3⟩ ⟨218,12⟩ 3)))
private theorem c_61 : checkTwoVarTree true (-622592) (688128) (32768) (32768) (425984) (835584) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨3,8⟩ ⟨1,-1⟩ ⟨130,0⟩ 6)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨112,-24⟩ 5))) (.splitY3 (.splitY2 .skip (.leafQ3 6)) .skip))
private theorem c_62 : checkTwoVarTree true (-557056) (688128) (32768) (32768) (425984) (835584) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (425984) (835584) (32768) (16384) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨3,9⟩ ⟨1,-2⟩ ⟨216,-10⟩ 5) (.leaf ⟨3,4⟩ ⟨-1,-3⟩ ⟨154,-38⟩ 2)) (.splitY3 (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨212,52⟩ 5) (.leaf ⟨4,5⟩ ⟨1,-2⟩ ⟨218,-48⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨3,6⟩ ⟨0,-3⟩ ⟨154,-16⟩ 3) (.leafQ3 3)) (.splitY3 (.leaf ⟨3,10⟩ ⟨1,-3⟩ ⟨218,12⟩ 2) (.leaf ⟨4,7⟩ ⟨1,-2⟩ ⟨218,-36⟩ 4))))
private theorem c_64 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (425984) (835584) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (425984) (835584) (32768) (16384) t_65 = true := combine_splitY2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY3 t_60 t_65
private theorem c_66 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (425984) (819200) (32768) (32768) t_66 = true := combine_splitY3 (by decide) c_60 c_65
private def t_67 : TwoVarTree := (.splitY3 (.leaf ⟨1,8⟩ ⟨0,0⟩ ⟨16,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨2,3⟩ ⟨0,-1⟩ ⟨108,0⟩ 5) (.leaf ⟨1,14⟩ ⟨1,-1⟩ ⟨214,72⟩ 3)) (.leaf ⟨5,11⟩ ⟨0,-4⟩ ⟨218,32⟩ 3)))
private theorem c_67 : checkTwoVarTree true (-622592) (688128) (32768) (32768) (475136) (802816) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨5,5⟩ ⟨0,-1⟩ ⟨138,-38⟩ 4) (.leaf ⟨5,17⟩ ⟨1,-1⟩ ⟨154,10⟩ 2)) (.splitX2 (.leaf ⟨5,5⟩ ⟨0,-1⟩ ⟨132,-42⟩ 4) (.leaf ⟨5,5⟩ ⟨0,-1⟩ ⟨140,-40⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨0,-1⟩ ⟨64,0⟩ 7) .skip) (.leafQ3 3)))
private theorem c_68 : checkTwoVarTree true (-622592) (688128) (32768) (32768) (507904) (802816) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-622592) (688128) (32768) (32768) (491520) (802816) (32768) (16384) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨5,32⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨130,0⟩ 5) .skip))) (.splitY3 (.splitY2 .skip (.leaf ⟨11,18⟩ ⟨1,-2⟩ ⟨218,-24⟩ 2)) .skip))
private theorem c_70 : checkTwoVarTree true (-557056) (688128) (32768) (32768) (491520) (802816) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (491520) (802816) (32768) (16384) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨7,23⟩ ⟨0,-1⟩ ⟨160,-24⟩ 4) (.leaf ⟨7,23⟩ ⟨0,-1⟩ ⟨170,-22⟩ 4)) (.leaf ⟨3,5⟩ ⟨-1,-5⟩ ⟨218,-8⟩ 3)) (.splitY2 (.leaf ⟨3,7⟩ ⟨0,-3⟩ ⟨218,22⟩ 4) (.leaf ⟨3,5⟩ ⟨-1,-4⟩ ⟨218,-4⟩ 3))) (.splitY3 (.splitY2 (.leaf ⟨3,12⟩ ⟨1,-2⟩ ⟨214,34⟩ 3) (.leaf ⟨3,7⟩ ⟨1,-2⟩ ⟨214,60⟩ 3)) (.leaf ⟨1,7⟩ ⟨1,-2⟩ ⟨212,80⟩ 4)))
private theorem c_72 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (491520) (802816) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨3,11⟩ ⟨0,-3⟩ ⟨214,32⟩ 4) (.leaf ⟨5,11⟩ ⟨1,-3⟩ ⟨218,20⟩ 2)) (.splitY3 (.leaf ⟨6,11⟩ ⟨0,-3⟩ ⟨218,8⟩ 3) (.leaf ⟨5,10⟩ ⟨1,-2⟩ ⟨218,20⟩ 2)))
private theorem c_73 : checkTwoVarTree true (-557056) (753664) (32768) (32768) (491520) (802816) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (491520) (802816) (32768) (16384) t_74 = true := combine_splitX2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitY2 t_71 t_74
private theorem c_75 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (491520) (802816) (32768) (16384) t_75 = true := combine_splitY2 (by decide) c_71 c_74
private def t_76 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨100,16⟩ 5) .skip) (.leaf ⟨1,3⟩ ⟨0,-1⟩ ⟨93,13⟩ 5)) (.leafQ3 4)) (.splitY3 (.leafQ3 5) (.leaf ⟨2,11⟩ ⟨1,-2⟩ ⟨218,88⟩ 2))) .skip)
private theorem c_76 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (491520) (835584) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨3,5⟩ ⟨-1,-4⟩ ⟨218,-12⟩ 3) (.leaf ⟨3,5⟩ ⟨0,-3⟩ ⟨218,18⟩ 3)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leaf ⟨3,10⟩ ⟨1,-2⟩ ⟨218,-14⟩ 3) (.leaf ⟨3,9⟩ ⟨0,-2⟩ ⟨138,-26⟩ 2)) (.leafQ3 4)))
private theorem c_77 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (491520) (835584) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (491520) (835584) (32768) (16384) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY3 t_75 t_78
private theorem c_79 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (491520) (819200) (32768) (32768) t_79 = true := combine_splitY3 (by decide) c_75 c_78
private def t_80 : TwoVarTree := .splitX3 t_66 t_79
private theorem c_80 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (458752) (819200) (65536) (32768) t_80 = true := combine_splitX3 (by decide) c_66 c_79
private def t_81 : TwoVarTree := .splitX2 t_55 t_80
private theorem c_81 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (458752) (819200) (65536) (32768) t_81 = true := combine_splitX2 (by decide) c_55 c_80
private def t_82 : TwoVarTree := .splitY2 t_28 t_81
private theorem c_82 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (458752) (819200) (65536) (32768) t_82 = true := combine_splitY2 (by decide) c_28 c_81
private def t_83 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨7,13⟩ ⟨0,-1⟩ ⟨142,-56⟩ 6) (.splitX2 (.leaf ⟨3,17⟩ ⟨0,-1⟩ ⟨126,-16⟩ 4) (.leaf ⟨1,23⟩ ⟨0,-1⟩ ⟨148,-8⟩ 4))) (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.leafQ3 6))) (.splitY3 (.leaf ⟨0,13⟩ ⟨1,0⟩ ⟨172,52⟩ 4) (.splitY2 .skip (.leafQ3 4)))) .skip)
private theorem c_83 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (425984) (868352) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨9,40⟩ ⟨0,0⟩ ⟨118,-24⟩ 5)) (.leaf ⟨1,5⟩ ⟨1,-2⟩ ⟨200,72⟩ 7)) (.leafQ3 5)) (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 3)) (.leaf ⟨2,7⟩ ⟨0,-1⟩ ⟨136,-24⟩ 8)))
private theorem c_84 : checkTwoVarTree true (-753664) (622592) (32768) (32768) (425984) (868352) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨0,-2⟩ ⟨93,21⟩ 4) .skip) (.leafQ3 4)) (.leafQ3 6)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨116,0⟩ 5) .skip) (.leafQ3 3)) (.leaf ⟨0,9⟩ ⟨1,0⟩ ⟨140,50⟩ 7)))
private theorem c_85 : checkTwoVarTree true (-688128) (622592) (32768) (32768) (425984) (868352) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (425984) (868352) (32768) (16384) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitY2 t_83 t_86
private theorem c_87 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (425984) (868352) (32768) (16384) t_87 = true := combine_splitY2 (by decide) c_83 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) (.splitY3 (.leaf ⟨1,7⟩ ⟨1,0⟩ ⟨176,86⟩ 4) .skip)) .skip) (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 4)) (.splitX3 (.leafQ3 6) .skip)))
private theorem c_88 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (425984) (901120) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (425984) (884736) (32768) (32768) t_89 = true := combine_splitY3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)) (.splitY2 .skip (.leaf ⟨5,5⟩ ⟨0,-1⟩ ⟨166,-72⟩ 4))) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 6) (.leaf ⟨5,7⟩ ⟨0,-1⟩ ⟨164,-84⟩ 4)) (.splitY3 (.leaf ⟨4,5⟩ ⟨0,-1⟩ ⟨146,-44⟩ 6) (.leafQ3 3))) (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨6,7⟩ ⟨0,-1⟩ ⟨172,-72⟩ 4)) .skip) .skip)))
private theorem c_90 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (491520) (868352) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip))
private theorem c_91 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (491520) (901120) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (491520) (884736) (32768) (32768) t_92 = true := combine_splitY3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitX3 t_89 t_92
private theorem c_93 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (458752) (884736) (65536) (32768) t_93 = true := combine_splitX3 (by decide) c_89 c_92
private def t_94 : TwoVarTree := .skip
private theorem c_94 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (458752) (884736) (65536) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (458752) (884736) (65536) (32768) t_95 = true := combine_splitX2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨1,2⟩ ⟨2,-1⟩ ⟨218,90⟩ 4)) (.splitY3 (.leaf ⟨2,7⟩ ⟨0,-1⟩ ⟨128,-36⟩ 7) (.leaf ⟨1,4⟩ ⟨0,-1⟩ ⟨128,-28⟩ 5))) (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨5,7⟩ ⟨0,-1⟩ ⟨152,-56⟩ 5)) (.splitY3 (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨218,38⟩ 3) (.leaf ⟨1,4⟩ ⟨0,-1⟩ ⟨144,-16⟩ 5))))
private theorem c_96 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (425984) (868352) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,3⟩ ⟨0,-2⟩ ⟨200,-64⟩ 5) (.leaf ⟨2,1⟩ ⟨0,-2⟩ ⟨170,-42⟩ 3)) (.leafQ3 3)) (.splitX3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_97 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (425984) (868352) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY2 t_96 t_97
private theorem c_98 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (425984) (868352) (32768) (16384) t_98 = true := combine_splitY2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leaf ⟨1,4⟩ ⟨1,-1⟩ ⟨154,46⟩ 6))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_99 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (425984) (901120) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (425984) (884736) (32768) (32768) t_100 = true := combine_splitY3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.leafQ3 4) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_101 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (491520) (868352) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leaf ⟨3,6⟩ ⟨1,-1⟩ ⟨218,-6⟩ 3))) (.splitX2 (.leafQ3 4) (.leafQ3 4)))
private theorem c_102 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (491520) (901120) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (491520) (884736) (32768) (32768) t_103 = true := combine_splitY3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitX3 t_100 t_103
private theorem c_104 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (458752) (884736) (65536) (32768) t_104 = true := combine_splitX3 (by decide) c_100 c_103
private def t_105 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨5,8⟩ ⟨1,-3⟩ ⟨218,0⟩ 2) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨136,-8⟩ 5)) (.splitY3 (.leaf ⟨3,7⟩ ⟨1,-1⟩ ⟨192,0⟩ 5) (.leaf ⟨1,3⟩ ⟨0,-1⟩ ⟨144,16⟩ 7))) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_105 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (425984) (868352) (32768) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_106 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (425984) (901120) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (425984) (884736) (32768) (32768) t_107 = true := combine_splitY3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) .skip))) (.splitY2 .skip (.splitX2 (.leafQ3 4) .skip)))
private theorem c_108 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (491520) (884736) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (458752) (884736) (65536) (32768) t_109 = true := combine_splitX3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitX2 t_104 t_109
private theorem c_110 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (458752) (884736) (65536) (32768) t_110 = true := combine_splitX2 (by decide) c_104 c_109
private def t_111 : TwoVarTree := .splitY2 t_95 t_110
private theorem c_111 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (458752) (884736) (65536) (32768) t_111 = true := combine_splitY2 (by decide) c_95 c_110
private def t_112 : TwoVarTree := .splitY3 t_82 t_111
private theorem c_112 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (458752) (851968) (65536) (65536) t_112 = true := combine_splitY3 (by decide) c_82 c_111

def s3_tree_126 : TwoVarTree := t_112
theorem s3_cert_126 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (458752) (851968) (65536) (65536) s3_tree_126 = true := c_112

end DualSmale
