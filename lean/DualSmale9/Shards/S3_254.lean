import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨15,41⟩ ⟨64,-24⟩ ⟨0,0⟩ 8)) (.leaf ⟨11,88⟩ ⟨148,-6⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,71⟩ ⟨128,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨7,42⟩ ⟨152,-22⟩ ⟨0,-1⟩ 3)) (.leaf ⟨3,31⟩ ⟨68,-2⟩ ⟨0,0⟩ 3)))
private theorem c_0 : checkTwoVarTree true (409600) (802816) (16384) (16384) (-622592) (671744) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-3,69⟩ ⟨120,8⟩ ⟨0,0⟩ 4) (.leaf ⟨9,33⟩ ⟨68,-10⟩ ⟨0,0⟩ 4)) (.leaf ⟨6,19⟩ ⟨218,16⟩ ⟨0,-4⟩ 2)) (.splitX3 (.leaf ⟨14,61⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨3,7⟩ ⟨134,0⟩ ⟨0,-1⟩ 3)))
private theorem c_1 : checkTwoVarTree true (442368) (802816) (16384) (16384) (-622592) (671744) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-622592) (671744) (32768) (16384) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨2,11⟩ ⟨218,74⟩ ⟨1,-5⟩ 3)) (.splitY2 (.leaf ⟨2,12⟩ ⟨218,44⟩ ⟨0,-5⟩ 7) (.splitY3 (.leaf ⟨2,5⟩ ⟨154,44⟩ ⟨0,-3⟩ 3) .skip)))))
private theorem c_3 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-638976) (704512) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨14,83⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨3,23⟩ ⟨134,-12⟩ ⟨1,-1⟩ 3) (.leaf ⟨3,8⟩ ⟨154,12⟩ ⟨0,-3⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨7,12⟩ ⟨114,-32⟩ ⟨1,-1⟩ 3) (.leaf ⟨7,14⟩ ⟨218,-12⟩ ⟨-1,-4⟩ 4)) (.leaf ⟨14,61⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_4 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-606208) (704512) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-622592) (704512) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-622592) (688128) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨9,30⟩ ⟨170,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨3,22⟩ ⟨32,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,62⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.splitY2 (.leaf ⟨5,19⟩ ⟨218,12⟩ ⟨1,-2⟩ 5) (.leaf ⟨9,23⟩ ⟨188,-28⟩ ⟨1,-1⟩ 5)))
private theorem c_7 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-557056) (688128) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-589824) (688128) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨2,11⟩ ⟨218,22⟩ ⟨1,-2⟩ 4) (.leaf ⟨3,8⟩ ⟨146,-20⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨3,7⟩ ⟨214,6⟩ ⟨0,-3⟩ 3) .skip)) (.leaf ⟨1,9⟩ ⟨184,70⟩ ⟨2,-1⟩ 3)) (.leaf ⟨2,14⟩ ⟨218,10⟩ ⟨1,-3⟩ 2)))
private theorem c_9 : checkTwoVarTree true (409600) (827392) (16384) (8192) (-622592) (688128) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.leaf ⟨1,3⟩ ⟨122,0⟩ ⟨0,-1⟩ 7) (.splitX3 (.splitX2 (.leaf ⟨-1,6⟩ ⟨128,42⟩ ⟨1,-1⟩ 3) (.leaf ⟨2,6⟩ ⟨218,22⟩ ⟨1,-2⟩ 3)) (.leaf ⟨5,8⟩ ⟨218,0⟩ ⟨1,-3⟩ 2)))
private theorem c_10 : checkTwoVarTree true (409600) (843776) (16384) (8192) (-622592) (688128) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (409600) (835584) (16384) (16384) (-622592) (688128) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,9⟩ ⟨146,-64⟩ ⟨0,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨-2,29⟩ ⟨196,16⟩ ⟨1,-1⟩ 3) (.leaf ⟨2,5⟩ ⟨154,44⟩ ⟨0,-3⟩ 4)) (.leaf ⟨4,7⟩ ⟨218,0⟩ ⟨0,-3⟩ 2))) (.splitY3 (.leaf ⟨1,2⟩ ⟨148,16⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨1,9⟩ ⟨214,20⟩ ⟨0,-2⟩ 5) (.leaf ⟨1,2⟩ ⟨154,0⟩ ⟨0,-1⟩ 3))))
private theorem c_12 : checkTwoVarTree true (442368) (835584) (16384) (16384) (-622592) (688128) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-622592) (688128) (32768) (32768) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-5,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨144,36⟩ ⟨0,-1⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨160,16⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,64⟩ ⟨0,-1⟩ 3)))
private theorem c_14 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-557056) (688128) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-589824) (688128) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_8 t_15
private theorem c_16 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-589824) (688128) (65536) (32768) t_16 = true := combine_splitY2 (by decide) c_8 c_15
private def t_17 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨7,61⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨7,7⟩ ⟨148,-44⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨3,18⟩ ⟨218,52⟩ ⟨2,-2⟩ 3) (.splitY2 (.leaf ⟨9,31⟩ ⟨134,-40⟩ ⟨0,-1⟩ 3) (.leaf ⟨8,59⟩ ⟨144,-16⟩ ⟨0,0⟩ 5))) (.leaf ⟨4,31⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))
private theorem c_17 : checkTwoVarTree true (475136) (794624) (16384) (8192) (-622592) (688128) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨2,3⟩ ⟨114,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨172,16⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,31⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨2,3⟩ ⟨90,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨5,11⟩ ⟨218,16⟩ ⟨0,-3⟩ 2)))
private theorem c_18 : checkTwoVarTree true (475136) (811008) (16384) (8192) (-622592) (688128) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (475136) (802816) (16384) (16384) (-622592) (688128) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨10,7⟩ ⟨164,-76⟩ ⟨0,-1⟩ 4) (.leaf ⟨7,15⟩ ⟨218,18⟩ ⟨1,-3⟩ 3)) (.splitY3 (.leaf ⟨5,7⟩ ⟨200,-16⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-5⟩ 3) (.leaf ⟨3,5⟩ ⟨134,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨5,7⟩ ⟨200,-24⟩ ⟨0,-1⟩ 2))))
private theorem c_20 : checkTwoVarTree true (507904) (802816) (16384) (16384) (-622592) (688128) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-622592) (688128) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨12,-127⟩ ⟨0,0⟩ 5) (.leaf ⟨6,15⟩ ⟨214,40⟩ ⟨1,-1⟩ 3))
private theorem c_22 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-557056) (688128) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-589824) (688128) (65536) (32768) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,7⟩ ⟨192,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨4,11⟩ ⟨218,44⟩ ⟨0,-4⟩ 3)) (.leaf ⟨1,2⟩ ⟨152,16⟩ ⟨0,-1⟩ 8)) (.splitY2 (.leaf ⟨3,4⟩ ⟨172,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,48⟩ ⟨0,-1⟩ 3))) (.splitX2 (.leaf ⟨0,2⟩ ⟨212,72⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 2)))
private theorem c_24 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-589824) (688128) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-589824) (688128) (65536) (32768) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX2 t_16 t_25
private theorem c_26 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-589824) (688128) (65536) (32768) t_26 = true := combine_splitX2 (by decide) c_16 c_25
private def t_27 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨120,50⟩ ⟨1,-1⟩ 5))) .skip) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,9⟩ ⟨109,12⟩ ⟨1,-1⟩ 2)) (.leaf ⟨1,5⟩ ⟨218,60⟩ ⟨1,-3⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨218,24⟩ ⟨0,-3⟩ 4))))))
private theorem c_27 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-638976) (737280) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨4,10⟩ ⟨218,32⟩ ⟨-1,-6⟩ 5) (.leaf ⟨4,11⟩ ⟨218,28⟩ ⟨-1,-6⟩ 2))))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨-5,45⟩ ⟨218,32⟩ ⟨4,-5⟩ 2)) (.leaf ⟨1,6⟩ ⟨218,42⟩ ⟨1,-3⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨2,5⟩ ⟨218,24⟩ ⟨0,-3⟩ 5) (.leaf ⟨1,7⟩ ⟨200,54⟩ ⟨0,-3⟩ 4)) (.leaf ⟨2,5⟩ ⟨218,4⟩ ⟨0,-3⟩ 3))))
private theorem c_28 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-606208) (737280) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-622592) (737280) (32768) (16384) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨218,32⟩ ⟨0,-4⟩ 3)) .skip))))
private theorem c_30 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-622592) (770048) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-622592) (753664) (32768) (32768) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨8,15⟩ ⟨126,-50⟩ ⟨0,-1⟩ 4))) .skip) (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨4,13⟩ ⟨218,40⟩ ⟨1,-3⟩ 2)) .skip) (.leaf ⟨4,15⟩ ⟨218,22⟩ ⟨2,-2⟩ 2))) (.splitX2 (.splitY2 (.leaf ⟨0,20⟩ ⟨218,70⟩ ⟨3,-2⟩ 3) (.leaf ⟨3,9⟩ ⟨218,48⟩ ⟨0,-5⟩ 4)) (.leaf ⟨4,12⟩ ⟨218,14⟩ ⟨1,-2⟩ 8)))
private theorem c_32 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-622592) (737280) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨3,4⟩ ⟨150,-6⟩ ⟨0,-2⟩ 4) (.splitY2 (.leaf ⟨3,6⟩ ⟨152,-2⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,5⟩ ⟨164,44⟩ ⟨1,-1⟩ 2))) (.leaf ⟨3,5⟩ ⟨218,4⟩ ⟨-1,-3⟩ 5)) (.leaf ⟨1,7⟩ ⟨154,2⟩ ⟨1,-1⟩ 4)) (.leaf ⟨4,7⟩ ⟨218,40⟩ ⟨1,-2⟩ 4))
private theorem c_33 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-622592) (737280) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-622592) (737280) (32768) (16384) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨6,21⟩ ⟨218,-16⟩ ⟨3,-6⟩ 3)) .skip) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨3,24⟩ ⟨158,-18⟩ ⟨2,-4⟩ 2) .skip) (.leaf ⟨3,8⟩ ⟨218,42⟩ ⟨2,-1⟩ 2)) (.leaf ⟨1,6⟩ ⟨218,90⟩ ⟨2,-1⟩ 3))))
private theorem c_35 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-638976) (770048) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨5,8⟩ ⟨154,-10⟩ ⟨0,-3⟩ 3) .skip) (.splitX2 (.leaf ⟨3,8⟩ ⟨214,16⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,8⟩ ⟨208,84⟩ ⟨1,-2⟩ 3)))) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,10⟩ ⟨218,56⟩ ⟨0,-5⟩ 3) (.leaf ⟨2,5⟩ ⟨154,24⟩ ⟨-1,-5⟩ 3)) (.leaf ⟨3,7⟩ ⟨154,6⟩ ⟨1,-1⟩ 4)) (.leaf ⟨2,7⟩ ⟨218,18⟩ ⟨1,-2⟩ 3)))
private theorem c_36 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-606208) (770048) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-622592) (770048) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitY3 t_34 t_37
private theorem c_38 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-622592) (753664) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_34 c_37
private def t_39 : TwoVarTree := .splitX2 t_31 t_38
private theorem c_39 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-622592) (753664) (32768) (32768) t_39 = true := combine_splitX2 (by decide) c_31 c_38
private def t_40 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨4,41⟩ ⟨218,10⟩ ⟨4,-5⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,41⟩ ⟨218,16⟩ ⟨5,-6⟩ 2) (.splitY2 (.leaf ⟨-2,13⟩ ⟨192,36⟩ ⟨0,-3⟩ 4) (.leaf ⟨3,6⟩ ⟨218,-8⟩ ⟨0,-3⟩ 3))) (.leaf ⟨4,20⟩ ⟨218,-4⟩ ⟨2,-3⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨2,19⟩ ⟨218,28⟩ ⟨2,-3⟩ 3) (.leaf ⟨3,15⟩ ⟨218,30⟩ ⟨1,-3⟩ 3)) (.leaf ⟨4,11⟩ ⟨218,24⟩ ⟨1,-3⟩ 3)))
private theorem c_40 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-557056) (737280) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨3,10⟩ ⟨218,0⟩ ⟨0,-4⟩ 3) (.splitX3 (.leaf ⟨1,5⟩ ⟨214,0⟩ ⟨0,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨128,-20⟩ ⟨0,-1⟩ 3))) (.splitY2 (.leaf ⟨3,11⟩ ⟨218,28⟩ ⟨1,-3⟩ 2) (.leaf ⟨1,3⟩ ⟨148,0⟩ ⟨0,-1⟩ 3)))
private theorem c_41 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-557056) (737280) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-557056) (737280) (32768) (16384) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨9,16⟩ ⟨218,-44⟩ ⟨2,-4⟩ 2)) .skip)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-2,15⟩ ⟨218,44⟩ ⟨2,-3⟩ 3) .skip) (.splitX2 (.leaf ⟨0,6⟩ ⟨218,28⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,5⟩ ⟨212,40⟩ ⟨0,-3⟩ 3))) (.splitY2 (.leaf ⟨1,4⟩ ⟨154,14⟩ ⟨-1,-4⟩ 3) (.leaf ⟨2,5⟩ ⟨154,18⟩ ⟨1,-2⟩ 2))))
private theorem c_43 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-573440) (770048) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨6,51⟩ ⟨218,20⟩ ⟨8,-11⟩ 5))) (.splitY2 (.splitX2 .skip (.leaf ⟨0,15⟩ ⟨216,52⟩ ⟨2,-3⟩ 2)) (.leaf ⟨6,16⟩ ⟨218,6⟩ ⟨2,-3⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨3,8⟩ ⟨218,0⟩ ⟨-1,-5⟩ 3) (.leaf ⟨1,3⟩ ⟨218,8⟩ ⟨0,-3⟩ 3)) (.leaf ⟨2,7⟩ ⟨218,40⟩ ⟨1,-3⟩ 3)))
private theorem c_44 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-540672) (770048) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-557056) (770048) (32768) (16384) t_45 = true := combine_splitX3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY3 t_42 t_45
private theorem c_46 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-557056) (753664) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_42 c_45
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨3,14⟩ ⟨218,10⟩ ⟨1,-2⟩ 4) (.leaf ⟨2,5⟩ ⟨124,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,7⟩ ⟨114,6⟩ ⟨0,-2⟩ 3)) (.leaf ⟨3,13⟩ ⟨218,14⟩ ⟨1,-3⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨5,11⟩ ⟨218,34⟩ ⟨1,-3⟩ 2) (.leaf ⟨0,2⟩ ⟨144,32⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨0,7⟩ ⟨154,78⟩ ⟨1,-3⟩ 4) (.leaf ⟨4,11⟩ ⟨218,16⟩ ⟨1,-3⟩ 2))))
private theorem c_47 : checkTwoVarTree true (475136) (802816) (16384) (16384) (-557056) (753664) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,3⟩ ⟨140,-20⟩ ⟨0,-1⟩ 6) (.splitX3 (.leaf ⟨3,7⟩ ⟨154,24⟩ ⟨0,-3⟩ 3) (.leaf ⟨5,11⟩ ⟨214,12⟩ ⟨0,-3⟩ 2))) (.splitY3 (.leaf ⟨6,9⟩ ⟨218,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨3,10⟩ ⟨218,28⟩ ⟨1,-2⟩ 3)))
private theorem c_48 : checkTwoVarTree true (507904) (802816) (16384) (16384) (-557056) (753664) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-557056) (753664) (32768) (32768) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨3,11⟩ ⟨218,32⟩ ⟨1,-3⟩ 3) (.leaf ⟨3,9⟩ ⟨134,-18⟩ ⟨0,-2⟩ 2)) (.leaf ⟨4,9⟩ ⟨218,6⟩ ⟨1,-2⟩ 3))
private theorem c_50 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-557056) (753664) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-557056) (753664) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_46 t_51
private theorem c_52 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-557056) (753664) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_46 c_51
private def t_53 : TwoVarTree := .splitX3 t_39 t_52
private theorem c_53 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-589824) (753664) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_39 c_52
private def t_54 : TwoVarTree := .splitY3 t_26 t_53
private theorem c_54 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-589824) (720896) (65536) (65536) t_54 = true := combine_splitY3 (by decide) c_26 c_53
private def t_55 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨160,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,8⟩ ⟨218,40⟩ ⟨1,-3⟩ 2)) (.leaf ⟨1,2⟩ ⟨146,0⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨148,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨0,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,16⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,48⟩ ⟨0,-1⟩ 2)))
private theorem c_55 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-589824) (688128) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,9⟩ ⟨218,40⟩ ⟨2,-3⟩ 3) (.leaf ⟨-1,7⟩ ⟨218,66⟩ ⟨2,-2⟩ 3)) (.splitY2 (.leaf ⟨1,2⟩ ⟨218,28⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨218,38⟩ ⟨0,-3⟩ 5)))
private theorem c_56 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-622592) (737280) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨154,30⟩ ⟨1,-2⟩ 3)) .skip) (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨218,84⟩ ⟨1,-3⟩ 6) .skip) (.leaf ⟨0,4⟩ ⟨218,76⟩ ⟨1,-3⟩ 3))) (.splitX2 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,6⟩ ⟨218,66⟩ ⟨2,-3⟩ 2) .skip) (.leaf ⟨0,4⟩ ⟨218,64⟩ ⟨1,-4⟩ 2)) (.leaf ⟨-1,4⟩ ⟨172,90⟩ ⟨2,-1⟩ 4)) (.leaf ⟨1,2⟩ ⟨109,20⟩ ⟨0,-2⟩ 3)))
private theorem c_57 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-622592) (770048) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-622592) (753664) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,5⟩ ⟨154,6⟩ ⟨1,-2⟩ 8) (.leaf ⟨2,3⟩ ⟨214,16⟩ ⟨0,-2⟩ 4)) (.splitY2 (.leaf ⟨3,5⟩ ⟨218,24⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨160,-30⟩ ⟨0,-1⟩ 3)))
private theorem c_59 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-557056) (753664) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-589824) (753664) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY3 t_55 t_60
private theorem c_61 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-589824) (720896) (65536) (65536) t_61 = true := combine_splitY3 (by decide) c_55 c_60
private def t_62 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨196,64⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨0,-1⟩ 3))
private theorem c_62 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-589824) (688128) (65536) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨154,68⟩ ⟨1,-2⟩ 7) (.leaf ⟨1,2⟩ ⟨218,16⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,2⟩ ⟨218,32⟩ ⟨0,-3⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨160,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-48⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 3)))
private theorem c_63 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-589824) (753664) (65536) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-589824) (720896) (65536) (65536) t_64 = true := combine_splitY3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitY2 t_61 t_64
private theorem c_65 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-589824) (720896) (65536) (65536) t_65 = true := combine_splitY2 (by decide) c_61 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 3))
private theorem c_66 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-589824) (688128) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,3⟩ ⟨218,44⟩ ⟨0,-3⟩ 2) (.leaf ⟨1,1⟩ ⟨204,-32⟩ ⟨0,-1⟩ 2)) (.splitX3 (.leaf ⟨-1,6⟩ ⟨216,68⟩ ⟨1,-2⟩ 5) (.leaf ⟨2,3⟩ ⟨170,-12⟩ ⟨0,-2⟩ 2))) (.leaf ⟨2,3⟩ ⟨218,46⟩ ⟨0,-3⟩ 3)) (.leaf ⟨4,7⟩ ⟨218,-20⟩ ⟨1,-2⟩ 3)) (.splitX2 (.leaf ⟨3,6⟩ ⟨218,-8⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨0,-1⟩ 3)))
private theorem c_67 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-589824) (753664) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-589824) (720896) (65536) (65536) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,3⟩ ⟨200,84⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,4⟩ ⟨154,10⟩ ⟨1,-1⟩ 2) (.leaf ⟨1,1⟩ ⟨154,-72⟩ ⟨0,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨212,32⟩ ⟨0,-1⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,-72⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))))
private theorem c_69 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-589824) (720896) (65536) (65536) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-589824) (720896) (65536) (65536) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitX2 t_65 t_70
private theorem c_71 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-589824) (720896) (65536) (65536) t_71 = true := combine_splitX2 (by decide) c_65 c_70
private def t_72 : TwoVarTree := .splitY2 t_54 t_71
private theorem c_72 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-589824) (720896) (65536) (65536) t_72 = true := combine_splitY2 (by decide) c_54 c_71

def s3_tree_254 : TwoVarTree := t_72
theorem s3_cert_254 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-589824) (720896) (65536) (65536) s3_tree_254 = true := c_72

end DualSmale
