import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨2,15⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitX3 (.leaf ⟨49,6⟩ ⟨0,0⟩ ⟨0,8⟩ 7) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_0 : checkTwoVarTree false (-655360) (589824) (131072) (65536) (327680) (-851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_1 : checkTwoVarTree false (-655360) (720896) (131072) (65536) (327680) (-851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (327680) (-851968) (65536) (65536) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨92,-2⟩ ⟨0,0⟩ ⟨2,45⟩ 4) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨7,74⟩ 2)) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)
private theorem c_3 : checkTwoVarTree false (-720896) (557056) (65536) (32768) (425984) (-884736) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨96,-2⟩ ⟨0,0⟩ ⟨2,45⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨94,16⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨102,16⟩ ⟨-1,0⟩ 3)) .skip)) (.leaf ⟨78,-2⟩ ⟨0,0⟩ ⟨2,27⟩ 4))
private theorem c_4 : checkTwoVarTree false (-770048) (598016) (16384) (8192) (425984) (-884736) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨96,-8⟩ ⟨0,0⟩ ⟨2,45⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨114,-12⟩ ⟨-1,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨104,-4⟩ ⟨-1,-1⟩ 4) (.leaf ⟨-1,1⟩ ⟨104,0⟩ ⟨-1,-1⟩ 3)))) (.leaf ⟨78,-4⟩ ⟨0,0⟩ ⟨2,27⟩ 4))
private theorem c_5 : checkTwoVarTree false (-770048) (614400) (16384) (8192) (425984) (-884736) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree false (-770048) (606208) (16384) (16384) (425984) (-884736) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨100,-2⟩ ⟨0,0⟩ ⟨2,45⟩ 3) .skip) (.leaf ⟨45,-2⟩ ⟨0,0⟩ ⟨0,16⟩ 5))
private theorem c_7 : checkTwoVarTree false (-737280) (606208) (16384) (16384) (425984) (-884736) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree false (-753664) (606208) (32768) (16384) (425984) (-884736) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 7) (.splitX2 (.leaf ⟨0,0⟩ ⟨122,-14⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨104,-12⟩ ⟨-1,0⟩ 5))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,12⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,-6⟩ ⟨-1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)))
private theorem c_9 : checkTwoVarTree false (-770048) (638976) (16384) (16384) (425984) (-884736) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨104,0⟩ ⟨0,0⟩ ⟨2,45⟩ 3) (.splitY3 .skip (.leaf ⟨96,-4⟩ ⟨0,0⟩ ⟨4,45⟩ 2))) (.leaf ⟨86,0⟩ ⟨0,0⟩ ⟨2,27⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨54,-2⟩ ⟨0,0⟩ ⟨1,23⟩ 3) (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨6,71⟩ 6)) (.leaf ⟨88,0⟩ ⟨0,0⟩ ⟨2,27⟩ 3)))
private theorem c_10 : checkTwoVarTree false (-737280) (638976) (16384) (16384) (425984) (-884736) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-753664) (638976) (32768) (16384) (425984) (-884736) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_8 t_11
private theorem c_12 : checkTwoVarTree false (-753664) (622592) (32768) (32768) (425984) (-884736) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨38,1⟩ ⟨0,0⟩ ⟨0,16⟩ 3) .skip) (.leaf ⟨52,3⟩ ⟨0,0⟩ ⟨0,16⟩ 5))
private theorem c_13 : checkTwoVarTree false (-688128) (622592) (32768) (32768) (425984) (-884736) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-720896) (622592) (65536) (32768) (425984) (-884736) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_3 t_14
private theorem c_15 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (425984) (-884736) (32768) (32768) t_15 = true := combine_splitY2 (by decide) c_3 c_14
private def t_16 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨96,-4⟩ ⟨0,0⟩ ⟨7,44⟩ 4) .skip)) .skip)
private theorem c_16 : checkTwoVarTree false (-720896) (557056) (65536) (32768) (491520) (-884736) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨10,65⟩ 6) .skip)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,65⟩ 6) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨136,36⟩ ⟨-1,-1⟩ 3)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨106,-14⟩ ⟨-1,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨100,10⟩ ⟨-1,-1⟩ 3))) (.splitY3 .skip (.leaf ⟨66,-6⟩ ⟨0,0⟩ ⟨5,35⟩ 2))))
private theorem c_17 : checkTwoVarTree false (-753664) (622592) (32768) (32768) (475136) (-901120) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨128,42⟩ ⟨-1,-1⟩ 3))) .skip) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,32⟩ ⟨-1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,52⟩ ⟨-1,-1⟩ 3)) .skip)) .skip))
private theorem c_18 : checkTwoVarTree false (-753664) (622592) (32768) (32768) (507904) (-901120) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-753664) (622592) (32768) (32768) (491520) (-901120) (32768) (16384) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.leaf ⟨108,-2⟩ ⟨0,0⟩ ⟨7,45⟩ 3)
private theorem c_20 : checkTwoVarTree false (-753664) (622592) (32768) (32768) (475136) (-868352) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨128,-16⟩ ⟨0,0⟩ ⟨15,69⟩ 6) (.leaf ⟨-1,1⟩ ⟨106,10⟩ ⟨-1,-1⟩ 3)) .skip) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,4⟩ ⟨-1,-1⟩ 3) (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨100,20⟩ ⟨-1,-1⟩ 3)))) .skip)
private theorem c_21 : checkTwoVarTree false (-753664) (606208) (32768) (16384) (507904) (-868352) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-46⟩ ⟨-1,0⟩ 3) (.leaf ⟨142,-2⟩ ⟨0,0⟩ ⟨15,69⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨110,-20⟩ ⟨-1,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨104,22⟩ ⟨-1,-1⟩ 3))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,42⟩ 3))
private theorem c_22 : checkTwoVarTree false (-753664) (638976) (32768) (16384) (507904) (-868352) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree false (-753664) (622592) (32768) (32768) (507904) (-868352) (16384) (16384) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX3 t_20 t_23
private theorem c_24 : checkTwoVarTree false (-753664) (622592) (32768) (32768) (491520) (-868352) (32768) (16384) t_24 = true := combine_splitX3 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitY3 t_19 t_24
private theorem c_25 : checkTwoVarTree false (-753664) (622592) (32768) (32768) (491520) (-884736) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_19 c_24
private def t_26 : TwoVarTree := (.splitY3 .skip (.splitX3 (.leaf ⟨20,3⟩ ⟨0,0⟩ ⟨0,8⟩ 3) .skip))
private theorem c_26 : checkTwoVarTree false (-688128) (622592) (32768) (32768) (491520) (-884736) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree false (-720896) (622592) (65536) (32768) (491520) (-884736) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY2 t_16 t_27
private theorem c_28 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (491520) (-884736) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_16 c_27
private def t_29 : TwoVarTree := .splitX3 t_15 t_28
private theorem c_29 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (458752) (-884736) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_15 c_28
private def t_30 : TwoVarTree := (.splitX3 (.leaf ⟨104,0⟩ ⟨0,0⟩ ⟨5,14⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_30 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (458752) (-819200) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (458752) (-851968) (65536) (65536) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,15⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_32 : checkTwoVarTree false (-589824) (589824) (65536) (65536) (458752) (-851968) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree false (-655360) (589824) (131072) (65536) (458752) (-851968) (65536) (65536) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4))
private theorem c_34 : checkTwoVarTree false (-770048) (671744) (16384) (16384) (425984) (-884736) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨1,23⟩ 3) (.leaf ⟨140,-10⟩ ⟨0,0⟩ ⟨6,71⟩ 6)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨2,27⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨112,-4⟩ ⟨0,0⟩ ⟨1,46⟩ 3) (.leaf ⟨92,0⟩ ⟨0,0⟩ ⟨4,43⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)))
private theorem c_35 : checkTwoVarTree false (-737280) (671744) (16384) (16384) (425984) (-884736) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree false (-753664) (671744) (32768) (16384) (425984) (-884736) (32768) (32768) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨104,-8⟩ ⟨-1,0⟩ 8)) (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-40⟩ ⟨-1,0⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨128,36⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,40⟩ ⟨-1,-1⟩ 4)))) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨72,-4⟩ ⟨0,0⟩ ⟨7,35⟩ 7)))
private theorem c_37 : checkTwoVarTree false (-770048) (663552) (16384) (8192) (491520) (-884736) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,12⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-8⟩ ⟨-1,0⟩ 2) (.splitY2 (.leaf ⟨0,1⟩ ⟨128,8⟩ ⟨-1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨104,-4⟩ ⟨-1,0⟩ 3)))) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4))
private theorem c_38 : checkTwoVarTree false (-770048) (679936) (16384) (8192) (491520) (-884736) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree false (-770048) (671744) (16384) (16384) (491520) (-884736) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨96,14⟩ ⟨-1,0⟩ 7)) (.leaf ⟨-1,1⟩ ⟨102,10⟩ ⟨-1,-1⟩ 3)) (.splitY3 .skip (.leaf ⟨72,0⟩ ⟨0,0⟩ ⟨5,35⟩ 2))) .skip) (.splitX3 (.leaf ⟨116,-2⟩ ⟨0,0⟩ ⟨7,45⟩ 3) (.leaf ⟨120,-6⟩ ⟨0,0⟩ ⟨9,58⟩ 5)))
private theorem c_40 : checkTwoVarTree false (-737280) (663552) (16384) (8192) (491520) (-884736) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨106,10⟩ ⟨-1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨100,-40⟩ ⟨-1,0⟩ 3)) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨108,12⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨-1,1⟩ ⟨100,4⟩ ⟨-1,-1⟩ 5))) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨112,-10⟩ ⟨0,0⟩ ⟨13,65⟩ 3)) (.splitY3 .skip (.leaf ⟨0,1⟩ ⟨112,0⟩ ⟨-1,-1⟩ 3))) .skip)) (.splitX3 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨7,45⟩ 3) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨3,14⟩ 5)))
private theorem c_41 : checkTwoVarTree false (-737280) (679936) (16384) (8192) (491520) (-884736) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree false (-737280) (671744) (16384) (16384) (491520) (-884736) (32768) (32768) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_39 t_42
private theorem c_43 : checkTwoVarTree false (-753664) (671744) (32768) (16384) (491520) (-884736) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .splitX3 t_36 t_43
private theorem c_44 : checkTwoVarTree false (-753664) (671744) (32768) (16384) (458752) (-884736) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_36 c_43
private def t_45 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_45 : checkTwoVarTree false (-753664) (671744) (32768) (16384) (458752) (-819200) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree false (-753664) (671744) (32768) (16384) (458752) (-851968) (65536) (65536) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,43⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 7)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2))))
private theorem c_47 : checkTwoVarTree false (-753664) (704512) (32768) (16384) (425984) (-884736) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨120,10⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨110,-20⟩ ⟨-1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)))
private theorem c_48 : checkTwoVarTree false (-770048) (704512) (16384) (16384) (491520) (-884736) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨104,-42⟩ ⟨-1,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,8⟩ ⟨-1,-1⟩ 4)) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,63⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,63⟩ 5))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,46⟩ 2) (.leaf ⟨92,-8⟩ ⟨0,0⟩ ⟨9,42⟩ 4)))
private theorem c_49 : checkTwoVarTree false (-737280) (696320) (16384) (8192) (491520) (-884736) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-42⟩ ⟨-1,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,8⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,63⟩ 6)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨46,-4⟩ ⟨0,0⟩ ⟨4,21⟩ 5)))
private theorem c_50 : checkTwoVarTree false (-737280) (712704) (16384) (8192) (491520) (-884736) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree false (-737280) (704512) (16384) (16384) (491520) (-884736) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_48 t_51
private theorem c_52 : checkTwoVarTree false (-753664) (704512) (32768) (16384) (491520) (-884736) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := .splitX3 t_47 t_52
private theorem c_53 : checkTwoVarTree false (-753664) (704512) (32768) (16384) (458752) (-884736) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_47 c_52
private def t_54 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_54 : checkTwoVarTree false (-753664) (704512) (32768) (16384) (458752) (-819200) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree false (-753664) (704512) (32768) (16384) (458752) (-851968) (65536) (65536) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY2 t_46 t_55
private theorem c_56 : checkTwoVarTree false (-753664) (688128) (32768) (32768) (458752) (-851968) (65536) (65536) t_56 = true := combine_splitY2 (by decide) c_46 c_55
private def t_57 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨20,-1⟩ ⟨0,0⟩ ⟨0,8⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨4,43⟩ 2)) (.splitX3 (.leaf ⟨62,0⟩ ⟨0,0⟩ ⟨1,23⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨4,43⟩ 2))) (.leaf ⟨59,4⟩ ⟨0,0⟩ ⟨0,16⟩ 3))
private theorem c_57 : checkTwoVarTree false (-688128) (688128) (32768) (32768) (425984) (-884736) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨72,-4⟩ ⟨0,0⟩ ⟨5,35⟩ 2)) .skip) (.splitX2 (.splitY3 (.leaf ⟨40,-2⟩ ⟨0,0⟩ ⟨3,22⟩ 4) (.leaf ⟨94,-2⟩ ⟨0,0⟩ ⟨6,43⟩ 2)) (.splitY3 .skip (.leaf ⟨26,1⟩ ⟨0,0⟩ ⟨0,12⟩ 2)))) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨120,-8⟩ ⟨0,0⟩ ⟨13,65⟩ 4)) .skip))) (.splitX3 (.leaf ⟨128,-2⟩ ⟨0,0⟩ ⟨7,46⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,42⟩ 3)))
private theorem c_58 : checkTwoVarTree false (-688128) (688128) (32768) (32768) (491520) (-884736) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX3 t_57 t_58
private theorem c_59 : checkTwoVarTree false (-688128) (688128) (32768) (32768) (458752) (-884736) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_60 : checkTwoVarTree false (-688128) (688128) (32768) (32768) (458752) (-819200) (65536) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY3 t_59 t_60
private theorem c_61 : checkTwoVarTree false (-688128) (688128) (32768) (32768) (458752) (-851968) (65536) (65536) t_61 = true := combine_splitY3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitX2 t_56 t_61
private theorem c_62 : checkTwoVarTree false (-720896) (688128) (65536) (32768) (458752) (-851968) (65536) (65536) t_62 = true := combine_splitX2 (by decide) c_56 c_61
private def t_63 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3))
private theorem c_63 : checkTwoVarTree false (-753664) (737280) (32768) (16384) (425984) (-884736) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) .skip)
private theorem c_64 : checkTwoVarTree false (-770048) (737280) (16384) (16384) (491520) (-884736) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,-32⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨104,-36⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨104,-36⟩ ⟨-1,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨98,24⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,2⟩ ⟨-1,0⟩ 7)))
private theorem c_65 : checkTwoVarTree false (-737280) (729088) (16384) (8192) (491520) (-884736) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨126,-24⟩ ⟨-1,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,2⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨98,4⟩ ⟨-1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3))
private theorem c_66 : checkTwoVarTree false (-737280) (745472) (16384) (8192) (491520) (-884736) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree false (-737280) (737280) (16384) (16384) (491520) (-884736) (32768) (32768) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX2 t_64 t_67
private theorem c_68 : checkTwoVarTree false (-753664) (737280) (32768) (16384) (491520) (-884736) (32768) (32768) t_68 = true := combine_splitX2 (by decide) c_64 c_67
private def t_69 : TwoVarTree := .splitX3 t_63 t_68
private theorem c_69 : checkTwoVarTree false (-753664) (737280) (32768) (16384) (458752) (-884736) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_63 c_68
private def t_70 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_70 : checkTwoVarTree false (-753664) (737280) (32768) (16384) (458752) (-819200) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY3 t_69 t_70
private theorem c_71 : checkTwoVarTree false (-753664) (737280) (32768) (16384) (458752) (-851968) (65536) (65536) t_71 = true := combine_splitY3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨112,12⟩ ⟨-1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_72 : checkTwoVarTree false (-753664) (770048) (32768) (16384) (458752) (-851968) (65536) (65536) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree false (-753664) (753664) (32768) (32768) (458752) (-851968) (65536) (65536) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 5) (.leaf ⟨58,0⟩ ⟨0,0⟩ ⟨1,14⟩ 2)) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3)))
private theorem c_74 : checkTwoVarTree false (-688128) (737280) (32768) (16384) (425984) (-884736) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨100,24⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨126,-2⟩ ⟨0,0⟩ ⟨9,66⟩ 3) (.leaf ⟨-1,1⟩ ⟨100,20⟩ ⟨-1,-1⟩ 3)) (.splitY3 (.leaf ⟨120,-18⟩ ⟨0,0⟩ ⟨9,67⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,24⟩ ⟨-1,-1⟩ 2))))
private theorem c_75 : checkTwoVarTree false (-704512) (729088) (16384) (8192) (475136) (-901120) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨124,18⟩ ⟨-1,-1⟩ 8)) (.splitY3 (.leaf ⟨104,-8⟩ ⟨0,0⟩ ⟨12,63⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 3))) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,66⟩ 4)))
private theorem c_76 : checkTwoVarTree false (-704512) (729088) (16384) (8192) (507904) (-901120) (16384) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX3 t_75 t_76
private theorem c_77 : checkTwoVarTree false (-704512) (729088) (16384) (8192) (491520) (-901120) (32768) (16384) t_77 = true := combine_splitX3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 4)
private theorem c_78 : checkTwoVarTree false (-704512) (729088) (16384) (8192) (491520) (-868352) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY3 t_77 t_78
private theorem c_79 : checkTwoVarTree false (-704512) (729088) (16384) (8192) (491520) (-884736) (32768) (32768) t_79 = true := combine_splitY3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨104,-8⟩ ⟨-1,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,20⟩ ⟨-1,-1⟩ 4)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨96,24⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨128,-6⟩ ⟨0,0⟩ ⟨13,66⟩ 3)) (.splitY3 (.leaf ⟨36,-2⟩ ⟨0,0⟩ ⟨4,21⟩ 3) (.leaf ⟨-1,1⟩ ⟨94,24⟩ ⟨-1,-1⟩ 3))))) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3))
private theorem c_80 : checkTwoVarTree false (-704512) (745472) (16384) (8192) (491520) (-884736) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY2 t_79 t_80
private theorem c_81 : checkTwoVarTree false (-704512) (737280) (16384) (16384) (491520) (-884736) (32768) (32768) t_81 = true := combine_splitY2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨128,-12⟩ ⟨0,0⟩ ⟨9,67⟩ 3) (.leaf ⟨102,0⟩ ⟨0,0⟩ ⟨6,43⟩ 2)) (.splitY3 .skip (.leaf ⟨128,-14⟩ ⟨0,0⟩ ⟨13,66⟩ 3))) (.splitX3 (.leaf ⟨140,0⟩ ⟨0,0⟩ ⟨7,46⟩ 2) (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨9,43⟩ 4)))
private theorem c_82 : checkTwoVarTree false (-671744) (737280) (16384) (16384) (491520) (-884736) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree false (-688128) (737280) (32768) (16384) (491520) (-884736) (32768) (32768) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX3 t_74 t_83
private theorem c_84 : checkTwoVarTree false (-688128) (737280) (32768) (16384) (458752) (-884736) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_74 c_83
private def t_85 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_85 : checkTwoVarTree false (-688128) (737280) (32768) (16384) (458752) (-819200) (65536) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY3 t_84 t_85
private theorem c_86 : checkTwoVarTree false (-688128) (737280) (32768) (16384) (458752) (-851968) (65536) (65536) t_86 = true := combine_splitY3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 2))
private theorem c_87 : checkTwoVarTree false (-688128) (770048) (32768) (16384) (425984) (-884736) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,10⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨102,-40⟩ ⟨-1,0⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨102,-14⟩ ⟨-1,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,8⟩ ⟨-1,-1⟩ 4))) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨110,0⟩ ⟨0,0⟩ ⟨8,43⟩ 3)))
private theorem c_88 : checkTwoVarTree false (-704512) (761856) (16384) (8192) (491520) (-884736) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨108,-54⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-12⟩ ⟨-1,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,8⟩ ⟨-1,-1⟩ 3))) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 2))
private theorem c_89 : checkTwoVarTree false (-704512) (778240) (16384) (8192) (491520) (-884736) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree false (-704512) (770048) (16384) (16384) (491520) (-884736) (32768) (32768) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨108,-8⟩ ⟨-1,-1⟩ 6) (.splitY3 (.leaf ⟨136,-6⟩ ⟨0,0⟩ ⟨9,67⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-8⟩ ⟨-1,-1⟩ 4))) (.splitY3 (.leaf ⟨56,-5⟩ ⟨0,0⟩ ⟨6,32⟩ 3) (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨13,66⟩ 4))) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 4))
private theorem c_91 : checkTwoVarTree false (-671744) (761856) (16384) (8192) (491520) (-884736) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,41⟩ 3) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨28,-3⟩ ⟨0,0⟩ ⟨3,16⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-12⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,-18⟩ ⟨-1,-1⟩ 4)) (.splitY3 (.leaf ⟨56,-9⟩ ⟨0,0⟩ ⟨6,32⟩ 3) (.leaf ⟨140,-4⟩ ⟨0,0⟩ ⟨13,67⟩ 3)))) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3))
private theorem c_92 : checkTwoVarTree false (-671744) (778240) (16384) (8192) (491520) (-884736) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree false (-671744) (770048) (16384) (16384) (491520) (-884736) (32768) (32768) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitX2 t_90 t_93
private theorem c_94 : checkTwoVarTree false (-688128) (770048) (32768) (16384) (491520) (-884736) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_90 c_93
private def t_95 : TwoVarTree := .splitX3 t_87 t_94
private theorem c_95 : checkTwoVarTree false (-688128) (770048) (32768) (16384) (458752) (-884736) (65536) (32768) t_95 = true := combine_splitX3 (by decide) c_87 c_94
private def t_96 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_96 : checkTwoVarTree false (-688128) (770048) (32768) (16384) (458752) (-819200) (65536) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY3 t_95 t_96
private theorem c_97 : checkTwoVarTree false (-688128) (770048) (32768) (16384) (458752) (-851968) (65536) (65536) t_97 = true := combine_splitY3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitY2 t_86 t_97
private theorem c_98 : checkTwoVarTree false (-688128) (753664) (32768) (32768) (458752) (-851968) (65536) (65536) t_98 = true := combine_splitY2 (by decide) c_86 c_97
private def t_99 : TwoVarTree := .splitX2 t_73 t_98
private theorem c_99 : checkTwoVarTree false (-720896) (753664) (65536) (32768) (458752) (-851968) (65536) (65536) t_99 = true := combine_splitX2 (by decide) c_73 c_98
private def t_100 : TwoVarTree := .splitY2 t_62 t_99
private theorem c_100 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (458752) (-851968) (65536) (65536) t_100 = true := combine_splitY2 (by decide) c_62 c_99
private def t_101 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨44,-1⟩ ⟨0,0⟩ ⟨0,16⟩ 3) .skip) (.leaf ⟨32,3⟩ ⟨0,0⟩ ⟨0,8⟩ 3)) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨1,26⟩ 2) (.leaf ⟨58,-1⟩ ⟨0,0⟩ ⟨2,22⟩ 4)) (.leaf ⟨18,1⟩ ⟨0,0⟩ ⟨0,4⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨52,-1⟩ ⟨0,0⟩ ⟨0,16⟩ 2) (.leaf ⟨124,-10⟩ ⟨0,0⟩ ⟨4,45⟩ 4)) (.leaf ⟨70,0⟩ ⟨0,0⟩ ⟨1,14⟩ 2))))
private theorem c_101 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (425984) (-884736) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨47,7⟩ ⟨0,0⟩ ⟨0,16⟩ 3) .skip)) .skip) (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨6,41⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨6,41⟩ 4)) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨142,0⟩ ⟨0,0⟩ ⟨13,67⟩ 4)) .skip))) (.splitX3 (.leaf ⟨51,6⟩ ⟨0,0⟩ ⟨0,16⟩ 2) (.leaf ⟨116,-8⟩ ⟨0,0⟩ ⟨9,43⟩ 4))) (.splitY3 .skip (.splitX3 (.leaf ⟨55,7⟩ ⟨0,0⟩ ⟨0,16⟩ 2) .skip))))
private theorem c_102 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (491520) (-884736) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX3 t_101 t_102
private theorem c_103 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (458752) (-884736) (65536) (32768) t_103 = true := combine_splitX3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_104 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (458752) (-819200) (65536) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY3 t_103 t_104
private theorem c_105 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (458752) (-851968) (65536) (65536) t_105 = true := combine_splitY3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitX2 t_100 t_105
private theorem c_106 : checkTwoVarTree false (-655360) (720896) (131072) (65536) (458752) (-851968) (65536) (65536) t_106 = true := combine_splitX2 (by decide) c_100 c_105
private def t_107 : TwoVarTree := .splitY2 t_33 t_106
private theorem c_107 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (458752) (-851968) (65536) (65536) t_107 = true := combine_splitY2 (by decide) c_33 c_106
private def t_108 : TwoVarTree := .splitX3 t_2 t_107
private theorem c_108 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (393216) (-851968) (131072) (65536) t_108 = true := combine_splitX3 (by decide) c_2 c_107

def s2_tree_65 : TwoVarTree := t_108
theorem s2_cert_65 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (393216) (-851968) (131072) (65536) s2_tree_65 = true := c_108

end DualSmale
