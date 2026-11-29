import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨19,95⟩ ⟨112,-4⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨-1,36⟩ ⟨48,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨15,95⟩ ⟨136,-2⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨104,-4⟩ ⟨-3,-144⟩ ⟨0,0⟩ 6)) (.leaf ⟨56,3⟩ ⟨18,-78⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨16,83⟩ ⟨122,-22⟩ ⟨0,0⟩ 4) (.leaf ⟨7,86⟩ ⟨144,2⟩ ⟨0,0⟩ 3)) (.leaf ⟨6,18⟩ ⟨214,20⟩ ⟨1,-1⟩ 4))))
private theorem c_0 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-753664) (540672) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨23,84⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) .skip)) (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨-3,108⟩ ⟨148,4⟩ ⟨0,0⟩ 4) (.leaf ⟨96,-8⟩ ⟨-3,-144⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨128,0⟩ ⟨-3,-128⟩ ⟨0,0⟩ 6) (.leaf ⟨5,22⟩ ⟨32,0⟩ ⟨0,0⟩ 3))))
private theorem c_1 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-753664) (573440) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-753664) (557056) (32768) (32768) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.leaf ⟨12,127⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨22,91⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_3 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-688128) (557056) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-720896) (557056) (65536) (32768) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨96,-18⟩ ⟨-31,-147⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,29⟩ ⟨48,2⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,31⟩ ⟨56,4⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,9⟩ ⟨156,16⟩ ⟨1,-2⟩ 3) .skip))) (.leaf ⟨2,89⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_5 : checkTwoVarTree true (409600) (827392) (16384) (8192) (-753664) (557056) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,7⟩ ⟨186,32⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,8⟩ ⟨202,40⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,1⟩ ⟨92,0⟩ ⟨0,-1⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨-1,6⟩ ⟨118,32⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,11⟩ ⟨200,16⟩ ⟨1,-2⟩ 7)) (.leaf ⟨0,63⟩ ⟨144,4⟩ ⟨0,0⟩ 5)))
private theorem c_6 : checkTwoVarTree true (409600) (843776) (16384) (8192) (-753664) (557056) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (409600) (835584) (16384) (16384) (-753664) (557056) (32768) (32768) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨-9,-128⟩ ⟨0,0⟩ 6) (.leaf ⟨11,65⟩ ⟨142,-6⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,15⟩ ⟨218,82⟩ ⟨3,-3⟩ 3) (.splitY2 (.leaf ⟨4,9⟩ ⟨158,16⟩ ⟨1,-2⟩ 4) (.leaf ⟨4,9⟩ ⟨178,16⟩ ⟨1,-2⟩ 3))) (.leaf ⟨-5,62⟩ ⟨128,10⟩ ⟨0,0⟩ 4)))
private theorem c_8 : checkTwoVarTree true (442368) (827392) (16384) (8192) (-753664) (557056) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.leaf ⟨-7,64⟩ ⟨152,28⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨2,10⟩ ⟨204,20⟩ ⟨1,-2⟩ 4) (.leaf ⟨-5,62⟩ ⟨146,2⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,4⟩ ⟨124,-16⟩ ⟨0,-1⟩ 4)))
private theorem c_9 : checkTwoVarTree true (442368) (843776) (16384) (8192) (-753664) (557056) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (442368) (835584) (16384) (16384) (-753664) (557056) (32768) (32768) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_7 t_10
private theorem c_11 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-753664) (557056) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := (.splitX2 (.leaf ⟨1,33⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨32,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 2))
private theorem c_12 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-688128) (557056) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-720896) (557056) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY2 t_4 t_13
private theorem c_14 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-720896) (557056) (65536) (32768) t_14 = true := combine_splitY2 (by decide) c_4 c_13
private def t_15 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨1,-64⟩ ⟨0,0⟩ 4) (.leaf ⟨6,20⟩ ⟨198,32⟩ ⟨1,-1⟩ 4)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨9,82⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,11⟩ ⟨16,0⟩ ⟨0,0⟩ 3)))
private theorem c_15 : checkTwoVarTree true (475136) (794624) (16384) (8192) (-753664) (557056) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨1,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨5,63⟩ ⟨136,12⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨9,17⟩ ⟨218,26⟩ ⟨2,-1⟩ 3) (.leaf ⟨5,9⟩ ⟨184,0⟩ ⟨1,-2⟩ 4)) (.leaf ⟨5,18⟩ ⟨146,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨3,13⟩ ⟨176,48⟩ ⟨1,-1⟩ 4)))
private theorem c_16 : checkTwoVarTree true (475136) (811008) (16384) (8192) (-753664) (557056) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (475136) (802816) (16384) (16384) (-753664) (557056) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨15,23⟩ ⟨184,-20⟩ ⟨1,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨5,14⟩ ⟨138,4⟩ ⟨1,-1⟩ 3) (.leaf ⟨6,15⟩ ⟨166,4⟩ ⟨1,-1⟩ 3)) (.leaf ⟨3,16⟩ ⟨208,48⟩ ⟨1,-1⟩ 6))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨3,12⟩ ⟨184,16⟩ ⟨1,-1⟩ 3) (.leaf ⟨3,8⟩ ⟨164,32⟩ ⟨1,-2⟩ 6)) (.leaf ⟨8,19⟩ ⟨218,24⟩ ⟨1,0⟩ 2))))
private theorem c_18 : checkTwoVarTree true (507904) (802816) (16384) (16384) (-753664) (557056) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-753664) (557056) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX2 (.leaf ⟨7,65⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨5,20⟩ ⟨58,-2⟩ ⟨0,0⟩ 4))
private theorem c_20 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-688128) (557056) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-720896) (557056) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,12⟩ ⟨214,48⟩ ⟨1,-1⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨3,9⟩ ⟨184,24⟩ ⟨1,-2⟩ 6) (.leaf ⟨3,9⟩ ⟨208,32⟩ ⟨1,-2⟩ 4)) (.leaf ⟨10,13⟩ ⟨170,-84⟩ ⟨0,-1⟩ 3))) (.leaf ⟨-2,17⟩ ⟨188,74⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨5,14⟩ ⟨218,38⟩ ⟨1,-1⟩ 4) (.splitY3 (.leaf ⟨4,5⟩ ⟨218,-64⟩ ⟨0,-1⟩ 2) (.leaf ⟨8,7⟩ ⟨182,-80⟩ ⟨0,-1⟩ 3))))
private theorem c_22 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-753664) (557056) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,58⟩ ⟨0,-1⟩ 4))
private theorem c_23 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-688128) (557056) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-720896) (557056) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-720896) (557056) (65536) (32768) t_25 = true := combine_splitY2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := .splitX2 t_14 t_25
private theorem c_26 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-720896) (557056) (65536) (32768) t_26 = true := combine_splitX2 (by decide) c_14 c_25
private def t_27 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-9,60⟩ ⟨142,24⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨-5,59⟩ ⟨136,14⟩ ⟨0,0⟩ 4) (.leaf ⟨6,27⟩ ⟨146,-48⟩ ⟨0,-1⟩ 3)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨6,13⟩ ⟨120,-48⟩ ⟨0,-1⟩ 3)))))))
private theorem c_27 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-770048) (606208) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-1,33⟩ ⟨140,6⟩ ⟨1,0⟩ 4))))
private theorem c_28 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-737280) (606208) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,41⟩ ⟨132,-22⟩ ⟨0,-1⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨5,41⟩ ⟨136,-32⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,6⟩ ⟨212,52⟩ ⟨1,-3⟩ 3)) (.leaf ⟨1,30⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))
private theorem c_29 : checkTwoVarTree true (409600) (835584) (16384) (16384) (-737280) (606208) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,50⟩ ⟨146,-16⟩ ⟨0,-1⟩ 7) (.leaf ⟨8,59⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨13,59⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitX2 (.leaf ⟨-9,62⟩ ⟨152,16⟩ ⟨0,0⟩ 4) (.leaf ⟨7,10⟩ ⟨134,-62⟩ ⟨0,-1⟩ 3)))
private theorem c_30 : checkTwoVarTree true (442368) (835584) (16384) (16384) (-737280) (606208) (16384) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-737280) (606208) (16384) (16384) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitY2 t_28 t_31
private theorem c_32 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-737280) (606208) (16384) (16384) t_32 = true := combine_splitY2 (by decide) c_28 c_31
private def t_33 : TwoVarTree := .splitX3 t_27 t_32
private theorem c_33 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-753664) (606208) (32768) (16384) t_33 = true := combine_splitX3 (by decide) c_27 c_32
private def t_34 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨2,45⟩ ⟨112,-6⟩ ⟨0,0⟩ 5)))) .skip) (.splitY2 (.splitY3 (.leaf ⟨1,17⟩ ⟨218,90⟩ ⟨3,-2⟩ 3) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,59⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨4,5⟩ ⟨100,-54⟩ ⟨0,-1⟩ 2) .skip)) (.leaf ⟨7,12⟩ ⟨112,-68⟩ ⟨0,-1⟩ 4))))))
private theorem c_34 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-753664) (638976) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-753664) (622592) (32768) (32768) t_35 = true := combine_splitY3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨8,3⟩ ⟨68,-66⟩ ⟨0,-1⟩ 7)) (.splitX2 (.leaf ⟨1,16⟩ ⟨136,16⟩ ⟨1,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨7,12⟩ ⟨216,2⟩ ⟨1,-4⟩ 5) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-4⟩ 6)))))
private theorem c_36 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-770048) (606208) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨5,21⟩ ⟨218,44⟩ ⟨2,-1⟩ 3)) (.leaf ⟨11,84⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨4,52⟩ ⟨136,-16⟩ ⟨0,-1⟩ 4) (.leaf ⟨3,9⟩ ⟨176,32⟩ ⟨1,-2⟩ 3)) (.leaf ⟨2,13⟩ ⟨206,32⟩ ⟨1,-2⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨1,18⟩ ⟨144,26⟩ ⟨1,0⟩ 3) (.leaf ⟨7,14⟩ ⟨208,16⟩ ⟨1,-2⟩ 4)) (.leaf ⟨3,13⟩ ⟨198,48⟩ ⟨1,-1⟩ 5)))
private theorem c_37 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-737280) (606208) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-753664) (606208) (32768) (16384) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,17⟩ ⟨218,90⟩ ⟨3,-2⟩ 2)) (.leaf ⟨4,13⟩ ⟨218,66⟩ ⟨2,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-4⟩ 6) (.leaf ⟨2,3⟩ ⟨92,-14⟩ ⟨0,-1⟩ 3)))
private theorem c_39 : checkTwoVarTree true (475136) (827392) (16384) (8192) (-753664) (606208) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,6⟩ ⟨188,-24⟩ ⟨0,-4⟩ 5) (.leaf ⟨1,37⟩ ⟨164,-24⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨4,9⟩ ⟨188,10⟩ ⟨1,-1⟩ 2) (.leaf ⟨11,38⟩ ⟨136,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,2⟩ ⟨90,0⟩ ⟨0,-1⟩ 5))
private theorem c_40 : checkTwoVarTree true (475136) (843776) (16384) (8192) (-753664) (606208) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (475136) (835584) (16384) (16384) (-753664) (606208) (32768) (16384) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨6,13⟩ ⟨154,-8⟩ ⟨1,0⟩ 5) (.leaf ⟨7,40⟩ ⟨136,-8⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨0,2⟩ ⟨196,56⟩ ⟨1,-1⟩ 4) (.leaf ⟨6,7⟩ ⟨214,-84⟩ ⟨0,-1⟩ 2)))
private theorem c_42 : checkTwoVarTree true (507904) (835584) (16384) (16384) (-753664) (606208) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-753664) (606208) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitY2 t_38 t_43
private theorem c_44 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-753664) (606208) (32768) (16384) t_44 = true := combine_splitY2 (by decide) c_38 c_43
private def t_45 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨84,-16⟩ ⟨0,-1⟩ 3)))) .skip) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨2,8⟩ ⟨146,28⟩ ⟨1,-1⟩ 4) .skip) (.leaf ⟨1,9⟩ ⟨184,16⟩ ⟨1,-2⟩ 7)) (.splitX2 (.leaf ⟨2,5⟩ ⟨136,44⟩ ⟨1,-1⟩ 3) (.leaf ⟨4,8⟩ ⟨218,36⟩ ⟨1,-2⟩ 3)))))
private theorem c_45 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-770048) (638976) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,15⟩ ⟨202,16⟩ ⟨1,-2⟩ 5))) .skip) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,10⟩ ⟨162,20⟩ ⟨1,-2⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨3,17⟩ ⟨192,12⟩ ⟨1,-2⟩ 3) (.leaf ⟨3,11⟩ ⟨212,18⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨3,8⟩ ⟨164,32⟩ ⟨1,-2⟩ 3) (.leaf ⟨8,13⟩ ⟨128,-56⟩ ⟨0,-1⟩ 3)))))
private theorem c_46 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-737280) (638976) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨2,13⟩ ⟨218,74⟩ ⟨2,-1⟩ 3) (.splitY2 (.leaf ⟨2,7⟩ ⟨134,40⟩ ⟨1,-1⟩ 3) (.leaf ⟨3,4⟩ ⟨94,-34⟩ ⟨0,-1⟩ 3))) (.splitX2 (.leaf ⟨2,6⟩ ⟨214,60⟩ ⟨1,-3⟩ 5) (.leaf ⟨0,2⟩ ⟨218,72⟩ ⟨1,-3⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨5,8⟩ ⟨114,-48⟩ ⟨0,-1⟩ 3) (.leaf ⟨8,39⟩ ⟨128,-14⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,5⟩ ⟨126,-18⟩ ⟨0,-1⟩ 3)))
private theorem c_47 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-737280) (638976) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-737280) (638976) (16384) (16384) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX3 t_45 t_48
private theorem c_49 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-753664) (638976) (32768) (16384) t_49 = true := combine_splitX3 (by decide) c_45 c_48
private def t_50 : TwoVarTree := .splitY3 t_44 t_49
private theorem c_50 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-753664) (622592) (32768) (32768) t_50 = true := combine_splitY3 (by decide) c_44 c_49
private def t_51 : TwoVarTree := .splitX2 t_35 t_50
private theorem c_51 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-753664) (622592) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_35 c_50
private def t_52 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨108,-18⟩ ⟨-23,-144⟩ ⟨0,0⟩ 4)) (.leaf ⟨15,103⟩ ⟨144,2⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨96,-14⟩ ⟨-25,-143⟩ ⟨0,0⟩ 4) (.leaf ⟨96,-8⟩ ⟨3,-160⟩ ⟨0,0⟩ 3)) (.leaf ⟨9,76⟩ ⟨136,0⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨44,-2⟩ ⟨-1,-64⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,43⟩ ⟨64,0⟩ ⟨0,0⟩ 5))))
private theorem c_52 : checkTwoVarTree true (409600) (802816) (16384) (16384) (-688128) (622592) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨-1,-64⟩ ⟨0,0⟩ 4) (.leaf ⟨12,45⟩ ⟨80,-8⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨24,85⟩ ⟨128,0⟩ ⟨0,0⟩ 8))) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨-3,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨3,6⟩ ⟨106,0⟩ ⟨0,-1⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,39⟩ ⟨128,-16⟩ ⟨0,-1⟩ 6)) (.leaf ⟨0,18⟩ ⟨218,74⟩ ⟨2,-1⟩ 3)) (.leaf ⟨3,14⟩ ⟨218,56⟩ ⟨1,-3⟩ 5))))
private theorem c_53 : checkTwoVarTree true (442368) (802816) (16384) (16384) (-688128) (622592) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-688128) (622592) (32768) (32768) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨-13,-127⟩ ⟨0,0⟩ 5) (.leaf ⟨1,3⟩ ⟨88,16⟩ ⟨0,-1⟩ 6)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,8⟩ ⟨70,-4⟩ ⟨0,-1⟩ 4)) (.leaf ⟨12,41⟩ ⟨144,-56⟩ ⟨0,-1⟩ 6)) (.splitX2 (.leaf ⟨0,61⟩ ⟨128,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨5,62⟩ ⟨144,-4⟩ ⟨0,0⟩ 3))))
private theorem c_55 : checkTwoVarTree true (409600) (827392) (16384) (8192) (-688128) (622592) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.leaf ⟨1,65⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-3,61⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,31⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,5⟩ ⟨218,38⟩ ⟨0,-4⟩ 3)))
private theorem c_56 : checkTwoVarTree true (409600) (843776) (16384) (8192) (-688128) (622592) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (409600) (835584) (16384) (16384) (-688128) (622592) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-4,63⟩ ⟨146,10⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,14⟩ ⟨218,84⟩ ⟨2,-1⟩ 3) (.leaf ⟨-2,15⟩ ⟨34,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨-3,61⟩ ⟨144,8⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,2⟩ ⟨120,-16⟩ ⟨0,-1⟩ 4))) (.splitY3 (.leaf ⟨1,2⟩ ⟨134,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨6,7⟩ ⟨128,-72⟩ ⟨0,-1⟩ 6)))
private theorem c_58 : checkTwoVarTree true (442368) (835584) (16384) (16384) (-688128) (622592) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-688128) (622592) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY2 t_54 t_59
private theorem c_60 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-688128) (622592) (32768) (32768) t_60 = true := combine_splitY2 (by decide) c_54 c_59
private def t_61 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨3,85⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨2,25⟩ ⟨192,24⟩ ⟨1,-2⟩ 3) (.leaf ⟨2,21⟩ ⟨210,36⟩ ⟨1,-2⟩ 3))) (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 3)))
private theorem c_61 : checkTwoVarTree true (475136) (794624) (16384) (8192) (-688128) (622592) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.leaf ⟨5,48⟩ ⟨116,2⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,42⟩ ⟨130,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨3,12⟩ ⟨218,56⟩ ⟨1,-4⟩ 3)) (.leaf ⟨6,45⟩ ⟨112,-8⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,2⟩ ⟨100,0⟩ ⟨0,-1⟩ 5)))
private theorem c_62 : checkTwoVarTree true (475136) (811008) (16384) (8192) (-688128) (622592) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (475136) (802816) (16384) (16384) (-688128) (622592) (32768) (32768) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,31⟩ ⟨76,-8⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨13,58⟩ ⟨128,-12⟩ ⟨0,0⟩ 5) (.leaf ⟨1,60⟩ ⟨144,32⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,7⟩ ⟨140,-24⟩ ⟨0,-1⟩ 4))) (.splitY3 (.leaf ⟨9,40⟩ ⟨128,-12⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨7,16⟩ ⟨138,-36⟩ ⟨0,-1⟩ 3) (.leaf ⟨6,7⟩ ⟨144,-48⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨0,-1⟩ 3))))
private theorem c_64 : checkTwoVarTree true (507904) (802816) (16384) (16384) (-688128) (622592) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-688128) (622592) (32768) (32768) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨122,0⟩ ⟨0,-1⟩ 6) (.splitX3 (.leaf ⟨6,3⟩ ⟨126,-72⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨0,-1⟩ 3))) (.leaf ⟨11,40⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨8,41⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨160,16⟩ ⟨0,-1⟩ 4)))
private theorem c_66 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-688128) (622592) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-688128) (622592) (32768) (32768) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX2 t_60 t_67
private theorem c_68 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-688128) (622592) (32768) (32768) t_68 = true := combine_splitX2 (by decide) c_60 c_67
private def t_69 : TwoVarTree := .splitX3 t_51 t_68
private theorem c_69 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-720896) (622592) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_51 c_68
private def t_70 : TwoVarTree := .splitY3 t_26 t_69
private theorem c_70 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-720896) (589824) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_26 c_69
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,15⟩ ⟨104,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨130,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,4⟩ ⟨218,86⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,5⟩ ⟨212,52⟩ ⟨1,-4⟩ 7)) (.leaf ⟨0,1⟩ ⟨100,0⟩ ⟨0,-1⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨82,0⟩ ⟨0,-1⟩ 6) (.leaf ⟨1,1⟩ ⟨154,0⟩ ⟨0,-1⟩ 3))))
private theorem c_71 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-753664) (557056) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.leaf ⟨2,11⟩ ⟨168,50⟩ ⟨1,0⟩ 6) (.leaf ⟨0,9⟩ ⟨194,88⟩ ⟨1,0⟩ 3))
private theorem c_72 : checkTwoVarTree true (442368) (868352) (16384) (16384) (-753664) (557056) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-753664) (557056) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,76⟩ ⟨0,-1⟩ 4))
private theorem c_74 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-688128) (557056) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-720896) (557056) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,2⟩ ⟨140,50⟩ ⟨1,-2⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨1,9⟩ ⟨208,36⟩ ⟨1,-3⟩ 3) .skip) (.leaf ⟨1,6⟩ ⟨214,40⟩ ⟨1,-3⟩ 3))) (.splitX2 (.leaf ⟨4,3⟩ ⟨104,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,23⟩ ⟨144,-8⟩ ⟨0,-1⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨150,56⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,2⟩ ⟨218,70⟩ ⟨1,-3⟩ 5)) (.leaf ⟨-4,37⟩ ⟨126,10⟩ ⟨0,0⟩ 4)))
private theorem c_76 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-753664) (606208) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,9⟩ ⟨212,40⟩ ⟨1,-3⟩ 4) (.leaf ⟨7,12⟩ ⟨130,-58⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-5⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-5⟩ 3)) (.leaf ⟨0,1⟩ ⟨118,16⟩ ⟨0,-1⟩ 3)))
private theorem c_77 : checkTwoVarTree true (442368) (868352) (16384) (16384) (-753664) (606208) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-753664) (606208) (32768) (16384) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨-2,13⟩ ⟨190,54⟩ ⟨1,-1⟩ 4))) .skip) (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨5,7⟩ ⟨106,-56⟩ ⟨0,-1⟩ 3)) .skip) (.splitX2 (.leaf ⟨5,6⟩ ⟨102,-66⟩ ⟨0,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨0,-1⟩ 4) (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨218,46⟩ ⟨0,-8⟩ 4))) (.splitY3 (.leaf ⟨2,7⟩ ⟨128,-32⟩ ⟨0,-1⟩ 2) (.leaf ⟨1,3⟩ ⟨104,-28⟩ ⟨0,-1⟩ 2))))))
private theorem c_79 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-770048) (638976) (16384) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,6⟩ ⟨218,64⟩ ⟨1,-4⟩ 3) .skip) (.leaf ⟨0,3⟩ ⟨218,70⟩ ⟨1,-5⟩ 4)) (.leaf ⟨2,9⟩ ⟨100,-32⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,7⟩ ⟨174,56⟩ ⟨1,-1⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨5,20⟩ ⟨142,-46⟩ ⟨0,-1⟩ 3) (.splitY2 (.leaf ⟨3,3⟩ ⟨108,-40⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-8⟩ 4))) (.leaf ⟨2,7⟩ ⟨144,-36⟩ ⟨0,-1⟩ 3)))
private theorem c_80 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-737280) (638976) (16384) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-753664) (638976) (32768) (16384) t_81 = true := combine_splitX3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitY3 t_78 t_81
private theorem c_82 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-753664) (622592) (32768) (32768) t_82 = true := combine_splitY3 (by decide) c_78 c_81
private def t_83 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨1,2⟩ ⟨154,22⟩ ⟨0,-3⟩ 3) (.leaf ⟨1,3⟩ ⟨156,0⟩ ⟨0,-1⟩ 3))) (.leaf ⟨5,7⟩ ⟨172,-60⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨5,41⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨0,-1⟩ 3)))
private theorem c_83 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-688128) (622592) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-720896) (622592) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitY3 t_75 t_84
private theorem c_85 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-720896) (589824) (65536) (65536) t_85 = true := combine_splitY3 (by decide) c_75 c_84
private def t_86 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,11⟩ ⟨176,38⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨160,16⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,20⟩ ⟨-1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,36⟩ ⟨-1,-1⟩ 3)))
private theorem c_86 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-720896) (557056) (65536) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,4⟩ ⟨196,72⟩ ⟨1,-1⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨154,60⟩ ⟨1,-4⟩ 4) (.leaf ⟨-1,4⟩ ⟨150,72⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,4⟩ ⟨176,30⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,2⟩ ⟨218,90⟩ ⟨1,-2⟩ 3))) (.leaf ⟨-1,6⟩ ⟨198,72⟩ ⟨1,-1⟩ 8))
private theorem c_87 : checkTwoVarTree true (409600) (901120) (16384) (16384) (-753664) (622592) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨218,54⟩ ⟨0,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨164,32⟩ ⟨0,-1⟩ 2)) (.splitX3 (.leaf ⟨1,7⟩ ⟨128,-28⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨124,16⟩ ⟨0,-1⟩ 3))) (.leaf ⟨1,6⟩ ⟨172,-22⟩ ⟨0,-1⟩ 4))
private theorem c_88 : checkTwoVarTree true (442368) (901120) (16384) (16384) (-753664) (622592) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-753664) (622592) (32768) (32768) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 7) (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨0,-1⟩ 3))
private theorem c_90 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-688128) (622592) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX3 t_89 t_90
private theorem c_91 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-720896) (622592) (65536) (32768) t_91 = true := combine_splitX3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitY3 t_86 t_91
private theorem c_92 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-720896) (589824) (65536) (65536) t_92 = true := combine_splitY3 (by decide) c_86 c_91
private def t_93 : TwoVarTree := .splitY2 t_85 t_92
private theorem c_93 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-720896) (589824) (65536) (65536) t_93 = true := combine_splitY2 (by decide) c_85 c_92
private def t_94 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,14⟩ ⟨218,70⟩ ⟨1,0⟩ 4) (.leaf ⟨4,12⟩ ⟨71,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4))
private theorem c_94 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-720896) (557056) (65536) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨8,39⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,1⟩ ⟨212,8⟩ ⟨0,-3⟩ 4)) (.leaf ⟨1,2⟩ ⟨150,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,13⟩ ⟨218,90⟩ ⟨3,-2⟩ 2) (.splitY3 (.leaf ⟨1,1⟩ ⟨184,16⟩ ⟨0,-5⟩ 4) (.splitX3 .skip (.leaf ⟨3,2⟩ ⟨114,-52⟩ ⟨0,-1⟩ 2)))) (.leaf ⟨3,13⟩ ⟨126,-42⟩ ⟨0,-1⟩ 4)) (.leaf ⟨5,6⟩ ⟨152,-72⟩ ⟨0,-1⟩ 3)))
private theorem c_95 : checkTwoVarTree true (475136) (860160) (16384) (8192) (-753664) (622592) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY3 (.leaf ⟨1,1⟩ ⟨122,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨5,6⟩ ⟨144,-76⟩ ⟨0,-1⟩ 7))
private theorem c_96 : checkTwoVarTree true (475136) (876544) (16384) (8192) (-753664) (622592) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-753664) (622592) (32768) (32768) t_97 = true := combine_splitY2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitY2 (.leaf ⟨4,9⟩ ⟨154,-2⟩ ⟨1,-1⟩ 2) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨108,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨158,32⟩ ⟨0,-1⟩ 2))))
private theorem c_98 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-753664) (622592) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-753664) (622592) (32768) (32768) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨204,84⟩ ⟨0,-1⟩ 4))
private theorem c_100 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-688128) (622592) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-720896) (622592) (65536) (32768) t_101 = true := combine_splitX3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitY3 t_94 t_101
private theorem c_102 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-720896) (589824) (65536) (65536) t_102 = true := combine_splitY3 (by decide) c_94 c_101
private def t_103 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,50⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,88⟩ ⟨0,-1⟩ 3)) (.leaf ⟨-1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_103 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-720896) (557056) (65536) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨156,16⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨212,56⟩ ⟨0,-5⟩ 5) (.leaf ⟨0,1⟩ ⟨218,18⟩ ⟨-1,-5⟩ 4)) (.leaf ⟨1,1⟩ ⟨160,32⟩ ⟨0,-1⟩ 2))) (.leaf ⟨1,2⟩ ⟨154,4⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,2⟩ ⟨218,-32⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨186,8⟩ ⟨-1,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨212,40⟩ ⟨-1,-1⟩ 3)))
private theorem c_104 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-720896) (622592) (65536) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY3 t_103 t_104
private theorem c_105 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-720896) (589824) (65536) (65536) t_105 = true := combine_splitY3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitY2 t_102 t_105
private theorem c_106 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-720896) (589824) (65536) (65536) t_106 = true := combine_splitY2 (by decide) c_102 c_105
private def t_107 : TwoVarTree := .splitX2 t_93 t_106
private theorem c_107 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-720896) (589824) (65536) (65536) t_107 = true := combine_splitX2 (by decide) c_93 c_106
private def t_108 : TwoVarTree := .splitY2 t_70 t_107
private theorem c_108 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-720896) (589824) (65536) (65536) t_108 = true := combine_splitY2 (by decide) c_70 c_107

def s3_tree_250 : TwoVarTree := t_108
theorem s3_cert_250 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-720896) (589824) (65536) (65536) s3_tree_250 = true := c_108

end DualSmale
