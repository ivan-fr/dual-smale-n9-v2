import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨9,14⟩ ⟨216,24⟩ ⟨0,-3⟩ 3)))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨23,48⟩ ⟨218,4⟩ ⟨4,-7⟩ 3))) (.splitY2 (.leaf ⟨9,32⟩ ⟨214,34⟩ ⟨2,-3⟩ 3) (.splitX2 (.leaf ⟨8,22⟩ ⟨216,14⟩ ⟨-1,-4⟩ 4) (.leaf ⟨7,18⟩ ⟨184,32⟩ ⟨0,-3⟩ 2)))))) .skip)
private theorem c_0 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-491520) (819200) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨12,25⟩ ⟨192,24⟩ ⟨0,-3⟩ 5))) (.splitX3 (.splitX2 .skip (.leaf ⟨14,30⟩ ⟨212,34⟩ ⟨1,-5⟩ 2)) (.leaf ⟨17,29⟩ ⟨214,20⟩ ⟨1,-4⟩ 2))) (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨15,23⟩ ⟨202,10⟩ ⟨0,-3⟩ 3)) (.leaf ⟨11,16⟩ ⟨128,8⟩ ⟨0,-2⟩ 2)) (.splitX3 (.leaf ⟨16,30⟩ ⟨214,20⟩ ⟨1,-4⟩ 2) (.leaf ⟨9,12⟩ ⟨144,6⟩ ⟨0,-1⟩ 3))))
private theorem c_1 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-491520) (802816) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨13,23⟩ ⟨212,12⟩ ⟨1,-3⟩ 4) (.leaf ⟨13,20⟩ ⟨218,10⟩ ⟨1,-3⟩ 3)) (.leaf ⟨15,16⟩ ⟨116,-36⟩ ⟨0,-2⟩ 4))
private theorem c_2 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-491520) (802816) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-491520) (802816) (32768) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨13,23⟩ ⟨218,14⟩ ⟨1,-5⟩ 3) (.splitX2 (.leaf ⟨4,13⟩ ⟨176,32⟩ ⟨0,-2⟩ 5) (.leaf ⟨5,10⟩ ⟨148,28⟩ ⟨0,-2⟩ 2))))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨10,14⟩ ⟨109,-7⟩ ⟨0,-3⟩ 3))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨8,16⟩ ⟨212,32⟩ ⟨1,-2⟩ 3)) (.leaf ⟨11,17⟩ ⟨218,20⟩ ⟨1,-2⟩ 4)) (.splitY2 (.leaf ⟨11,20⟩ ⟨158,-18⟩ ⟨0,-2⟩ 2) (.leaf ⟨5,10⟩ ⟨148,40⟩ ⟨0,-2⟩ 3)))))
private theorem c_4 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-491520) (835584) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-491520) (819200) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-491520) (819200) (32768) (32768) t_6 = true := combine_splitX2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨6,13⟩ ⟨148,4⟩ ⟨0,-3⟩ 3) (.leaf ⟨10,17⟩ ⟨216,-22⟩ ⟨0,-3⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨5,18⟩ ⟨218,10⟩ ⟨0,-4⟩ 3) (.leaf ⟨7,11⟩ ⟨212,16⟩ ⟨1,-2⟩ 3)) (.leaf ⟨5,10⟩ ⟨154,32⟩ ⟨1,-2⟩ 2))) (.splitY2 (.splitX3 (.leaf ⟨10,13⟩ ⟨212,-6⟩ ⟨0,-3⟩ 6) (.leaf ⟨7,18⟩ ⟨200,24⟩ ⟨0,-3⟩ 2)) (.leaf ⟨5,15⟩ ⟨212,48⟩ ⟨0,-3⟩ 6)))
private theorem c_7 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-491520) (802816) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨4,17⟩ ⟨218,40⟩ ⟨2,-2⟩ 3) (.leaf ⟨7,13⟩ ⟨212,-2⟩ ⟨0,-3⟩ 2)) (.leaf ⟨5,11⟩ ⟨218,4⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨8,13⟩ ⟨214,2⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨184,48⟩ ⟨0,-1⟩ 4)))
private theorem c_8 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-491520) (802816) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-491520) (802816) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨7,11⟩ ⟨212,0⟩ ⟨0,-3⟩ 4)) .skip)) (.splitX2 (.splitY2 .skip (.leaf ⟨4,12⟩ ⟨218,34⟩ ⟨2,-3⟩ 3)) (.splitY2 (.leaf ⟨6,9⟩ ⟨212,8⟩ ⟨0,-3⟩ 4) (.leaf ⟨4,9⟩ ⟨214,32⟩ ⟨0,-3⟩ 2))))
private theorem c_10 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-507904) (835584) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨2,17⟩ ⟨216,70⟩ ⟨1,-3⟩ 3)) (.leaf ⟨2,15⟩ ⟨218,84⟩ ⟨1,-3⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨5,10⟩ ⟨212,28⟩ ⟨1,-3⟩ 4) (.leaf ⟨3,8⟩ ⟨212,36⟩ ⟨1,-2⟩ 4)) (.leaf ⟨6,11⟩ ⟨212,4⟩ ⟨0,-3⟩ 3)))
private theorem c_11 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-475136) (835584) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-491520) (835584) (32768) (16384) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY3 t_9 t_12
private theorem c_13 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-491520) (819200) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨11,20⟩ ⟨218,18⟩ ⟨1,-3⟩ 2) (.splitX3 (.leaf ⟨3,6⟩ ⟨78,6⟩ ⟨0,-2⟩ 3) (.leaf ⟨11,19⟩ ⟨218,4⟩ ⟨1,-4⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨0,-1⟩ 4) (.leaf ⟨5,10⟩ ⟨154,24⟩ ⟨1,-2⟩ 3))) (.splitY2 (.leaf ⟨9,17⟩ ⟨218,38⟩ ⟨1,-3⟩ 3) (.splitY3 (.leaf ⟨3,9⟩ ⟨136,48⟩ ⟨0,-1⟩ 2) (.leaf ⟨3,5⟩ ⟨200,32⟩ ⟨0,-1⟩ 5))))
private theorem c_14 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-491520) (819200) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨6,13⟩ ⟨218,16⟩ ⟨1,-2⟩ 2) (.leaf ⟨7,5⟩ ⟨200,-48⟩ ⟨0,-1⟩ 3)) (.leaf ⟨8,7⟩ ⟨212,-28⟩ ⟨0,-1⟩ 3))
private theorem c_15 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-491520) (819200) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-491520) (819200) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX2 t_13 t_16
private theorem c_17 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-491520) (819200) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .splitY2 t_6 t_17
private theorem c_18 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-491520) (819200) (32768) (32768) t_18 = true := combine_splitY2 (by decide) c_6 c_17
private def t_19 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨59,-168⟩ ⟨-11,-11⟩ 4))) (.splitY2 (.splitX3 .skip (.leaf ⟨33,77⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨7,20⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.leaf ⟨20,55⟩ ⟨128,0⟩ ⟨0,0⟩ 8)))) .skip)
private theorem c_19 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-425984) (819200) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨108,0⟩ ⟨75,-193⟩ ⟨-11,-11⟩ 3)) (.leaf ⟨112,8⟩ ⟨58,-137⟩ ⟨-11,-11⟩ 4)) (.splitX3 (.leaf ⟨5,27⟩ ⟨214,44⟩ ⟨1,-3⟩ 4) (.leaf ⟨7,16⟩ ⟨168,32⟩ ⟨1,-2⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨13,20⟩ ⟨208,0⟩ ⟨1,-2⟩ 3) (.leaf ⟨9,10⟩ ⟨136,-16⟩ ⟨0,-1⟩ 5)) (.leaf ⟨9,17⟩ ⟨150,14⟩ ⟨1,-2⟩ 2)))
private theorem c_20 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-425984) (802816) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨7,15⟩ ⟨216,18⟩ ⟨1,-2⟩ 3)))) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨8,18⟩ ⟨216,4⟩ ⟨1,-3⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨9,17⟩ ⟨202,2⟩ ⟨0,-2⟩ 4)) (.leaf ⟨7,18⟩ ⟨204,40⟩ ⟨1,-3⟩ 2))))
private theorem c_21 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-425984) (835584) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-425984) (819200) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-425984) (819200) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨57,-115⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨12,19⟩ ⟨204,10⟩ ⟨0,-2⟩ 5)))) (.splitY3 (.leaf ⟨10,11⟩ ⟨122,-16⟩ ⟨0,-1⟩ 5) (.splitX3 (.leaf ⟨7,16⟩ ⟨140,20⟩ ⟨0,-3⟩ 6) (.leaf ⟨17,25⟩ ⟨142,-24⟩ ⟨0,-4⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨9,10⟩ ⟨92,0⟩ ⟨0,-1⟩ 2) (.leaf ⟨13,18⟩ ⟨200,24⟩ ⟨1,-2⟩ 3)) (.leaf ⟨13,21⟩ ⟨150,-10⟩ ⟨0,-2⟩ 3)))
private theorem c_24 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-425984) (819200) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨9,10⟩ ⟨140,0⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨4,9⟩ ⟨102,28⟩ ⟨0,-2⟩ 5) (.splitX2 (.leaf ⟨8,18⟩ ⟨184,32⟩ ⟨0,-3⟩ 2) (.leaf ⟨8,11⟩ ⟨160,0⟩ ⟨0,-1⟩ 2)))) (.splitY3 (.leaf ⟨9,10⟩ ⟨144,-8⟩ ⟨0,-1⟩ 2) (.leaf ⟨6,17⟩ ⟨192,22⟩ ⟨0,-2⟩ 4))) (.leaf ⟨11,20⟩ ⟨212,36⟩ ⟨1,-2⟩ 5))
private theorem c_25 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-425984) (819200) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-425984) (819200) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_23 t_26
private theorem c_27 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-425984) (819200) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨6,16⟩ ⟨184,32⟩ ⟨0,-3⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨9,25⟩ ⟨218,-2⟩ ⟨1,-3⟩ 2)) (.leaf ⟨12,23⟩ ⟨218,2⟩ ⟨2,-5⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨4,6⟩ ⟨112,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨8,11⟩ ⟨184,-24⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨7,14⟩ ⟨218,-12⟩ ⟨0,-4⟩ 3) (.leaf ⟨4,16⟩ ⟨218,32⟩ ⟨1,-3⟩ 3))))
private theorem c_28 : checkTwoVarTree true (540672) (737280) (16384) (16384) (-425984) (819200) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,11⟩ ⟨184,-12⟩ ⟨0,-1⟩ 4) (.leaf ⟨6,9⟩ ⟨154,-10⟩ ⟨0,-2⟩ 4)) (.splitY3 (.leaf ⟨8,11⟩ ⟨200,-8⟩ ⟨0,-1⟩ 3) (.leaf ⟨7,11⟩ ⟨218,30⟩ ⟨1,-2⟩ 3)))
private theorem c_29 : checkTwoVarTree true (573440) (737280) (16384) (16384) (-425984) (819200) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-425984) (819200) (32768) (32768) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨6,15⟩ ⟨218,10⟩ ⟨1,-3⟩ 5) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-64⟩ ⟨0,-1⟩ 3) (.leaf ⟨5,8⟩ ⟨210,24⟩ ⟨1,-2⟩ 3))) (.splitY2 (.leaf ⟨4,9⟩ ⟨154,20⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-64⟩ ⟨0,-1⟩ 3)))
private theorem c_31 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-425984) (819200) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-425984) (819200) (32768) (32768) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨11,15⟩ ⟨218,-6⟩ ⟨1,-2⟩ 4) (.leaf ⟨7,10⟩ ⟨176,16⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-40⟩ ⟨0,-1⟩ 3) (.leaf ⟨3,7⟩ ⟨176,48⟩ ⟨0,0⟩ 3)))
private theorem c_33 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-425984) (819200) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-425984) (819200) (32768) (32768) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_27 t_34
private theorem c_35 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-425984) (819200) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_27 c_34
private def t_36 : TwoVarTree := .splitX3 t_18 t_35
private theorem c_36 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-458752) (819200) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_18 c_35
private def t_37 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨11,17⟩ ⟨218,20⟩ ⟨1,-6⟩ 6))))) .skip))
private theorem c_37 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-491520) (884736) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨7,13⟩ ⟨218,20⟩ ⟨2,-4⟩ 2) .skip) (.leaf ⟨3,9⟩ ⟨218,66⟩ ⟨0,-4⟩ 3))))) .skip)
private theorem c_38 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-491520) (884736) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨9,14⟩ ⟨218,14⟩ ⟨1,-5⟩ 2)) (.leaf ⟨3,10⟩ ⟨216,64⟩ ⟨1,-2⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨5,12⟩ ⟨214,30⟩ ⟨1,-3⟩ 3)) (.leaf ⟨4,11⟩ ⟨214,64⟩ ⟨1,-2⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨4,9⟩ ⟨210,36⟩ ⟨1,-3⟩ 4) (.leaf ⟨3,9⟩ ⟨214,48⟩ ⟨0,-3⟩ 3)) (.leaf ⟨3,5⟩ ⟨154,24⟩ ⟨0,-2⟩ 3)))
private theorem c_39 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-491520) (868352) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,6⟩ ⟨216,6⟩ ⟨1,-2⟩ 2)))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨5,9⟩ ⟨214,14⟩ ⟨-1,-3⟩ 4)) .skip)) (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨2,5⟩ ⟨214,40⟩ ⟨1,-2⟩ 2)) .skip) (.leaf ⟨3,5⟩ ⟨154,12⟩ ⟨0,-2⟩ 3))))
private theorem c_40 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-491520) (901120) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-491520) (884736) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX2 t_38 t_41
private theorem c_42 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-491520) (884736) (32768) (32768) t_42 = true := combine_splitX2 (by decide) c_38 c_41
private def t_43 : TwoVarTree := .splitY2 t_37 t_42
private theorem c_43 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-491520) (884736) (32768) (32768) t_43 = true := combine_splitY2 (by decide) c_37 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-425984) (884736) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨5,14⟩ ⟨212,56⟩ ⟨1,-2⟩ 5)) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨3,7⟩ ⟨107,18⟩ ⟨0,-1⟩ 3)) (.leaf ⟨5,16⟩ ⟨216,50⟩ ⟨0,-3⟩ 3))))
private theorem c_45 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-442368) (868352) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨7,13⟩ ⟨148,38⟩ ⟨1,-2⟩ 2)) (.splitX2 (.leaf ⟨10,16⟩ ⟨214,4⟩ ⟨-1,-3⟩ 6) (.leaf ⟨21,33⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨9,13⟩ ⟨208,12⟩ ⟨0,-3⟩ 3)) (.leaf ⟨5,14⟩ ⟨214,42⟩ ⟨0,-3⟩ 6)) (.leaf ⟨11,12⟩ ⟨212,-8⟩ ⟨1,-2⟩ 3)))
private theorem c_46 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-409600) (868352) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-425984) (868352) (32768) (16384) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨5,10⟩ ⟨154,28⟩ ⟨1,-2⟩ 2)) .skip))))
private theorem c_48 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-425984) (901120) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-425984) (884736) (32768) (32768) t_49 = true := combine_splitY3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitX2 t_44 t_49
private theorem c_50 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-425984) (884736) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_44 c_49
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨5,9⟩ ⟨214,28⟩ ⟨1,-2⟩ 5)) .skip)) (.splitX2 (.splitY2 .skip (.leaf ⟨3,8⟩ ⟨212,44⟩ ⟨1,-3⟩ 4)) (.splitY2 (.leaf ⟨8,13⟩ ⟨218,-2⟩ ⟨2,-4⟩ 3) (.leaf ⟨3,6⟩ ⟨214,24⟩ ⟨0,-2⟩ 3))))
private theorem c_51 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-442368) (868352) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨3,10⟩ ⟨204,84⟩ ⟨1,-2⟩ 4)) (.splitX2 (.leaf ⟨5,10⟩ ⟨154,10⟩ ⟨1,-3⟩ 2) (.leaf ⟨7,11⟩ ⟨214,8⟩ ⟨1,-3⟩ 2)))) (.splitX2 (.splitY2 (.leaf ⟨9,13⟩ ⟨218,14⟩ ⟨3,-5⟩ 4) (.leaf ⟨3,6⟩ ⟨154,8⟩ ⟨1,-2⟩ 3)) (.leaf ⟨5,8⟩ ⟨212,0⟩ ⟨1,-2⟩ 4)))
private theorem c_52 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-409600) (868352) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-425984) (868352) (32768) (16384) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨3,4⟩ ⟨158,6⟩ ⟨0,-2⟩ 3)) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨4,7⟩ ⟨216,12⟩ ⟨1,-2⟩ 3)) (.leaf ⟨2,6⟩ ⟨154,32⟩ ⟨1,-3⟩ 2)))))
private theorem c_54 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-425984) (901120) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-425984) (884736) (32768) (32768) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.leaf ⟨7,14⟩ ⟨218,12⟩ ⟨1,-3⟩ 4) (.leaf ⟨5,11⟩ ⟨212,56⟩ ⟨1,-3⟩ 2)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨7,16⟩ ⟨218,6⟩ ⟨2,-5⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨6,9⟩ ⟨158,-14⟩ ⟨0,-2⟩ 2) (.splitX3 (.leaf ⟨5,8⟩ ⟨212,16⟩ ⟨0,-3⟩ 3) (.leaf ⟨3,7⟩ ⟨174,32⟩ ⟨0,-2⟩ 3))) (.leaf ⟨3,11⟩ ⟨214,66⟩ ⟨0,-3⟩ 4)))
private theorem c_56 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-425984) (884736) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨148,-32⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨3,6⟩ ⟨154,18⟩ ⟨1,-2⟩ 2) (.leaf ⟨4,8⟩ ⟨214,24⟩ ⟨1,-2⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨160,-32⟩ ⟨0,-1⟩ 4) (.leaf ⟨3,6⟩ ⟨214,28⟩ ⟨1,-2⟩ 3))) (.leaf ⟨2,10⟩ ⟨212,84⟩ ⟨1,-2⟩ 4))
private theorem c_57 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-425984) (884736) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-425984) (884736) (32768) (32768) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX2 t_55 t_58
private theorem c_59 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-425984) (884736) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_55 c_58
private def t_60 : TwoVarTree := .splitY2 t_50 t_59
private theorem c_60 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-425984) (884736) (32768) (32768) t_60 = true := combine_splitY2 (by decide) c_50 c_59
private def t_61 : TwoVarTree := .splitX3 t_43 t_60
private theorem c_61 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-458752) (884736) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_43 c_60
private def t_62 : TwoVarTree := .splitY3 t_36 t_61
private theorem c_62 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-458752) (851968) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_36 c_61
private def t_63 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨10,14⟩ ⟨144,0⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨17,31⟩ ⟨218,28⟩ ⟨2,-5⟩ 4) (.leaf ⟨18,21⟩ ⟨166,-14⟩ ⟨0,-4⟩ 2))) (.splitY3 (.leaf ⟨10,19⟩ ⟨216,36⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨8,8⟩ ⟨59,-12⟩ ⟨0,-2⟩ 4) (.leaf ⟨4,8⟩ ⟨112,36⟩ ⟨0,-1⟩ 6)))) (.splitY2 (.leaf ⟨12,11⟩ ⟨200,-20⟩ ⟨0,-1⟩ 8) (.leaf ⟨10,17⟩ ⟨154,-6⟩ ⟨0,-2⟩ 2)))
private theorem c_63 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-491520) (819200) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX2 (.leaf ⟨14,15⟩ ⟨184,-16⟩ ⟨0,-1⟩ 6) (.leaf ⟨8,9⟩ ⟨120,0⟩ ⟨0,0⟩ 5))
private theorem c_64 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-425984) (819200) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-458752) (819200) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨10,14⟩ ⟨200,12⟩ ⟨0,-1⟩ 2) (.leaf ⟨13,15⟩ ⟨218,-8⟩ ⟨0,-3⟩ 2)) (.leaf ⟨4,6⟩ ⟨77,2⟩ ⟨0,-1⟩ 2)) (.leaf ⟨7,14⟩ ⟨200,48⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨10,14⟩ ⟨176,10⟩ ⟨0,-1⟩ 2) (.leaf ⟨11,10⟩ ⟨168,-8⟩ ⟨0,0⟩ 2)))
private theorem c_66 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-458752) (819200) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-458752) (819200) (65536) (32768) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨9,12⟩ ⟨218,10⟩ ⟨1,-2⟩ 2)))) (.splitY2 (.splitX3 (.leaf ⟨11,18⟩ ⟨218,2⟩ ⟨1,-3⟩ 3) (.leaf ⟨12,17⟩ ⟨218,12⟩ ⟨1,-3⟩ 2)) (.splitX3 (.leaf ⟨11,12⟩ ⟨218,-14⟩ ⟨1,-3⟩ 2) (.leaf ⟨4,8⟩ ⟨176,40⟩ ⟨0,-1⟩ 5))))
private theorem c_68 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-491520) (868352) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨6,9⟩ ⟨154,8⟩ ⟨0,-3⟩ 3) (.leaf ⟨13,19⟩ ⟨218,6⟩ ⟨0,-6⟩ 3)) (.leaf ⟨10,13⟩ ⟨218,-8⟩ ⟨0,-4⟩ 4)) (.leaf ⟨7,10⟩ ⟨212,8⟩ ⟨0,-2⟩ 4))
private theorem c_69 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-491520) (868352) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-491520) (868352) (32768) (16384) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨7,9⟩ ⟨212,-28⟩ ⟨0,-3⟩ 2)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨6,12⟩ ⟨218,32⟩ ⟨-1,-6⟩ 2)))) (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨5,9⟩ ⟨212,32⟩ ⟨0,-3⟩ 3)) .skip) (.splitY2 (.leaf ⟨5,10⟩ ⟨212,6⟩ ⟨0,-2⟩ 3) (.leaf ⟨1,4⟩ ⟨196,64⟩ ⟨1,-3⟩ 4)))))
private theorem c_71 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-491520) (901120) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY3 t_70 t_71
private theorem c_72 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-491520) (884736) (32768) (32768) t_72 = true := combine_splitY3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨13,20⟩ ⟨158,-12⟩ ⟨0,-2⟩ 2) (.leaf ⟨5,10⟩ ⟨124,28⟩ ⟨0,-1⟩ 7)) (.leaf ⟨13,21⟩ ⟨218,18⟩ ⟨1,-4⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨6,14⟩ ⟨214,42⟩ ⟨1,-2⟩ 3))))
private theorem c_73 : checkTwoVarTree true (671744) (671744) (16384) (16384) (-425984) (884736) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,12⟩ ⟨176,60⟩ ⟨0,-1⟩ 6) (.splitX3 (.leaf ⟨5,16⟩ ⟨214,42⟩ ⟨1,-2⟩ 3) (.leaf ⟨3,7⟩ ⟨106,22⟩ ⟨0,-1⟩ 3))) (.splitY3 (.leaf ⟨8,9⟩ ⟨184,8⟩ ⟨0,-1⟩ 2) (.leaf ⟨5,12⟩ ⟨214,48⟩ ⟨1,-2⟩ 3)))
private theorem c_74 : checkTwoVarTree true (704512) (671744) (16384) (16384) (-425984) (884736) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-425984) (884736) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨11,14⟩ ⟨158,2⟩ ⟨0,-2⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨4,10⟩ ⟨212,36⟩ ⟨-1,-3⟩ 6)) (.leaf ⟨6,10⟩ ⟨214,28⟩ ⟨-1,-3⟩ 4))) (.splitY3 (.leaf ⟨3,5⟩ ⟨148,32⟩ ⟨0,-1⟩ 2) (.leaf ⟨3,4⟩ ⟨77,-7⟩ ⟨0,-1⟩ 3))) (.splitY2 (.leaf ⟨7,9⟩ ⟨212,4⟩ ⟨0,-2⟩ 3) (.leaf ⟨1,4⟩ ⟨200,72⟩ ⟨0,-1⟩ 4)))
private theorem c_76 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-425984) (884736) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-425984) (884736) (32768) (32768) t_77 = true := combine_splitY2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitX3 t_72 t_77
private theorem c_78 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-458752) (884736) (65536) (32768) t_78 = true := combine_splitX3 (by decide) c_72 c_77
private def t_79 : TwoVarTree := .splitY3 t_67 t_78
private theorem c_79 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-458752) (851968) (65536) (65536) t_79 = true := combine_splitY3 (by decide) c_67 c_78
private def t_80 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨7,10⟩ ⟨144,4⟩ ⟨0,0⟩ 6) (.leaf ⟨5,6⟩ ⟨144,32⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,10⟩ ⟨136,0⟩ ⟨0,0⟩ 3))
private theorem c_80 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-458752) (819200) (65536) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,9⟩ ⟨200,-16⟩ ⟨0,-1⟩ 3) (.splitX3 .skip (.leaf ⟨7,9⟩ ⟨188,-16⟩ ⟨0,-3⟩ 3))) (.leaf ⟨3,5⟩ ⟨132,-10⟩ ⟨0,-1⟩ 8)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨0,-1⟩ 2) (.leaf ⟨1,3⟩ ⟨128,16⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨0,-1⟩ 5)))
private theorem c_81 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-491520) (884736) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨2,6⟩ ⟨192,64⟩ ⟨0,-1⟩ 8) (.leaf ⟨7,10⟩ ⟨152,-16⟩ ⟨0,0⟩ 6)) (.leaf ⟨5,6⟩ ⟨176,16⟩ ⟨0,0⟩ 3))
private theorem c_82 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-425984) (884736) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-458752) (884736) (65536) (32768) t_83 = true := combine_splitX3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY3 t_80 t_83
private theorem c_84 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-458752) (851968) (65536) (65536) t_84 = true := combine_splitY3 (by decide) c_80 c_83
private def t_85 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨5,15⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨11,10⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,8⟩ ⟨212,26⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,4⟩ ⟨200,56⟩ ⟨0,-1⟩ 3)) (.leaf ⟨5,7⟩ ⟨200,-10⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_85 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-458752) (851968) (65536) (65536) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-458752) (851968) (65536) (65536) t_86 = true := combine_splitY2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitX2 t_79 t_86
private theorem c_87 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-458752) (851968) (65536) (65536) t_87 = true := combine_splitX2 (by decide) c_79 c_86
private def t_88 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨6,11⟩ ⟨200,40⟩ ⟨0,-1⟩ 3) (.leaf ⟨4,7⟩ ⟨176,48⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨10,11⟩ ⟨200,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨11,11⟩ ⟨184,-8⟩ ⟨0,0⟩ 2)))
private theorem c_88 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-458752) (819200) (65536) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,10⟩ ⟨212,32⟩ ⟨0,-2⟩ 3) (.splitX3 .skip (.leaf ⟨1,11⟩ ⟨212,84⟩ ⟨1,-2⟩ 3))) (.leaf ⟨5,8⟩ ⟨218,16⟩ ⟨0,-3⟩ 5)) (.splitY2 (.leaf ⟨3,5⟩ ⟨154,4⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,4⟩ ⟨200,84⟩ ⟨0,-1⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨3,5⟩ ⟨148,24⟩ ⟨0,-1⟩ 5) (.leaf ⟨3,6⟩ ⟨200,48⟩ ⟨0,-1⟩ 3)) (.leaf ⟨7,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_89 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-458752) (884736) (65536) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY3 t_88 t_89
private theorem c_90 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-458752) (851968) (65536) (65536) t_90 = true := combine_splitY3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,48⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨6,5⟩ ⟨208,-8⟩ ⟨0,0⟩ 2))
private theorem c_91 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-458752) (819200) (65536) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,5⟩ ⟨214,48⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨148,56⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,13⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-56⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 2)) (.leaf ⟨4,5⟩ ⟨176,32⟩ ⟨0,0⟩ 3)))
private theorem c_92 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-458752) (884736) (65536) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-458752) (851968) (65536) (65536) t_93 = true := combine_splitY3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitY2 t_90 t_93
private theorem c_94 : checkTwoVarTree true (688128) (753664) (32768) (32768) (-458752) (851968) (65536) (65536) t_94 = true := combine_splitY2 (by decide) c_90 c_93
private def t_95 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,3⟩ ⟨176,-68⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,48⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨4,7⟩ ⟨176,48⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨6,3⟩ ⟨184,-64⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨4,5⟩ ⟨192,24⟩ ⟨0,0⟩ 5) (.leaf ⟨6,3⟩ ⟨184,-64⟩ ⟨0,0⟩ 2))))
private theorem c_95 : checkTwoVarTree true (753664) (753664) (32768) (32768) (-458752) (851968) (65536) (65536) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-458752) (851968) (65536) (65536) t_96 = true := combine_splitX2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitY2 t_87 t_96
private theorem c_97 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-458752) (851968) (65536) (65536) t_97 = true := combine_splitY2 (by decide) c_87 c_96
private def t_98 : TwoVarTree := .splitX2 t_62 t_97
private theorem c_98 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-458752) (851968) (65536) (65536) t_98 = true := combine_splitX2 (by decide) c_62 c_97

def s3_tree_302 : TwoVarTree := t_98
theorem s3_cert_302 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-458752) (851968) (65536) (65536) s3_tree_302 = true := c_98

end DualSmale
