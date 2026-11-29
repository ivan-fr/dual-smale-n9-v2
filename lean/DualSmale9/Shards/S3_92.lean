import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨212,-52⟩ ⟨0,0⟩ 7) (.splitX3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨3,-5⟩ 2))) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_0 : checkTwoVarTree true (-245760) (933888) (16384) (16384) (-753664) (557056) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨162,-2⟩ ⟨4,-8⟩ 4) (.leaf ⟨1,1⟩ ⟨140,0⟩ ⟨3,-6⟩ 4)) (.leaf ⟨1,1⟩ ⟨192,-64⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_1 : checkTwoVarTree true (-212992) (933888) (16384) (16384) (-753664) (557056) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-753664) (557056) (32768) (32768) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_3 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-688128) (557056) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-720896) (557056) (65536) (32768) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,18⟩ ⟨8,-8⟩ 2) (.splitY2 (.leaf ⟨1,1⟩ ⟨176,26⟩ ⟨7,-9⟩ 4) (.leaf ⟨1,1⟩ ⟨152,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨0,0⟩ ⟨60,-16⟩ ⟨1,-4⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_5 : checkTwoVarTree true (-245760) (925696) (16384) (8192) (-753664) (622592) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨114,-4⟩ ⟨9,-16⟩ 4) (.leaf ⟨1,1⟩ ⟨174,-16⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨192,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨190,-32⟩ ⟨3,-12⟩ 3)))
private theorem c_6 : checkTwoVarTree true (-245760) (942080) (16384) (8192) (-753664) (622592) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-245760) (933888) (16384) (16384) (-753664) (622592) (32768) (32768) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨184,-16⟩ ⟨4,-8⟩ 3)) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨124,0⟩ ⟨3,-5⟩ 5))))
private theorem c_8 : checkTwoVarTree true (-212992) (925696) (16384) (8192) (-753664) (622592) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨190,-4⟩ ⟨2,-4⟩ 4) (.leaf ⟨1,1⟩ ⟨214,0⟩ ⟨4,-8⟩ 5)) (.leaf ⟨1,2⟩ ⟨218,-4⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨192,0⟩ ⟨0,0⟩ 3) .skip)) .skip) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_9 : checkTwoVarTree true (-212992) (942080) (16384) (8192) (-753664) (622592) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-212992) (933888) (16384) (16384) (-753664) (622592) (32768) (32768) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_7 t_10
private theorem c_11 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-753664) (622592) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨204,52⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,54⟩ ⟨1,0⟩ 2)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨212,4⟩ ⟨1,-4⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨212,28⟩ ⟨3,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 3)))
private theorem c_12 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-688128) (622592) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-720896) (622592) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY3 t_4 t_13
private theorem c_14 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-720896) (589824) (65536) (65536) t_14 = true := combine_splitY3 (by decide) c_4 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨148,34⟩ ⟨3,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_15 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-720896) (557056) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨166,-16⟩ ⟨3,-9⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨214,-8⟩ ⟨2,-6⟩ 6)) (.leaf ⟨0,0⟩ ⟨47,-5⟩ ⟨1,-2⟩ 3))) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_16 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-753664) (622592) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨204,12⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨152,32⟩ ⟨3,-3⟩ 3))
private theorem c_17 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-688128) (622592) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-720896) (622592) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY3 t_15 t_18
private theorem c_19 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-720896) (589824) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_15 c_18
private def t_20 : TwoVarTree := .splitY2 t_14 t_19
private theorem c_20 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-720896) (589824) (65536) (65536) t_20 = true := combine_splitY2 (by decide) c_14 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨178,0⟩ ⟨1,-3⟩ 5) (.leaf ⟨1,2⟩ ⟨212,-12⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,36⟩ ⟨10,-13⟩ 4) (.leaf ⟨1,1⟩ ⟨174,-40⟩ ⟨0,-2⟩ 4))) (.splitY3 (.leaf ⟨1,1⟩ ⟨184,-52⟩ ⟨0,-4⟩ 5) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_21 : checkTwoVarTree true (-180224) (933888) (16384) (16384) (-753664) (557056) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨208,-80⟩ ⟨0,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨150,0⟩ ⟨1,-3⟩ 4)) (.leaf ⟨1,1⟩ ⟨192,-66⟩ ⟨0,-2⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,90⟩ ⟨13,-11⟩ 3) (.leaf ⟨1,0⟩ ⟨214,68⟩ ⟨11,-11⟩ 4)) (.leaf ⟨1,1⟩ ⟨176,-24⟩ ⟨1,-4⟩ 4)))
private theorem c_22 : checkTwoVarTree true (-147456) (925696) (16384) (8192) (-753664) (557056) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-90⟩ ⟨1,-8⟩ 3) (.leaf ⟨1,1⟩ ⟨184,0⟩ ⟨1,-4⟩ 4)) (.leaf ⟨1,1⟩ ⟨172,-78⟩ ⟨0,-4⟩ 3)))
private theorem c_23 : checkTwoVarTree true (-147456) (942080) (16384) (8192) (-753664) (557056) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-147456) (933888) (16384) (16384) (-753664) (557056) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-753664) (557056) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_26 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-688128) (557056) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-720896) (557056) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨146,-14⟩ ⟨2,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨146,-8⟩ ⟨2,-5⟩ 4))) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨218,26⟩ ⟨11,-16⟩ 2) (.leaf ⟨1,1⟩ ⟨184,0⟩ ⟨2,-4⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨148,2⟩ ⟨5,-9⟩ 5) (.leaf ⟨1,1⟩ ⟨166,0⟩ ⟨1,-4⟩ 3))) (.leaf ⟨1,1⟩ ⟨188,-48⟩ ⟨0,-2⟩ 4)))
private theorem c_28 : checkTwoVarTree true (-180224) (933888) (16384) (16384) (-753664) (606208) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨176,0⟩ ⟨1,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨160,0⟩ ⟨1,-5⟩ 5))) (.splitX3 (.leaf ⟨1,0⟩ ⟨200,64⟩ ⟨12,-11⟩ 6) (.leaf ⟨1,1⟩ ⟨200,-36⟩ ⟨1,-5⟩ 4)))
private theorem c_29 : checkTwoVarTree true (-147456) (933888) (16384) (16384) (-753664) (606208) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-753664) (606208) (32768) (16384) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨144,0⟩ ⟨2,-5⟩ 4)) .skip)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨174,-38⟩ ⟨2,-10⟩ 5) (.leaf ⟨1,1⟩ ⟨160,-16⟩ ⟨2,-6⟩ 4)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨160,-16⟩ ⟨1,-5⟩ 6) (.leaf ⟨1,1⟩ ⟨184,0⟩ ⟨1,-5⟩ 5)))))
private theorem c_31 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-753664) (638976) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-753664) (622592) (32768) (32768) t_32 = true := combine_splitY3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨184,-28⟩ ⟨0,-3⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨64,-1⟩ ⟨0,-1⟩ 5)))
private theorem c_33 : checkTwoVarTree true (-180224) (933888) (16384) (16384) (-688128) (622592) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨188,-34⟩ ⟨0,-4⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨176,-14⟩ ⟨1,-6⟩ 5) (.leaf ⟨0,0⟩ ⟨64,-7⟩ ⟨0,-1⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,-22⟩ ⟨0,-3⟩ 3) (.leaf ⟨1,1⟩ ⟨188,-44⟩ ⟨0,-4⟩ 4)))
private theorem c_34 : checkTwoVarTree true (-147456) (933888) (16384) (16384) (-688128) (622592) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-688128) (622592) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX3 t_32 t_35
private theorem c_36 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-720896) (622592) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_32 c_35
private def t_37 : TwoVarTree := .splitY3 t_27 t_36
private theorem c_37 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-720896) (589824) (65536) (65536) t_37 = true := combine_splitY3 (by decide) c_27 c_36
private def t_38 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,1⟩ ⟨184,-90⟩ ⟨0,-2⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_38 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-720896) (557056) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨158,-16⟩ ⟨2,-5⟩ 4))) (.leaf ⟨1,1⟩ ⟨176,-58⟩ ⟨0,-2⟩ 5))) (.splitY3 (.leaf ⟨1,1⟩ ⟨214,-76⟩ ⟨0,0⟩ 5) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_39 : checkTwoVarTree true (-180224) (966656) (16384) (16384) (-753664) (622592) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨164,-16⟩ ⟨1,-4⟩ 4) (.leaf ⟨1,1⟩ ⟨144,-16⟩ ⟨1,-4⟩ 4)) (.leaf ⟨1,1⟩ ⟨176,-84⟩ ⟨0,-4⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨168,0⟩ ⟨3,-5⟩ 4)) (.leaf ⟨1,0⟩ ⟨154,-6⟩ ⟨6,-9⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,-46⟩ ⟨0,-4⟩ 6)))
private theorem c_40 : checkTwoVarTree true (-147456) (958464) (16384) (8192) (-753664) (622592) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨196,-20⟩ ⟨4,-8⟩ 4) (.leaf ⟨1,1⟩ ⟨188,-16⟩ ⟨1,-5⟩ 4)) (.leaf ⟨1,1⟩ ⟨192,-90⟩ ⟨0,-2⟩ 4)))
private theorem c_41 : checkTwoVarTree true (-147456) (974848) (16384) (8192) (-753664) (622592) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-147456) (966656) (16384) (16384) (-753664) (622592) (32768) (32768) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-753664) (622592) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨148,58⟩ ⟨3,-3⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-2⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_44 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-688128) (622592) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-720896) (622592) (65536) (32768) t_45 = true := combine_splitX3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY3 t_38 t_45
private theorem c_46 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-720896) (589824) (65536) (65536) t_46 = true := combine_splitY3 (by decide) c_38 c_45
private def t_47 : TwoVarTree := .splitY2 t_37 t_46
private theorem c_47 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-720896) (589824) (65536) (65536) t_47 = true := combine_splitY2 (by decide) c_37 c_46
private def t_48 : TwoVarTree := .splitX2 t_20 t_47
private theorem c_48 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-720896) (589824) (65536) (65536) t_48 = true := combine_splitX2 (by decide) c_20 c_47
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,3⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨150,22⟩ ⟨3,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨3,-2⟩ 3)))
private theorem c_49 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-720896) (589824) (65536) (65536) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨148,12⟩ ⟨1,-1⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_50 : checkTwoVarTree true (-229376) (1032192) (32768) (16384) (-720896) (589824) (65536) (65536) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-229376) (1015808) (32768) (32768) (-720896) (589824) (65536) (65536) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-76⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨204,2⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨-3,-12⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨212,-90⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_52 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-720896) (589824) (65536) (65536) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-3,-12⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨214,44⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨212,62⟩ ⟨5,-6⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_53 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-720896) (589824) (65536) (65536) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-163840) (1015808) (32768) (32768) (-720896) (589824) (65536) (65536) t_54 = true := combine_splitY2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitX2 t_51 t_54
private theorem c_55 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-720896) (589824) (65536) (65536) t_55 = true := combine_splitX2 (by decide) c_51 c_54
private def t_56 : TwoVarTree := .splitY2 t_48 t_55
private theorem c_56 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-720896) (589824) (65536) (65536) t_56 = true := combine_splitY2 (by decide) c_48 c_55
private def t_57 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨158,0⟩ ⟨1,-3⟩ 5) (.leaf ⟨1,1⟩ ⟨144,0⟩ ⟨2,-4⟩ 4)) (.leaf ⟨1,1⟩ ⟨212,-50⟩ ⟨1,-5⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨176,24⟩ ⟨6,-10⟩ 4)) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨166,58⟩ ⟨7,-5⟩ 4))) (.leaf ⟨1,1⟩ ⟨218,20⟩ ⟨5,-9⟩ 4)))
private theorem c_57 : checkTwoVarTree true (-114688) (925696) (16384) (8192) (-753664) (557056) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨194,-16⟩ ⟨0,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨152,-86⟩ ⟨0,-4⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨182,0⟩ ⟨1,-4⟩ 4) (.leaf ⟨1,1⟩ ⟨164,0⟩ ⟨2,-5⟩ 4)) (.leaf ⟨1,2⟩ ⟨194,-24⟩ ⟨2,-6⟩ 6)))
private theorem c_58 : checkTwoVarTree true (-114688) (942080) (16384) (8192) (-753664) (557056) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-114688) (933888) (16384) (16384) (-753664) (557056) (32768) (32768) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨132,0⟩ ⟨2,-4⟩ 4) (.leaf ⟨1,1⟩ ⟨130,0⟩ ⟨2,-4⟩ 4)) (.leaf ⟨1,2⟩ ⟨214,0⟩ ⟨1,-3⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨194,90⟩ ⟨11,-11⟩ 3)) (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨154,12⟩ ⟨5,-6⟩ 2) .skip))) (.splitX2 (.leaf ⟨1,2⟩ ⟨184,18⟩ ⟨4,-6⟩ 4) (.leaf ⟨1,0⟩ ⟨208,-76⟩ ⟨-1,-8⟩ 3))))
private theorem c_60 : checkTwoVarTree true (-81920) (925696) (16384) (8192) (-753664) (557056) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY3 (.leaf ⟨1,2⟩ ⟨218,40⟩ ⟨5,-7⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨152,0⟩ ⟨2,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨202,40⟩ ⟨4,-5⟩ 4)) (.leaf ⟨1,2⟩ ⟨158,-16⟩ ⟨1,-3⟩ 7)))
private theorem c_61 : checkTwoVarTree true (-81920) (942080) (16384) (8192) (-753664) (557056) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-81920) (933888) (16384) (16384) (-753664) (557056) (32768) (32768) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX2 t_59 t_62
private theorem c_63 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-753664) (557056) (32768) (32768) t_63 = true := combine_splitX2 (by decide) c_59 c_62
private def t_64 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_64 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-688128) (557056) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-720896) (557056) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨218,34⟩ ⟨7,-10⟩ 3) (.leaf ⟨1,1⟩ ⟨176,-90⟩ ⟨0,-2⟩ 3))) (.leaf ⟨1,1⟩ ⟨162,-76⟩ ⟨0,-2⟩ 6)) (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨218,-26⟩ ⟨1,-3⟩ 5) (.leaf ⟨1,1⟩ ⟨218,54⟩ ⟨6,-7⟩ 3)) (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_66 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-753664) (557056) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨25,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨218,-70⟩ ⟨1,-3⟩ 3))
private theorem c_67 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-688128) (557056) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-720896) (557056) (65536) (32768) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY2 t_65 t_68
private theorem c_69 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-720896) (557056) (65536) (32768) t_69 = true := combine_splitY2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨142,4⟩ ⟨3,-5⟩ 4) (.splitX2 (.leaf ⟨1,2⟩ ⟨208,-8⟩ ⟨1,-3⟩ 3) (.leaf ⟨2,5⟩ ⟨128,0⟩ ⟨0,0⟩ 6))) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨162,0⟩ ⟨1,-3⟩ 6))) (.splitY3 (.leaf ⟨1,2⟩ ⟨214,48⟩ ⟨4,-4⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨156,0⟩ ⟨3,-7⟩ 5) (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨2,-3⟩ 4)) (.leaf ⟨1,2⟩ ⟨194,-16⟩ ⟨1,-3⟩ 5))))
private theorem c_70 : checkTwoVarTree true (-49152) (933888) (16384) (16384) (-753664) (557056) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨124,0⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,2⟩ ⟨164,16⟩ ⟨1,-3⟩ 4)) (.leaf ⟨1,1⟩ ⟨188,58⟩ ⟨4,-5⟩ 4)) (.leaf ⟨1,1⟩ ⟨202,62⟩ ⟨3,-3⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨182,30⟩ ⟨4,-5⟩ 3) (.leaf ⟨1,1⟩ ⟨136,-22⟩ ⟨1,-4⟩ 4))))
private theorem c_71 : checkTwoVarTree true (-16384) (925696) (16384) (8192) (-753664) (557056) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.leaf ⟨1,1⟩ ⟨214,62⟩ ⟨3,-3⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨144,0⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨188,46⟩ ⟨5,-5⟩ 4)) (.leaf ⟨1,1⟩ ⟨190,84⟩ ⟨5,-3⟩ 2)))
private theorem c_72 : checkTwoVarTree true (-16384) (942080) (16384) (8192) (-753664) (557056) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-16384) (933888) (16384) (16384) (-753664) (557056) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX2 t_70 t_73
private theorem c_74 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-753664) (557056) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨36,-16⟩ ⟨0,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,5⟩ ⟨184,-8⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨188,-54⟩ ⟨0,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-3⟩ 4)))
private theorem c_75 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-688128) (557056) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-720896) (557056) (65536) (32768) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨214,52⟩ ⟨4,-4⟩ 5) (.leaf ⟨1,1⟩ ⟨218,-22⟩ ⟨0,-3⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨206,62⟩ ⟨3,-3⟩ 5) (.leaf ⟨1,1⟩ ⟨202,-62⟩ ⟨-1,-1⟩ 5))) (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-84⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-84⟩ ⟨0,-1⟩ 3)))
private theorem c_77 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-720896) (557056) (65536) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-720896) (557056) (65536) (32768) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX2 t_69 t_78
private theorem c_79 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-720896) (557056) (65536) (32768) t_79 = true := combine_splitX2 (by decide) c_69 c_78
private def t_80 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨124,0⟩ ⟨3,-5⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨214,24⟩ ⟨8,-12⟩ 3)))) .skip) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨154,0⟩ ⟨5,-10⟩ 7) (.leaf ⟨1,1⟩ ⟨136,-16⟩ ⟨1,-3⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨204,56⟩ ⟨8,-11⟩ 4) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨174,16⟩ ⟨4,-7⟩ 3))) (.leaf ⟨1,0⟩ ⟨218,-70⟩ ⟨1,-8⟩ 4))))
private theorem c_80 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-753664) (606208) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨150,-16⟩ ⟨3,-6⟩ 5) (.leaf ⟨1,1⟩ ⟨164,-14⟩ ⟨3,-6⟩ 5)) (.leaf ⟨1,1⟩ ⟨218,-34⟩ ⟨2,-5⟩ 3)) (.splitX3 (.leaf ⟨1,1⟩ ⟨218,20⟩ ⟨7,-10⟩ 3) (.leaf ⟨1,1⟩ ⟨208,-84⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨1,1⟩ ⟨192,48⟩ ⟨4,-4⟩ 5) (.leaf ⟨1,2⟩ ⟨204,-16⟩ ⟨1,-3⟩ 5)) (.leaf ⟨1,1⟩ ⟨154,-4⟩ ⟨3,-5⟩ 3)))
private theorem c_81 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-753664) (606208) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-753664) (606208) (32768) (16384) t_82 = true := combine_splitY2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨178,18⟩ ⟨4,-7⟩ 4) (.leaf ⟨1,0⟩ ⟨154,-6⟩ ⟨5,-10⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨212,44⟩ ⟨8,-12⟩ 5) (.leaf ⟨1,1⟩ ⟨154,24⟩ ⟨6,-9⟩ 4)))))
private theorem c_83 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-753664) (638976) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨132,-16⟩ ⟨2,-4⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨150,0⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,1⟩ ⟨186,-16⟩ ⟨3,-7⟩ 5)) (.leaf ⟨1,2⟩ ⟨160,-18⟩ ⟨0,0⟩ 7))) (.splitY2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨148,-24⟩ ⟨1,-4⟩ 8)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨148,-16⟩ ⟨1,-3⟩ 6) (.leaf ⟨1,1⟩ ⟨218,84⟩ ⟨12,-11⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,28⟩ ⟨7,-10⟩ 2))))
private theorem c_84 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-753664) (638976) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-753664) (638976) (32768) (16384) t_85 = true := combine_splitY2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitY3 t_82 t_85
private theorem c_86 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-753664) (622592) (32768) (32768) t_86 = true := combine_splitY3 (by decide) c_82 c_85
private def t_87 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨146,22⟩ ⟨3,-4⟩ 4)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨164,0⟩ ⟨2,-7⟩ 4))) (.leaf ⟨1,1⟩ ⟨128,-16⟩ ⟨1,-3⟩ 6)) (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,1⟩ ⟨154,0⟩ ⟨2,-4⟩ 4) (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨202,-6⟩ ⟨4,-6⟩ 3))) .skip) (.leaf ⟨1,1⟩ ⟨186,16⟩ ⟨4,-6⟩ 5))))
private theorem c_87 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-753664) (606208) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨214,62⟩ ⟨9,-10⟩ 4) (.leaf ⟨1,1⟩ ⟨174,0⟩ ⟨2,-4⟩ 6)) (.leaf ⟨1,1⟩ ⟨176,-24⟩ ⟨1,-3⟩ 3)) (.leaf ⟨1,2⟩ ⟨218,22⟩ ⟨5,-7⟩ 7))
private theorem c_88 : checkTwoVarTree true (-49152) (966656) (16384) (16384) (-753664) (606208) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨152,0⟩ ⟨2,-4⟩ 4) (.leaf ⟨1,1⟩ ⟨154,-16⟩ ⟨2,-4⟩ 3)) (.leaf ⟨1,1⟩ ⟨200,46⟩ ⟨5,-7⟩ 4)) (.leaf ⟨1,1⟩ ⟨218,58⟩ ⟨6,-7⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,62⟩ ⟨6,-7⟩ 4))
private theorem c_89 : checkTwoVarTree true (-16384) (966656) (16384) (16384) (-753664) (606208) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-753664) (606208) (32768) (16384) t_90 = true := combine_splitX2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitY2 t_87 t_90
private theorem c_91 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-753664) (606208) (32768) (16384) t_91 = true := combine_splitY2 (by decide) c_87 c_90
private def t_92 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨154,-8⟩ ⟨5,-8⟩ 3) (.leaf ⟨1,0⟩ ⟨210,54⟩ ⟨9,-12⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨202,42⟩ ⟨7,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨166,10⟩ ⟨4,-6⟩ 4)))))
private theorem c_92 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-770048) (638976) (16384) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨154,4⟩ ⟨5,-8⟩ 3)) .skip) .skip) (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨218,90⟩ ⟨11,-12⟩ 2) (.leaf ⟨1,2⟩ ⟨186,0⟩ ⟨1,-4⟩ 3)) (.leaf ⟨1,1⟩ ⟨152,0⟩ ⟨3,-5⟩ 3)) (.leaf ⟨1,1⟩ ⟨200,-40⟩ ⟨1,-4⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨168,-16⟩ ⟨2,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨134,-6⟩ ⟨2,-5⟩ 3)) (.leaf ⟨1,1⟩ ⟨154,-8⟩ ⟨3,-5⟩ 3))))
private theorem c_93 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-737280) (638976) (16384) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-753664) (638976) (32768) (16384) t_94 = true := combine_splitX3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY3 t_91 t_94
private theorem c_95 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-753664) (622592) (32768) (32768) t_95 = true := combine_splitY3 (by decide) c_91 c_94
private def t_96 : TwoVarTree := .splitX2 t_86 t_95
private theorem c_96 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-753664) (622592) (32768) (32768) t_96 = true := combine_splitX2 (by decide) c_86 c_95
private def t_97 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨200,-52⟩ ⟨0,-3⟩ 2)) (.splitX3 (.leaf ⟨1,1⟩ ⟨184,10⟩ ⟨3,-8⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨3,-13⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨168,-76⟩ ⟨0,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨1,1⟩ ⟨216,-62⟩ ⟨0,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨102,-27⟩ ⟨0,-2⟩ 3))))
private theorem c_97 : checkTwoVarTree true (-114688) (933888) (16384) (16384) (-688128) (622592) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨218,60⟩ ⟨7,-10⟩ 3) (.leaf ⟨0,0⟩ ⟨114,-16⟩ ⟨1,-4⟩ 3)) (.splitX3 (.leaf ⟨1,1⟩ ⟨164,8⟩ ⟨3,-7⟩ 6) (.splitX2 (.leaf ⟨1,3⟩ ⟨204,0⟩ ⟨1,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨210,-28⟩ ⟨1,-8⟩ 2)))) (.splitY3 (.leaf ⟨1,1⟩ ⟨180,-50⟩ ⟨0,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨126,-6⟩ ⟨1,-4⟩ 7)))
private theorem c_98 : checkTwoVarTree true (-81920) (933888) (16384) (16384) (-688128) (622592) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-688128) (622592) (32768) (32768) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-74⟩ ⟨-1,-1⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨180,-42⟩ ⟨0,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨40,-9⟩ ⟨0,-1⟩ 4)))
private theorem c_100 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-688128) (622592) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-688128) (622592) (32768) (32768) t_101 = true := combine_splitY2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨146,0⟩ ⟨1,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨102,0⟩ ⟨2,-5⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨214,32⟩ ⟨4,-11⟩ 4) (.leaf ⟨1,2⟩ ⟨144,0⟩ ⟨1,-4⟩ 6)) (.leaf ⟨1,2⟩ ⟨154,22⟩ ⟨5,-8⟩ 5)) (.leaf ⟨1,2⟩ ⟨206,-24⟩ ⟨0,-5⟩ 6)))
private theorem c_102 : checkTwoVarTree true (-49152) (925696) (16384) (8192) (-688128) (622592) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY3 (.leaf ⟨1,2⟩ ⟨190,-18⟩ ⟨0,-4⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨140,8⟩ ⟨3,-5⟩ 3) (.leaf ⟨0,2⟩ ⟨114,16⟩ ⟨1,-2⟩ 6)))
private theorem c_103 : checkTwoVarTree true (-49152) (942080) (16384) (8192) (-688128) (622592) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (-49152) (933888) (16384) (16384) (-688128) (622592) (32768) (32768) t_104 = true := combine_splitY2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨150,-6⟩ ⟨2,-5⟩ 3) (.leaf ⟨1,1⟩ ⟨188,-58⟩ ⟨0,-4⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨140,0⟩ ⟨2,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨152,0⟩ ⟨2,-5⟩ 5)) (.leaf ⟨1,3⟩ ⟨134,0⟩ ⟨1,-3⟩ 8)))
private theorem c_105 : checkTwoVarTree true (-16384) (925696) (16384) (8192) (-688128) (622592) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,3⟩ ⟨146,0⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨32,-12⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨1,1⟩ ⟨218,64⟩ ⟨7,-10⟩ 3) (.leaf ⟨1,1⟩ ⟨180,-58⟩ ⟨0,-4⟩ 3)))
private theorem c_106 : checkTwoVarTree true (-16384) (942080) (16384) (8192) (-688128) (622592) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (-16384) (933888) (16384) (16384) (-688128) (622592) (32768) (32768) t_107 = true := combine_splitY2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitX2 t_104 t_107
private theorem c_108 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-688128) (622592) (32768) (32768) t_108 = true := combine_splitX2 (by decide) c_104 c_107
private def t_109 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨218,-34⟩ ⟨0,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨1,-2⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,4⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨194,-32⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,1⟩ ⟨67,-6⟩ ⟨0,-1⟩ 4))) (.leaf ⟨0,1⟩ ⟨206,-8⟩ ⟨1,-4⟩ 6)))
private theorem c_109 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-688128) (622592) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY2 t_108 t_109
private theorem c_110 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-688128) (622592) (32768) (32768) t_110 = true := combine_splitY2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitX2 t_101 t_110
private theorem c_111 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-688128) (622592) (32768) (32768) t_111 = true := combine_splitX2 (by decide) c_101 c_110
private def t_112 : TwoVarTree := .splitX3 t_96 t_111
private theorem c_112 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-720896) (622592) (65536) (32768) t_112 = true := combine_splitX3 (by decide) c_96 c_111
private def t_113 : TwoVarTree := .splitY3 t_79 t_112
private theorem c_113 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-720896) (589824) (65536) (65536) t_113 = true := combine_splitY3 (by decide) c_79 c_112
private def t_114 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨0,1⟩ ⟨148,16⟩ ⟨0,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨184,-10⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨-1,-12⟩ ⟨0,0⟩ 5))
private theorem c_114 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-720896) (557056) (65536) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨192,-90⟩ ⟨0,-2⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨212,-90⟩ ⟨0,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨154,-12⟩ ⟨3,-5⟩ 4)) (.leaf ⟨1,1⟩ ⟨188,-90⟩ ⟨0,-4⟩ 7))) (.splitX2 (.leaf ⟨0,0⟩ ⟨214,86⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨218,90⟩ ⟨5,-6⟩ 3)))
private theorem c_115 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-720896) (622592) (65536) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitY3 t_114 t_115
private theorem c_116 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-720896) (589824) (65536) (65536) t_116 = true := combine_splitY3 (by decide) c_114 c_115
private def t_117 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨212,-8⟩ ⟨0,0⟩ 8) (.splitY2 (.leaf ⟨0,1⟩ ⟨176,16⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨208,-24⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨204,-76⟩ ⟨1,-1⟩ 3)))
private theorem c_117 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-720896) (589824) (65536) (65536) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitY2 t_116 t_117
private theorem c_118 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-720896) (589824) (65536) (65536) t_118 = true := combine_splitY2 (by decide) c_116 c_117
private def t_119 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨184,-90⟩ ⟨0,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨168,-90⟩ ⟨0,-2⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_119 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-720896) (557056) (65536) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨212,-74⟩ ⟨1,-5⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-90⟩ ⟨-1,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨172,-32⟩ ⟨1,-3⟩ 3)) (.leaf ⟨1,1⟩ ⟨176,-90⟩ ⟨0,-2⟩ 3))) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨154,-8⟩ ⟨3,-5⟩ 4)) (.leaf ⟨1,3⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_120 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-753664) (622592) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨214,-74⟩ ⟨-1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨1,-4⟩ 3))
private theorem c_121 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-688128) (622592) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitX3 t_120 t_121
private theorem c_122 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-720896) (622592) (65536) (32768) t_122 = true := combine_splitX3 (by decide) c_120 c_121
private def t_123 : TwoVarTree := .splitY3 t_119 t_122
private theorem c_123 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-720896) (589824) (65536) (65536) t_123 = true := combine_splitY3 (by decide) c_119 c_122
private def t_124 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-84⟩ ⟨0,-1⟩ 7) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨184,-90⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨200,-18⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨204,-76⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,-76⟩ ⟨1,-1⟩ 3)))
private theorem c_124 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-720896) (589824) (65536) (65536) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitY2 t_123 t_124
private theorem c_125 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-720896) (589824) (65536) (65536) t_125 = true := combine_splitY2 (by decide) c_123 c_124
private def t_126 : TwoVarTree := .splitX2 t_118 t_125
private theorem c_126 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-720896) (589824) (65536) (65536) t_126 = true := combine_splitX2 (by decide) c_118 c_125
private def t_127 : TwoVarTree := .splitY2 t_113 t_126
private theorem c_127 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-720896) (589824) (65536) (65536) t_127 = true := combine_splitY2 (by decide) c_113 c_126
private def t_128 : TwoVarTree := .splitX2 t_56 t_127
private theorem c_128 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-720896) (589824) (65536) (65536) t_128 = true := combine_splitX2 (by decide) c_56 c_127

def s3_tree_92 : TwoVarTree := t_128
theorem s3_cert_92 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-720896) (589824) (65536) (65536) s3_tree_92 = true := c_128

end DualSmale
