import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨154,16⟩ ⟨7,-3⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨6,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 2))) (.leaf ⟨0,0⟩ ⟨208,-52⟩ ⟨3,-2⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_0 : checkTwoVarTree true (-491520) (802816) (32768) (16384) (-720896) (557056) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 2) (.splitY2 (.leaf ⟨0,0⟩ ⟨120,8⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_1 : checkTwoVarTree true (-491520) (835584) (32768) (16384) (-720896) (557056) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-720896) (557056) (65536) (32768) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨2,-1⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨148,4⟩ ⟨1,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨3,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨214,-56⟩ ⟨7,-6⟩ 2)))) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨212,4⟩ ⟨3,-3⟩ 3)))))
private theorem c_3 : checkTwoVarTree true (-425984) (802816) (32768) (16384) (-753664) (557056) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_4 : checkTwoVarTree true (-425984) (802816) (32768) (16384) (-688128) (557056) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-425984) (802816) (32768) (16384) (-720896) (557056) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-40⟩ ⟨3,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,-76⟩ ⟨1,-1⟩ 3))
private theorem c_6 : checkTwoVarTree true (-442368) (835584) (16384) (16384) (-753664) (557056) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,-52⟩ ⟨1,-1⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨210,-52⟩ ⟨3,-3⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨2,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨150,-40⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_7 : checkTwoVarTree true (-409600) (835584) (16384) (16384) (-753664) (557056) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-425984) (835584) (32768) (16384) (-753664) (557056) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_9 : checkTwoVarTree true (-425984) (835584) (32768) (16384) (-688128) (557056) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-425984) (835584) (32768) (16384) (-720896) (557056) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY2 t_5 t_10
private theorem c_11 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (-720896) (557056) (65536) (32768) t_11 = true := combine_splitY2 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitX2 t_2 t_11
private theorem c_12 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-720896) (557056) (65536) (32768) t_12 = true := combine_splitX2 (by decide) c_2 c_11
private def t_13 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨56,0⟩ ⟨7,-3⟩ 2))) (.splitY2 (.leafQ3 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨30,-11⟩ 2) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3))))
private theorem c_13 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-770048) (606208) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨0,1⟩ ⟨168,-48⟩ ⟨22,-17⟩ 5)) (.leafQ3 4))
private theorem c_14 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-737280) (606208) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-753664) (606208) (32768) (16384) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨212,-44⟩ ⟨3,-2⟩ 3) .skip)) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨212,-52⟩ ⟨3,-2⟩ 2)) .skip))) (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨208,-4⟩ ⟨1,-1⟩ 6) .skip) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨150,-32⟩ ⟨3,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨148,50⟩ ⟨3,-1⟩ 2)))))
private theorem c_16 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (-753664) (606208) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-753664) (606208) (32768) (16384) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 4)) (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨212,32⟩ ⟨14,-5⟩ 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨212,-40⟩ ⟨3,-3⟩ 2)))) (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)))))
private theorem c_18 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-753664) (638976) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-753664) (622592) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX2 (.leaf ⟨0,1⟩ ⟨144,-52⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨126,-16⟩ ⟨0,0⟩ 4)))
private theorem c_20 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-688128) (606208) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨178,32⟩ ⟨12,-3⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨208,-24⟩ ⟨2,-1⟩ 5))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨150,16⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_21 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (-688128) (606208) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-688128) (606208) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX3 (.leafQ3 3) (.leafQ3 2))
private theorem c_23 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-688128) (638976) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 2) (.leaf ⟨0,0⟩ ⟨114,0⟩ ⟨7,-3⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨14,-5⟩ 2) (.leaf ⟨0,0⟩ ⟨212,32⟩ ⟨8,-3⟩ 3))))
private theorem c_24 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (-704512) (638976) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨128,-24⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨144,-18⟩ ⟨0,0⟩ 5)))
private theorem c_25 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (-671744) (638976) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (-688128) (638976) (32768) (16384) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_23 t_26
private theorem c_27 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-688128) (638976) (32768) (16384) t_27 = true := combine_splitX2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := .splitY3 t_22 t_27
private theorem c_28 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-688128) (622592) (32768) (32768) t_28 = true := combine_splitY3 (by decide) c_22 c_27
private def t_29 : TwoVarTree := .splitX3 t_19 t_28
private theorem c_29 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-720896) (622592) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_19 c_28
private def t_30 : TwoVarTree := .splitY3 t_12 t_29
private theorem c_30 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-720896) (589824) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_12 c_29
private def t_31 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨184,-8⟩ ⟨10,-5⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨120,8⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨128,-36⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨120,-16⟩ ⟨0,0⟩ 4))))
private theorem c_31 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-720896) (589824) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨190,-38⟩ ⟨10,-7⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 2)) (.leaf ⟨0,1⟩ ⟨128,-56⟩ ⟨0,0⟩ 4)))
private theorem c_32 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-720896) (589824) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-720896) (589824) (65536) (65536) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-40⟩ ⟨6,-5⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-68⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨200,-60⟩ ⟨2,-3⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_34 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-720896) (557056) (65536) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨154,32⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨140,42⟩ ⟨3,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨212,-32⟩ ⟨1,-1⟩ 5) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨152,40⟩ ⟨5,-3⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨214,-72⟩ ⟨3,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨1,-2⟩ 7))))
private theorem c_35 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-753664) (622592) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨160,-18⟩ ⟨0,0⟩ 4)))
private theorem c_36 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-688128) (622592) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-720896) (622592) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitY3 t_34 t_37
private theorem c_38 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-720896) (589824) (65536) (65536) t_38 = true := combine_splitY3 (by decide) c_34 c_37
private def t_39 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,4⟩ ⟨2,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨208,48⟩ ⟨3,-1⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_39 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-720896) (557056) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨120,8⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-20⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨204,-8⟩ ⟨1,-1⟩ 2))) (.splitX2 (.leaf ⟨0,1⟩ ⟨132,-36⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨128,-16⟩ ⟨0,0⟩ 6)))
private theorem c_40 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-720896) (622592) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-720896) (589824) (65536) (65536) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitY2 t_38 t_41
private theorem c_42 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-720896) (589824) (65536) (65536) t_42 = true := combine_splitY2 (by decide) c_38 c_41
private def t_43 : TwoVarTree := .splitX2 t_33 t_42
private theorem c_43 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (-720896) (589824) (65536) (65536) t_43 = true := combine_splitX2 (by decide) c_33 c_42
private def t_44 : TwoVarTree := .splitY2 t_30 t_43
private theorem c_44 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-720896) (589824) (65536) (65536) t_44 = true := combine_splitY2 (by decide) c_30 c_43
private def t_45 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)
private theorem c_45 : checkTwoVarTree true (-360448) (802816) (32768) (16384) (-753664) (557056) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨49,-8⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨134,16⟩ ⟨9,-8⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨172,-24⟩ ⟨5,-11⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨208,60⟩ ⟨0,-1⟩ 3))))
private theorem c_46 : checkTwoVarTree true (-376832) (835584) (16384) (16384) (-753664) (557056) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_47 : checkTwoVarTree true (-344064) (835584) (16384) (16384) (-753664) (557056) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-360448) (835584) (32768) (16384) (-753664) (557056) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY2 t_45 t_48
private theorem c_49 : checkTwoVarTree true (-360448) (819200) (32768) (32768) (-753664) (557056) (32768) (32768) t_49 = true := combine_splitY2 (by decide) c_45 c_48
private def t_50 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_50 : checkTwoVarTree true (-294912) (819200) (32768) (32768) (-753664) (557056) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-753664) (557056) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_52 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-688128) (557056) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-720896) (557056) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨208,66⟩ ⟨5,-5⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨208,-48⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨156,-32⟩ ⟨4,-11⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨218,32⟩ ⟨7,-5⟩ 2) (.leaf ⟨0,0⟩ ⟨212,58⟩ ⟨3,-3⟩ 4)))
private theorem c_54 : checkTwoVarTree true (-376832) (868352) (16384) (16384) (-753664) (557056) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨122,12⟩ ⟨9,-12⟩ 8) .skip) (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨0,-1⟩ 4)))
private theorem c_55 : checkTwoVarTree true (-344064) (860160) (16384) (8192) (-753664) (557056) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨56,-6⟩ ⟨2,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨170,-14⟩ ⟨5,-10⟩ 3) (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨9,-8⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_56 : checkTwoVarTree true (-344064) (876544) (16384) (8192) (-753664) (557056) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-344064) (868352) (16384) (16384) (-753664) (557056) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX2 t_54 t_57
private theorem c_58 : checkTwoVarTree true (-360448) (868352) (32768) (16384) (-753664) (557056) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_54 c_57
private def t_59 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_59 : checkTwoVarTree true (-360448) (868352) (32768) (16384) (-688128) (557056) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-360448) (868352) (32768) (16384) (-720896) (557056) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-20⟩ ⟨1,-1⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨212,80⟩ ⟨7,-6⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨44,-6⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨0,0⟩ ⟨214,6⟩ ⟨1,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_61 : checkTwoVarTree true (-360448) (901120) (32768) (16384) (-720896) (557056) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-720896) (557056) (65536) (32768) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨66,1⟩ ⟨2,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨218,40⟩ ⟨6,-8⟩ 4)))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,44⟩ ⟨11,-8⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨46,4⟩ ⟨1,-1⟩ 4))))
private theorem c_63 : checkTwoVarTree true (-311296) (868352) (16384) (16384) (-753664) (557056) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨212,-80⟩ ⟨0,-8⟩ 4))))
private theorem c_64 : checkTwoVarTree true (-278528) (868352) (16384) (16384) (-753664) (557056) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-294912) (868352) (32768) (16384) (-753664) (557056) (32768) (32768) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_66 : checkTwoVarTree true (-294912) (868352) (32768) (16384) (-688128) (557056) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-294912) (868352) (32768) (16384) (-720896) (557056) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,12⟩ ⟨9,-12⟩ 3) (.leaf ⟨0,0⟩ ⟨106,0⟩ ⟨8,-13⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6))) (.splitY3 (.leaf ⟨1,1⟩ ⟨212,-68⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨148,-32⟩ ⟨3,-12⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_68 : checkTwoVarTree true (-311296) (901120) (16384) (16384) (-753664) (557056) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨210,-90⟩ ⟨0,-2⟩ 5) (.leaf ⟨1,1⟩ ⟨208,-56⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨216,-88⟩ ⟨0,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨38,2⟩ ⟨1,-1⟩ 4)))
private theorem c_69 : checkTwoVarTree true (-278528) (892928) (16384) (8192) (-753664) (557056) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨214,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨9,-16⟩ 4)) (.leaf ⟨0,0⟩ ⟨212,28⟩ ⟨4,-5⟩ 2)))
private theorem c_70 : checkTwoVarTree true (-278528) (909312) (16384) (8192) (-753664) (557056) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-278528) (901120) (16384) (16384) (-753664) (557056) (32768) (32768) t_71 = true := combine_splitY2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitX2 t_68 t_71
private theorem c_72 : checkTwoVarTree true (-294912) (901120) (32768) (16384) (-753664) (557056) (32768) (32768) t_72 = true := combine_splitX2 (by decide) c_68 c_71
private def t_73 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_73 : checkTwoVarTree true (-294912) (901120) (32768) (16384) (-688128) (557056) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-294912) (901120) (32768) (16384) (-720896) (557056) (65536) (32768) t_74 = true := combine_splitX3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitY2 t_67 t_74
private theorem c_75 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-720896) (557056) (65536) (32768) t_75 = true := combine_splitY2 (by decide) c_67 c_74
private def t_76 : TwoVarTree := .splitX2 t_62 t_75
private theorem c_76 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-720896) (557056) (65536) (32768) t_76 = true := combine_splitX2 (by decide) c_62 c_75
private def t_77 : TwoVarTree := .splitY2 t_53 t_76
private theorem c_77 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-720896) (557056) (65536) (32768) t_77 = true := combine_splitY2 (by decide) c_53 c_76
private def t_78 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-3⟩ 5))) .skip)) .skip) .skip)
private theorem c_78 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-753664) (622592) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨212,-20⟩ ⟨2,-3⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨150,2⟩ ⟨1,-2⟩ 6))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨3,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨2,-1⟩ 2)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨1,-2⟩ 3))))
private theorem c_79 : checkTwoVarTree true (-376832) (868352) (16384) (16384) (-753664) (622592) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨212,-16⟩ ⟨1,-5⟩ 5))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨150,8⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) .skip))))
private theorem c_80 : checkTwoVarTree true (-344064) (868352) (16384) (16384) (-753664) (622592) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-360448) (868352) (32768) (16384) (-753664) (622592) (32768) (32768) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨212,12⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨212,-4⟩ ⟨2,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨2,-1⟩ 2))) (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨0,-1⟩ 6))
private theorem c_82 : checkTwoVarTree true (-376832) (901120) (16384) (16384) (-753664) (622592) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,44⟩ ⟨5,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨5,-7⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨204,-36⟩ ⟨1,-2⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨212,80⟩ ⟨0,-1⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨164,-12⟩ ⟨5,-7⟩ 4)) (.leaf ⟨0,0⟩ ⟨212,12⟩ ⟨2,-1⟩ 2))))
private theorem c_83 : checkTwoVarTree true (-344064) (901120) (16384) (16384) (-753664) (622592) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (-360448) (901120) (32768) (16384) (-753664) (622592) (32768) (32768) t_84 = true := combine_splitX2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitY2 t_81 t_84
private theorem c_85 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-753664) (622592) (32768) (32768) t_85 = true := combine_splitY2 (by decide) c_81 c_84
private def t_86 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨214,24⟩ ⟨5,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨130,-20⟩ ⟨4,-11⟩ 5)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨204,-48⟩ ⟨0,-8⟩ 3) .skip)))) .skip)
private theorem c_86 : checkTwoVarTree true (-294912) (868352) (32768) (16384) (-753664) (622592) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨100,13⟩ ⟨1,-2⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨204,68⟩ ⟨4,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨152,-16⟩ ⟨4,-11⟩ 5)))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨63,-9⟩ ⟨2,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨9,-16⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨150,48⟩ ⟨3,-4⟩ 4))))
private theorem c_87 : checkTwoVarTree true (-311296) (901120) (16384) (16384) (-753664) (622592) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨202,-16⟩ ⟨0,-2⟩ 6) (.leaf ⟨0,0⟩ ⟨126,16⟩ ⟨8,-9⟩ 6))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨216,44⟩ ⟨11,-8⟩ 3) (.leaf ⟨1,0⟩ ⟨212,-76⟩ ⟨0,-8⟩ 7)) (.leaf ⟨0,0⟩ ⟨52,-2⟩ ⟨1,-2⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨47,-2⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨112,-16⟩ ⟨3,-11⟩ 5)))))
private theorem c_88 : checkTwoVarTree true (-278528) (901120) (16384) (16384) (-753664) (622592) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (-294912) (901120) (32768) (16384) (-753664) (622592) (32768) (32768) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitY2 t_86 t_89
private theorem c_90 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-753664) (622592) (32768) (32768) t_90 = true := combine_splitY2 (by decide) c_86 c_89
private def t_91 : TwoVarTree := .splitX2 t_85 t_90
private theorem c_91 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-753664) (622592) (32768) (32768) t_91 = true := combine_splitX2 (by decide) c_85 c_90
private def t_92 : TwoVarTree := .splitY2 t_78 t_91
private theorem c_92 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-753664) (622592) (32768) (32768) t_92 = true := combine_splitY2 (by decide) c_78 c_91
private def t_93 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_93 : checkTwoVarTree true (-360448) (802816) (32768) (16384) (-688128) (622592) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨212,4⟩ ⟨1,-1⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,-52⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_94 : checkTwoVarTree true (-376832) (835584) (16384) (16384) (-688128) (622592) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨0,-1⟩ 3))))
private theorem c_95 : checkTwoVarTree true (-344064) (835584) (16384) (16384) (-688128) (622592) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-360448) (835584) (32768) (16384) (-688128) (622592) (32768) (32768) t_96 = true := combine_splitX2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitY2 t_93 t_96
private theorem c_97 : checkTwoVarTree true (-360448) (819200) (32768) (32768) (-688128) (622592) (32768) (32768) t_97 = true := combine_splitY2 (by decide) c_93 c_96
private def t_98 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_98 : checkTwoVarTree true (-294912) (819200) (32768) (32768) (-688128) (622592) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-688128) (622592) (32768) (32768) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨144,80⟩ ⟨3,1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨148,4⟩ ⟨1,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨212,4⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨1,-1⟩ 5))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨10,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-60⟩ ⟨4,-3⟩ 8)))
private theorem c_100 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-688128) (622592) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨3,-7⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨212,-44⟩ ⟨0,-1⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,64⟩ ⟨2,-3⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨214,-54⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_101 : checkTwoVarTree true (-311296) (868352) (16384) (16384) (-688128) (622592) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,28⟩ ⟨2,-3⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨150,10⟩ ⟨1,-1⟩ 3))))
private theorem c_102 : checkTwoVarTree true (-278528) (868352) (16384) (16384) (-688128) (622592) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-294912) (868352) (32768) (16384) (-688128) (622592) (32768) (32768) t_103 = true := combine_splitX2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨208,64⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-60⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨212,62⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨212,4⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨204,48⟩ ⟨0,-1⟩ 4)))
private theorem c_104 : checkTwoVarTree true (-294912) (901120) (32768) (16384) (-688128) (622592) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-688128) (622592) (32768) (32768) t_105 = true := combine_splitY2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitX2 t_100 t_105
private theorem c_106 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-688128) (622592) (32768) (32768) t_106 = true := combine_splitX2 (by decide) c_100 c_105
private def t_107 : TwoVarTree := .splitY2 t_99 t_106
private theorem c_107 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-688128) (622592) (32768) (32768) t_107 = true := combine_splitY2 (by decide) c_99 c_106
private def t_108 : TwoVarTree := .splitX3 t_92 t_107
private theorem c_108 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-720896) (622592) (65536) (32768) t_108 = true := combine_splitX3 (by decide) c_92 c_107
private def t_109 : TwoVarTree := .splitY3 t_77 t_108
private theorem c_109 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-720896) (589824) (65536) (65536) t_109 = true := combine_splitY3 (by decide) c_77 c_108
private def t_110 : TwoVarTree := .splitX2 t_44 t_109
private theorem c_110 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-720896) (589824) (65536) (65536) t_110 = true := combine_splitX2 (by decide) c_44 c_109
private def t_111 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))
private theorem c_111 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-589824) (589824) (65536) (65536) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitX3 t_110 t_111
private theorem c_112 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-655360) (589824) (131072) (65536) t_112 = true := combine_splitX3 (by decide) c_110 c_111

def s3_tree_88 : TwoVarTree := t_112
theorem s3_cert_88 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-655360) (589824) (131072) (65536) s3_tree_88 = true := c_112

end DualSmale
