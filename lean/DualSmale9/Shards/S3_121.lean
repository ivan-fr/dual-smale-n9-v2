import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (196608) (950272) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨3,-7⟩ ⟨178,48⟩ 6) (.splitX2 (.leaf ⟨0,0⟩ ⟨56,4⟩ ⟨-3,108⟩ 4) (.leaf ⟨1,1⟩ ⟨5,-7⟩ ⟨176,64⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨3,-8⟩ ⟨188,40⟩ 4) (.leaf ⟨0,1⟩ ⟨3,-7⟩ ⟨114,48⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-8⟩ ⟨18,2⟩ 5) (.splitX3 (.leaf ⟨0,2⟩ ⟨1,-4⟩ ⟨86,8⟩ 4) (.leafQ3 3)))))
private theorem c_1 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (147456) (933888) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨2,7⟩ ⟨0,-2⟩ ⟨204,-48⟩ 4) (.leafQ3 3)) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨-5,176⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-8⟩ ⟨168,-20⟩ 4))) (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨-1,-7⟩ ⟨196,-24⟩ 4)) (.leaf ⟨1,1⟩ ⟨0,-8⟩ ⟨176,-20⟩ 6)))
private theorem c_2 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (180224) (933888) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (163840) (933888) (32768) (16384) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 4) (.leaf ⟨0,1⟩ ⟨4,-3⟩ ⟨120,86⟩ 4))) (.leafQ3 6)) (.splitY3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_4 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (163840) (933888) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (163840) (933888) (32768) (16384) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨-5,-63⟩ ⟨136,-18⟩ 4)) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨126,-32⟩ 3) (.leaf ⟨0,1⟩ ⟨6,-39⟩ ⟨166,38⟩ 3))) .skip)) (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨2,-49⟩ ⟨116,14⟩ 6)) (.splitX2 .skip (.splitX3 (.leaf ⟨1,1⟩ ⟨4,-8⟩ ⟨192,48⟩ 2) (.leaf ⟨0,0⟩ ⟨1,-40⟩ ⟨124,4⟩ 3)))) .skip))
private theorem c_6 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (163840) (933888) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨3,-37⟩ ⟨154,14⟩ 3) (.leaf ⟨0,0⟩ ⟨7,-40⟩ ⟨126,2⟩ 3)) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨0,-63⟩ ⟨154,-24⟩ 7) (.splitX3 (.leaf ⟨0,4⟩ ⟨2,-3⟩ ⟨198,30⟩ 3) (.leaf ⟨0,3⟩ ⟨1,-3⟩ ⟨88,0⟩ 6))))
private theorem c_7 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (147456) (925696) (16384) (8192) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 5) (.leaf ⟨0,1⟩ ⟨6,-7⟩ ⟨148,72⟩ 6)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨11,-39⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨9,-39⟩ ⟨126,2⟩ 3)) (.leaf ⟨0,1⟩ ⟨3,-7⟩ ⟨112,40⟩ 5)))
private theorem c_8 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (147456) (942080) (16384) (8192) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (147456) (933888) (16384) (16384) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 5) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨200,16⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨4,-7⟩ ⟨180,40⟩ 4) (.leafQ3 4))) (.splitY2 (.leaf ⟨0,1⟩ ⟨2,-3⟩ ⟨112,68⟩ 6) (.splitX2 (.leaf ⟨1,9⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨0,1⟩ ⟨4,-7⟩ ⟨128,64⟩ 4))))
private theorem c_10 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (180224) (933888) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (163840) (933888) (32768) (16384) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_6 t_11
private theorem c_12 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (163840) (933888) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := .splitY2 t_5 t_12
private theorem c_13 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (163840) (933888) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_5 c_12
private def t_14 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨0,1⟩ ⟨3,-7⟩ ⟨128,76⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨0,4⟩ ⟨0,-3⟩ ⟨178,24⟩ 3) (.leaf ⟨0,1⟩ ⟨4,-24⟩ ⟨138,26⟩ 3)) (.leafQ3 4))) (.splitY2 (.leaf ⟨0,1⟩ ⟨3,-4⟩ ⟨126,78⟩ 6) (.splitX2 (.leafQ3 7) (.leaf ⟨0,1⟩ ⟨4,-3⟩ ⟨128,88⟩ 4))))
private theorem c_14 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (147456) (966656) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨-1,-7⟩ ⟨192,-40⟩ 5) (.splitX2 (.leaf ⟨1,1⟩ ⟨-2,-8⟩ ⟨176,-32⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-7⟩ ⟨112,30⟩ 4))) (.splitY2 (.leaf ⟨0,1⟩ ⟨0,-4⟩ ⟨112,30⟩ 6) (.leafQ3 4)))
private theorem c_15 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (180224) (966656) (16384) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (163840) (966656) (32768) (16384) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitX3 (.leafQ3 5) (.leafQ3 3))
private theorem c_17 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (163840) (966656) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (163840) (966656) (32768) (16384) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨0,2⟩ ⟨1,-3⟩ ⟨89,8⟩ 4) (.leaf ⟨0,3⟩ ⟨0,-1⟩ ⟨94,2⟩ 4))) .skip) (.splitY2 (.splitX2 .skip (.leafQ3 4)) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 4)) .skip) (.splitY2 (.leaf ⟨1,9⟩ ⟨0,0⟩ ⟨128,0⟩ 8) .skip)))
private theorem c_19 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (163840) (966656) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨-4,-39⟩ ⟨128,-22⟩ 3) (.leaf ⟨0,3⟩ ⟨0,-1⟩ ⟨106,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨3,-7⟩ ⟨128,44⟩ 5))) (.splitY2 (.leafQ3 3) (.leafQ3 5)))
private theorem c_20 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (147456) (966656) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨0,1⟩ ⟨4,-3⟩ ⟨124,76⟩ 6)) (.leafQ3 4))
private theorem c_21 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (180224) (966656) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (163840) (966656) (32768) (16384) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (163840) (966656) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitY2 t_18 t_23
private theorem c_24 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (163840) (966656) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_18 c_23
private def t_25 : TwoVarTree := .splitY3 t_13 t_24
private theorem c_25 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (163840) (950272) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_13 c_24
private def t_26 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨3,-33⟩ ⟨80,8⟩ 5) (.leaf ⟨-1,5⟩ ⟨1,-2⟩ ⟨218,56⟩ 4))) (.splitY2 (.leaf ⟨0,1⟩ ⟨2,-3⟩ ⟨112,76⟩ 5) (.splitX2 (.leaf ⟨-1,3⟩ ⟨2,-5⟩ ⟨180,68⟩ 7) (.leaf ⟨0,1⟩ ⟨3,-7⟩ ⟨128,68⟩ 4))))
private theorem c_26 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (212992) (933888) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 4))
private theorem c_27 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (245760) (933888) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (229376) (933888) (32768) (16384) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX3 (.leafQ3 5) (.leafQ3 3))
private theorem c_29 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (229376) (933888) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (229376) (933888) (32768) (16384) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨3,-4⟩ ⟨100,64⟩ 4)) (.leaf ⟨3,10⟩ ⟨0,-1⟩ ⟨168,-48⟩ 5)) .skip) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) .skip) (.splitY2 (.splitX2 .skip (.leafQ3 3)) .skip)))
private theorem c_31 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (229376) (933888) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.splitX3 (.leaf ⟨1,5⟩ ⟨0,-1⟩ ⟨124,-34⟩ 4) (.leafQ3 3)) (.leaf ⟨0,1⟩ ⟨6,-7⟩ ⟨136,86⟩ 5))) (.splitY2 (.leaf ⟨3,11⟩ ⟨0,-1⟩ ⟨172,-56⟩ 7) (.leafQ3 5)))
private theorem c_32 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (212992) (933888) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 4))
private theorem c_33 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (245760) (933888) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (229376) (933888) (32768) (16384) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_31 t_34
private theorem c_35 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (229376) (933888) (32768) (16384) t_35 = true := combine_splitX2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .splitY2 t_30 t_35
private theorem c_36 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (229376) (933888) (32768) (16384) t_36 = true := combine_splitY2 (by decide) c_30 c_35
private def t_37 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 6) (.leaf ⟨3,6⟩ ⟨0,-1⟩ ⟨170,-80⟩ 3)) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_37 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (229376) (966656) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨3,10⟩ ⟨0,-1⟩ ⟨192,-56⟩ 6) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨136,-52⟩ 5)) (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,-4⟩ ⟨128,48⟩ 4) .skip))) (.splitX3 (.splitY3 (.leaf ⟨3,7⟩ ⟨0,-1⟩ ⟨174,-60⟩ 3) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨132,-54⟩ 3)) (.leafQ3 4)))
private theorem c_38 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (229376) (966656) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (229376) (966656) (32768) (16384) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY3 t_36 t_39
private theorem c_40 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (229376) (950272) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitX3 t_25 t_40
private theorem c_41 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (196608) (950272) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_25 c_40
private def t_42 : TwoVarTree := .splitX2 t_0 t_41
private theorem c_42 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (196608) (950272) (65536) (32768) t_42 = true := combine_splitX2 (by decide) c_0 c_41
private def t_43 : TwoVarTree := .skip
private theorem c_43 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (196608) (950272) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (-884736) (688128) (32768) (32768) (163840) (950272) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨6,-15⟩ ⟨104,30⟩ 8)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨11,-30⟩ ⟨72,12⟩ 4))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨7,-19⟩ ⟨64,14⟩ 3) (.leaf ⟨0,3⟩ ⟨1,-1⟩ ⟨98,0⟩ 5))) (.splitX2 .skip (.splitX3 (.leaf ⟨2,3⟩ ⟨2,-7⟩ ⟨212,-70⟩ 3) (.leaf ⟨0,1⟩ ⟨13,-37⟩ ⟨184,56⟩ 3)))))
private theorem c_45 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (147456) (933888) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨5,-7⟩ ⟨188,52⟩ 4)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨7,-31⟩ ⟨78,6⟩ 5))) (.leaf ⟨1,1⟩ ⟨4,-5⟩ ⟨154,8⟩ 5))
private theorem c_46 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (180224) (933888) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (163840) (933888) (32768) (16384) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨4,-3⟩ ⟨116,68⟩ 4)) (.splitX2 .skip (.splitX3 (.leaf ⟨2,3⟩ ⟨2,-5⟩ ⟨212,-82⟩ 3) (.leaf ⟨0,4⟩ ⟨1,-1⟩ ⟨156,0⟩ 4)))) (.splitY2 (.leaf ⟨0,1⟩ ⟨4,-3⟩ ⟨122,68⟩ 7) (.leaf ⟨1,3⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_48 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (147456) (966656) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨5,-7⟩ ⟨136,68⟩ 4)) (.splitX2 .skip (.splitX3 (.leaf ⟨0,5⟩ ⟨1,-2⟩ ⟨196,-8⟩ 4) (.leaf ⟨0,5⟩ ⟨1,-2⟩ ⟨162,-16⟩ 4)))) (.splitY2 (.leaf ⟨0,1⟩ ⟨5,-3⟩ ⟨132,80⟩ 6) (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨3,-3⟩ ⟨126,40⟩ 4))))
private theorem c_49 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (180224) (966656) (16384) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (163840) (966656) (32768) (16384) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY3 t_47 t_50
private theorem c_51 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (163840) (950272) (32768) (32768) t_51 = true := combine_splitY3 (by decide) c_47 c_50
private def t_52 : TwoVarTree := .splitX2 t_44 t_51
private theorem c_52 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (163840) (950272) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_44 c_51
private def t_53 : TwoVarTree := .skip
private theorem c_53 : checkTwoVarTree true (-851968) (753664) (65536) (32768) (163840) (950272) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (163840) (950272) (32768) (32768) t_54 = true := combine_splitY2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .skip
private theorem c_55 : checkTwoVarTree true (-884736) (688128) (32768) (32768) (229376) (933888) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨3,11⟩ ⟨0,-1⟩ ⟨164,-48⟩ 6)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨138,-40⟩ 5))) (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨1,-3⟩ ⟨196,-48⟩ 5))))
private theorem c_56 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (212992) (933888) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.splitX3 (.leaf ⟨3,11⟩ ⟨0,-1⟩ ⟨176,-48⟩ 2) (.leaf ⟨0,0⟩ ⟨3,-20⟩ ⟨64,8⟩ 3)))) (.splitY2 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨4,-7⟩ ⟨136,72⟩ 4)) (.splitX2 .skip (.leaf ⟨3,10⟩ ⟨0,-1⟩ ⟨172,-76⟩ 5))))
private theorem c_57 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (245760) (933888) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (229376) (933888) (32768) (16384) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX2 t_55 t_58
private theorem c_59 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (229376) (933888) (32768) (16384) t_59 = true := combine_splitX2 (by decide) c_55 c_58
private def t_60 : TwoVarTree := .skip
private theorem c_60 : checkTwoVarTree true (-851968) (753664) (65536) (32768) (229376) (933888) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (229376) (933888) (32768) (16384) t_61 = true := combine_splitY2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨2,-3⟩ ⟨122,44⟩ 4)) (.leaf ⟨1,9⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-3⟩ ⟨206,-50⟩ 4) (.leaf ⟨1,9⟩ ⟨0,0⟩ ⟨116,-12⟩ 4))) (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨4,-7⟩ ⟨144,68⟩ 8) (.leaf ⟨2,3⟩ ⟨1,-2⟩ ⟨218,-90⟩ 3)) (.splitY2 (.leafQ3 3) (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨212,-80⟩ 6))))) .skip)
private theorem c_62 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (229376) (966656) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (229376) (950272) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX3 t_54 t_63
private theorem c_64 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (196608) (950272) (65536) (32768) t_64 = true := combine_splitX3 (by decide) c_54 c_63
private def t_65 : TwoVarTree := .splitX2 t_43 t_64
private theorem c_65 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (196608) (950272) (65536) (32768) t_65 = true := combine_splitX2 (by decide) c_43 c_64
private def t_66 : TwoVarTree := .splitY2 t_42 t_65
private theorem c_66 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (196608) (950272) (65536) (32768) t_66 = true := combine_splitY2 (by decide) c_42 c_65
private def t_67 : TwoVarTree := .skip
private theorem c_67 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (196608) (1015808) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨0,1⟩ ⟨4,-7⟩ ⟨144,84⟩ 7)) (.leafQ3 4)) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨144,-54⟩ 4) (.leaf ⟨0,1⟩ ⟨3,-4⟩ ⟨158,78⟩ 7))) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_68 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (163840) (999424) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨3,-3⟩ ⟨132,84⟩ 4)) .skip) (.splitY2 (.leaf ⟨0,1⟩ ⟨3,-7⟩ ⟨148,84⟩ 6) .skip)) (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨2,-3⟩ ⟨122,52⟩ 5) .skip) (.splitY2 (.leaf ⟨0,1⟩ ⟨3,-8⟩ ⟨152,72⟩ 5) .skip))) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_69 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (163840) (999424) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (163840) (999424) (32768) (16384) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3))
private theorem c_71 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (163840) (1032192) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.leaf ⟨0,1⟩ ⟨0,-1⟩ ⟨106,0⟩ 5)) (.splitY3 (.leafQ3 6) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨154,20⟩ 3))) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_72 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (163840) (1032192) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (163840) (1032192) (32768) (16384) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY3 t_70 t_73
private theorem c_74 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (163840) (1015808) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_70 c_73
private def t_75 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 4))
private theorem c_75 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (229376) (999424) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨144,-62⟩ 4) (.leafQ3 5)) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨144,-84⟩ 5) (.leaf ⟨-1,3⟩ ⟨1,-1⟩ ⟨154,26⟩ 4))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_76 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (229376) (999424) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (229376) (999424) (32768) (16384) t_77 = true := combine_splitY2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨218,-84⟩ 3)) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 5) (.leaf ⟨0,3⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.leafQ3 4)))
private theorem c_78 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (229376) (1032192) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (229376) (1015808) (32768) (32768) t_79 = true := combine_splitY3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitX3 t_74 t_79
private theorem c_80 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (196608) (1015808) (65536) (32768) t_80 = true := combine_splitX3 (by decide) c_74 c_79
private def t_81 : TwoVarTree := .splitX2 t_67 t_80
private theorem c_81 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (196608) (1015808) (65536) (32768) t_81 = true := combine_splitX2 (by decide) c_67 c_80
private def t_82 : TwoVarTree := .skip
private theorem c_82 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (196608) (1015808) (65536) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,3⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,3⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.leaf ⟨0,3⟩ ⟨0,0⟩ ⟨64,0⟩ 8) (.leafQ3 6)))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,1⟩ ⟨4,-3⟩ ⟨162,72⟩ 7) (.leaf ⟨0,1⟩ ⟨3,-2⟩ ⟨218,84⟩ 4)) (.leafQ3 5))) .skip))
private theorem c_83 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (163840) (1015808) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,9⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leafQ3 4)) (.splitY3 (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨212,-84⟩ 5) (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨218,-84⟩ 4)))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨0,1⟩ ⟨0,0⟩ ⟨32,0⟩ 5) (.leaf ⟨0,3⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) .skip))
private theorem c_84 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (229376) (1015808) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (196608) (1015808) (65536) (32768) t_85 = true := combine_splitX3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitX2 t_82 t_85
private theorem c_86 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (196608) (1015808) (65536) (32768) t_86 = true := combine_splitX2 (by decide) c_82 c_85
private def t_87 : TwoVarTree := .splitY2 t_81 t_86
private theorem c_87 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (196608) (1015808) (65536) (32768) t_87 = true := combine_splitY2 (by decide) c_81 c_86
private def t_88 : TwoVarTree := .splitY3 t_66 t_87
private theorem c_88 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (196608) (983040) (65536) (65536) t_88 = true := combine_splitY3 (by decide) c_66 c_87

def s3_tree_121 : TwoVarTree := t_88
theorem s3_cert_121 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (196608) (983040) (65536) (65536) s3_tree_121 = true := c_88

end DualSmale
