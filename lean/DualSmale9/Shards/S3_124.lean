import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (327680) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_1 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (294912) (819200) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_2 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (360448) (802816) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,-128⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,-127⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,-128⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-127⟩ 4)))
private theorem c_3 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (360448) (835584) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨-5,92⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-127⟩ 2))) .skip) (.splitX3 (.leaf ⟨-3,93⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨78,0⟩ ⟨0,0⟩ ⟨18,-149⟩ 3) (.leaf ⟨80,16⟩ ⟨0,0⟩ ⟨42,-179⟩ 4))))
private theorem c_4 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (360448) (835584) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (360448) (835584) (32768) (16384) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (360448) (819200) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitX3 t_1 t_6
private theorem c_7 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (327680) (819200) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .splitX2 t_0 t_7
private theorem c_8 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (327680) (819200) (65536) (32768) t_8 = true := combine_splitX2 (by decide) c_0 c_7
private def t_9 : TwoVarTree := .skip
private theorem c_9 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (327680) (884736) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨14,0⟩ ⟨-4,0⟩ ⟨-7,-106⟩ 6) (.splitX2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,1⟩ 4) (.leafQ3 4))) (.leaf ⟨13,30⟩ ⟨0,0⟩ ⟨64,0⟩ 5)) (.splitY3 (.leaf ⟨3,63⟩ ⟨0,0⟩ ⟨122,-8⟩ 3) (.leaf ⟨2,65⟩ ⟨0,0⟩ ⟨148,-8⟩ 3)))
private theorem c_10 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (294912) (868352) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,-16⟩ 3) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,-16⟩ 4)) (.splitY3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨-1,-156⟩ 3) (.leaf ⟨3,65⟩ ⟨0,0⟩ ⟨148,-10⟩ 3)))
private theorem c_11 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (294912) (868352) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (294912) (868352) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨7,-98⟩ ⟨128,0⟩ 2) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,-16⟩ 2)) (.leaf ⟨0,0⟩ ⟨4,-65⟩ ⟨128,0⟩ 3))) .skip) (.splitY2 (.splitY3 (.leaf ⟨3,64⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,33⟩ ⟨0,0⟩ ⟨84,-8⟩ 4)) .skip))
private theorem c_13 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (294912) (868352) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,-16⟩ 4) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,-16⟩ 6)) (.splitY3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨-1,-184⟩ 3) (.leaf ⟨72,0⟩ ⟨0,0⟩ ⟨-13,-192⟩ 4)))
private theorem c_14 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (294912) (868352) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (294912) (868352) (32768) (16384) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (294912) (868352) (32768) (16384) t_16 = true := combine_splitY2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 4)) (.splitY3 (.leaf ⟨1,8⟩ ⟨1,-1⟩ ⟨176,-8⟩ 3) (.leafQ3 3)))
private theorem c_17 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (294912) (901120) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 8) (.leafQ3 3)) (.splitY3 (.leaf ⟨1,20⟩ ⟨0,-1⟩ ⟨140,-24⟩ 5) (.leafQ3 4)))
private theorem c_18 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (294912) (901120) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (294912) (901120) (32768) (16384) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 .skip (.leafQ3 4)) .skip) (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.splitY2 (.leaf ⟨3,13⟩ ⟨0,-1⟩ ⟨128,-60⟩ 5) .skip))) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨2,13⟩ ⟨1,-1⟩ ⟨176,-32⟩ 3)) (.leafQ3 5)) (.leafQ3 7)))
private theorem c_20 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (294912) (901120) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (294912) (901120) (32768) (16384) t_21 = true := combine_splitY2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY3 t_16 t_21
private theorem c_22 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (294912) (884736) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_16 c_21
private def t_23 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨20,0⟩ ⟨0,0⟩ ⟨1,-44⟩ 4) (.leaf ⟨3,20⟩ ⟨0,0⟩ ⟨52,-8⟩ 8)) (.splitY3 (.leaf ⟨1,16⟩ ⟨0,0⟩ ⟨36,-2⟩ 5) (.leaf ⟨0,7⟩ ⟨1,-1⟩ ⟨176,-6⟩ 4)))
private theorem c_23 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (360448) (868352) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-1,16⟩ ⟨0,0⟩ ⟨35,3⟩ 4) (.leaf ⟨-3,33⟩ ⟨0,0⟩ ⟨82,2⟩ 5)) (.splitY3 (.leaf ⟨3,32⟩ ⟨0,0⟩ ⟨72,-8⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨2,21⟩ ⟨0,-1⟩ ⟨126,-20⟩ 4) (.leaf ⟨3,23⟩ ⟨0,-1⟩ ⟨144,-24⟩ 4)) (.leafQ3 6))))
private theorem c_24 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (360448) (868352) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (360448) (868352) (32768) (16384) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨-6,65⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip) (.splitY2 (.leafQ3 3) .skip)) (.splitY3 (.splitY2 (.leaf ⟨4,49⟩ ⟨0,0⟩ ⟨122,-16⟩ 4) .skip) (.leafQ3 4)))
private theorem c_26 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (360448) (868352) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-4,49⟩ ⟨0,0⟩ ⟨126,10⟩ 5) (.leafQ3 7)) (.splitY3 (.splitY2 (.leaf ⟨3,23⟩ ⟨0,-1⟩ ⟨128,-20⟩ 7) (.leaf ⟨3,23⟩ ⟨0,-1⟩ ⟨132,-24⟩ 5)) (.leafQ3 5)))
private theorem c_27 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (360448) (868352) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (360448) (868352) (32768) (16384) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY2 t_25 t_28
private theorem c_29 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (360448) (868352) (32768) (16384) t_29 = true := combine_splitY2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 8) (.leafQ3 3)) (.splitY3 (.leafQ3 6) (.leafQ3 3)))
private theorem c_30 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (360448) (901120) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨132,60⟩ 4)) (.leaf ⟨3,3⟩ ⟨0,-1⟩ ⟨130,-72⟩ 4)) (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_31 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (360448) (901120) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (360448) (901120) (32768) (16384) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨-1,5⟩ ⟨0,-3⟩ ⟨210,-14⟩ 6)) (.leafQ3 5)) (.splitX3 (.leafQ3 8) (.leafQ3 5)))
private theorem c_33 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (360448) (901120) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (360448) (901120) (32768) (16384) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY3 t_29 t_34
private theorem c_35 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (360448) (884736) (32768) (32768) t_35 = true := combine_splitY3 (by decide) c_29 c_34
private def t_36 : TwoVarTree := .splitX3 t_22 t_35
private theorem c_36 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (327680) (884736) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_22 c_35
private def t_37 : TwoVarTree := .splitX2 t_9 t_36
private theorem c_37 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (327680) (884736) (65536) (32768) t_37 = true := combine_splitX2 (by decide) c_9 c_36
private def t_38 : TwoVarTree := .splitY3 t_8 t_37
private theorem c_38 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (327680) (851968) (65536) (65536) t_38 = true := combine_splitY3 (by decide) c_8 c_37
private def t_39 : TwoVarTree := .skip
private theorem c_39 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (327680) (851968) (65536) (65536) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .skip
private theorem c_40 : checkTwoVarTree true (-884736) (688128) (32768) (32768) (327680) (819200) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,-64⟩ 2)) (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-128⟩ 2)))) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨-4,0⟩ ⟨176,-20⟩ ⟨2,7⟩ 3) (.leaf ⟨0,0⟩ ⟨2,-93⟩ ⟨128,0⟩ 3))) .skip)))
private theorem c_41 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (294912) (819200) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨2,89⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨8,45⟩ ⟨0,0⟩ ⟨64,0⟩ 3))) (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨8,45⟩ ⟨0,0⟩ ⟨64,0⟩ 3)) .skip)))
private theorem c_42 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (360448) (802816) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-2,63⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨-3,65⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨4,31⟩ ⟨0,0⟩ ⟨68,-2⟩ 3) (.leaf ⟨3,32⟩ ⟨0,0⟩ ⟨82,-8⟩ 4)) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,128⟩ 4) (.leaf ⟨2,5⟩ ⟨1,-2⟩ ⟨214,-56⟩ 3)))))
private theorem c_43 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (360448) (835584) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (360448) (819200) (32768) (32768) t_44 = true := combine_splitY3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX3 t_41 t_44
private theorem c_45 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (327680) (819200) (65536) (32768) t_45 = true := combine_splitX3 (by decide) c_41 c_44
private def t_46 : TwoVarTree := .splitX2 t_40 t_45
private theorem c_46 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (327680) (819200) (65536) (32768) t_46 = true := combine_splitX2 (by decide) c_40 c_45
private def t_47 : TwoVarTree := .skip
private theorem c_47 : checkTwoVarTree true (-851968) (753664) (65536) (32768) (327680) (819200) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (327680) (819200) (65536) (32768) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .skip
private theorem c_49 : checkTwoVarTree true (-884736) (688128) (32768) (32768) (294912) (884736) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-128⟩ 7)) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨11,-79⟩ ⟨152,8⟩ 3) (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨-1,106⟩ 4)))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨36,0⟩ ⟨0,0⟩ ⟨0,-95⟩ 3) (.leaf ⟨2,3⟩ ⟨1,-2⟩ ⟨212,-84⟩ 3))) (.splitY3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨5,-71⟩ ⟨152,14⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨-20,175⟩ 5)))))
private theorem c_50 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (294912) (868352) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,-65⟩ ⟨128,0⟩ 7))) (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.leafQ3 5)))) (.splitY3 (.leaf ⟨3,11⟩ ⟨0,-1⟩ ⟨126,-54⟩ 4) (.leaf ⟨2,13⟩ ⟨0,-1⟩ ⟨152,-48⟩ 4)))
private theorem c_51 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (294912) (901120) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (294912) (884736) (32768) (32768) t_52 = true := combine_splitY3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitX2 t_49 t_52
private theorem c_53 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (294912) (884736) (32768) (32768) t_53 = true := combine_splitX2 (by decide) c_49 c_52
private def t_54 : TwoVarTree := .skip
private theorem c_54 : checkTwoVarTree true (-851968) (753664) (65536) (32768) (294912) (884736) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (294912) (884736) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨7,40⟩ ⟨0,0⟩ ⟨118,-20⟩ 4) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨-3,-50⟩ ⟨138,0⟩ 5))) (.splitY2 (.leafQ3 3) (.splitX2 .skip (.leaf ⟨5,13⟩ ⟨0,-1⟩ ⟨136,-56⟩ 3)))) (.splitY3 (.leafQ3 6) (.leaf ⟨2,1⟩ ⟨0,-4⟩ ⟨202,-12⟩ 5)))) .skip)
private theorem c_56 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (360448) (868352) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨4,13⟩ ⟨0,-1⟩ ⟨144,-60⟩ 4) (.leaf ⟨3,13⟩ ⟨0,-1⟩ ⟨160,-58⟩ 4)) (.leafQ3 5))) .skip)
private theorem c_57 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (360448) (901120) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (360448) (884736) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX3 t_55 t_58
private theorem c_59 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (327680) (884736) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_55 c_58
private def t_60 : TwoVarTree := .splitY3 t_48 t_59
private theorem c_60 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (327680) (851968) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_48 c_59
private def t_61 : TwoVarTree := .splitX2 t_39 t_60
private theorem c_61 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (327680) (851968) (65536) (65536) t_61 = true := combine_splitX2 (by decide) c_39 c_60
private def t_62 : TwoVarTree := .splitY2 t_38 t_61
private theorem c_62 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (327680) (851968) (65536) (65536) t_62 = true := combine_splitY2 (by decide) c_38 c_61
private def t_63 : TwoVarTree := .skip
private theorem c_63 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (458752) (819200) (65536) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨10,-63⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,-124⟩ 3)) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨11,-63⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,-125⟩ 3)))
private theorem c_64 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (425984) (802816) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,44⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.leaf ⟨17,89⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) .skip) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨11,-63⟩ 3) (.splitY3 (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨35,-165⟩ 3) (.leaf ⟨11,61⟩ ⟨0,0⟩ ⟨124,-10⟩ 4))))
private theorem c_65 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (425984) (802816) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (425984) (802816) (32768) (16384) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨19,-151⟩ 4) (.leaf ⟨-1,63⟩ ⟨0,0⟩ ⟨136,6⟩ 5)) (.splitY3 (.leaf ⟨8,61⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨6,63⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨0,31⟩ ⟨0,0⟩ ⟨64,0⟩ 6) (.leaf ⟨-1,32⟩ ⟨0,0⟩ ⟨70,4⟩ 6)) (.splitY3 (.leaf ⟨5,31⟩ ⟨0,0⟩ ⟨64,-6⟩ 5) (.leaf ⟨1,8⟩ ⟨0,0⟩ ⟨16,0⟩ 4))))
private theorem c_67 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (425984) (835584) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨-1,31⟩ ⟨0,0⟩ ⟨64,8⟩ 3) (.leaf ⟨9,38⟩ ⟨0,-1⟩ ⟨136,-32⟩ 6)) .skip) (.splitY3 (.leaf ⟨8,63⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨2,7⟩ ⟨1,-1⟩ ⟨172,-28⟩ 5)))
private theorem c_68 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (425984) (835584) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,63⟩ ⟨0,0⟩ ⟨138,8⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨3,38⟩ ⟨0,-1⟩ ⟨134,-10⟩ 4) (.leaf ⟨1,38⟩ ⟨0,-1⟩ ⟨140,-4⟩ 4)) (.splitX2 (.leaf ⟨-7,38⟩ ⟨0,-1⟩ ⟨120,16⟩ 4) (.leaf ⟨-5,39⟩ ⟨0,-1⟩ ⟨140,14⟩ 4)))) (.splitY3 (.leaf ⟨9,63⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨2,7⟩ ⟨1,-1⟩ ⟨188,-10⟩ 6)))
private theorem c_69 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (425984) (835584) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (425984) (835584) (32768) (16384) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY2 t_67 t_70
private theorem c_71 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (425984) (835584) (32768) (16384) t_71 = true := combine_splitY2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := .splitY3 t_66 t_71
private theorem c_72 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (425984) (819200) (32768) (32768) t_72 = true := combine_splitY3 (by decide) c_66 c_71
private def t_73 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨7,19⟩ ⟨0,0⟩ ⟨36,-6⟩ 4) (.leaf ⟨3,60⟩ ⟨0,0⟩ ⟨120,4⟩ 5)) (.splitY3 (.leaf ⟨13,60⟩ ⟨0,0⟩ ⟨120,-14⟩ 5) (.leaf ⟨5,31⟩ ⟨0,0⟩ ⟨64,0⟩ 5))) (.splitX3 (.splitY3 (.leaf ⟨-1,76⟩ ⟨0,0⟩ ⟨134,24⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,-128⟩ 3)) (.splitY3 (.leaf ⟨7,30⟩ ⟨0,0⟩ ⟨62,-4⟩ 7) (.leaf ⟨6,31⟩ ⟨0,0⟩ ⟨64,0⟩ 5))))
private theorem c_73 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (491520) (802816) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨3,61⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨19,61⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨12,61⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨150,0⟩ 3) (.leaf ⟨2,3⟩ ⟨1,-1⟩ ⟨146,24⟩ 3))) .skip)))
private theorem c_74 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (491520) (802816) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨4,61⟩ ⟨0,0⟩ ⟨128,12⟩ 6) (.leaf ⟨20,61⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨14,61⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.leaf ⟨5,8⟩ ⟨1,-1⟩ ⟨194,-12⟩ 6) (.leaf ⟨7,8⟩ ⟨1,-1⟩ ⟨200,-40⟩ 4))))
private theorem c_75 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (491520) (802816) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (491520) (802816) (32768) (16384) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitY2 t_73 t_76
private theorem c_77 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (491520) (802816) (32768) (16384) t_77 = true := combine_splitY2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨17,62⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨130,6⟩ 6)) (.splitY3 (.leaf ⟨3,9⟩ ⟨1,0⟩ ⟨166,28⟩ 6) (.splitY2 (.splitX2 (.leafQ3 6) (.leaf ⟨2,3⟩ ⟨1,-1⟩ ⟨168,16⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨144,16⟩ 4) (.leafQ3 3)))))
private theorem c_78 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (491520) (835584) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY3 (.leaf ⟨9,31⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨210,0⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨164,32⟩ 3)) (.leaf ⟨5,3⟩ ⟨0,-1⟩ ⟨104,-56⟩ 4)) (.splitX2 (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨202,2⟩ 4) (.splitX3 (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨182,40⟩ 3) (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨176,48⟩ 3)))))
private theorem c_79 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (475136) (835584) (16384) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY3 (.leaf ⟨6,15⟩ ⟨1,0⟩ ⟨196,4⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-2⟩ ⟨128,0⟩ 4) (.leaf ⟨0,4⟩ ⟨1,-1⟩ ⟨174,56⟩ 7)) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨1,-2⟩ ⟨128,0⟩ 5))))
private theorem c_80 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (507904) (835584) (16384) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (491520) (835584) (32768) (16384) t_81 = true := combine_splitX3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX2 t_78 t_81
private theorem c_82 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (491520) (835584) (32768) (16384) t_82 = true := combine_splitX2 (by decide) c_78 c_81
private def t_83 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨3,3⟩ ⟨1,-1⟩ ⟨154,-38⟩ 4) (.splitY2 (.splitX2 .skip (.leafQ3 4)) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 4)) .skip) (.leaf ⟨2,3⟩ ⟨1,-1⟩ ⟨154,-6⟩ 3)))
private theorem c_83 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (491520) (835584) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨11,30⟩ ⟨0,-1⟩ ⟨144,-54⟩ 5) (.splitX3 (.leaf ⟨5,3⟩ ⟨0,-1⟩ ⟨106,-72⟩ 2) (.leaf ⟨2,5⟩ ⟨1,-2⟩ ⟨194,32⟩ 3))) (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨138,8⟩ 3) (.leafQ3 5))) (.splitY2 (.splitX2 (.leaf ⟨2,10⟩ ⟨1,0⟩ ⟨160,14⟩ 3) (.leaf ⟨2,5⟩ ⟨0,-1⟩ ⟨84,-16⟩ 6)) (.leafQ3 4)))
private theorem c_84 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (475136) (835584) (16384) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨2,5⟩ ⟨1,-1⟩ ⟨188,16⟩ 5) (.leafQ3 5)) (.splitY2 (.leafQ3 4) (.leaf ⟨2,5⟩ ⟨1,-1⟩ ⟨154,10⟩ 2)))
private theorem c_85 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (507904) (835584) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (491520) (835584) (32768) (16384) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitX2 t_83 t_86
private theorem c_87 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (491520) (835584) (32768) (16384) t_87 = true := combine_splitX2 (by decide) c_83 c_86
private def t_88 : TwoVarTree := .splitY2 t_82 t_87
private theorem c_88 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (491520) (835584) (32768) (16384) t_88 = true := combine_splitY2 (by decide) c_82 c_87
private def t_89 : TwoVarTree := .splitY3 t_77 t_88
private theorem c_89 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (491520) (819200) (32768) (32768) t_89 = true := combine_splitY3 (by decide) c_77 c_88
private def t_90 : TwoVarTree := .splitX3 t_72 t_89
private theorem c_90 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (458752) (819200) (65536) (32768) t_90 = true := combine_splitX3 (by decide) c_72 c_89
private def t_91 : TwoVarTree := .splitX2 t_63 t_90
private theorem c_91 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (458752) (819200) (65536) (32768) t_91 = true := combine_splitX2 (by decide) c_63 c_90
private def t_92 : TwoVarTree := .skip
private theorem c_92 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (458752) (819200) (65536) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY2 (.leaf ⟨3,91⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-4,57⟩ 3) (.leaf ⟨2,63⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))) (.splitY3 (.leaf ⟨13,60⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨11,62⟩ ⟨0,0⟩ ⟨148,-18⟩ 6))))
private theorem c_93 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (425984) (802816) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨154,-14⟩ 3) (.leaf ⟨5,19⟩ ⟨0,-1⟩ ⟨108,-26⟩ 7)) (.splitY2 (.leafQ3 5) (.leafQ3 3))) (.splitY3 (.splitY2 (.leaf ⟨5,6⟩ ⟨1,-1⟩ ⟨168,-56⟩ 4) (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨218,-44⟩ 5)) (.splitY2 (.leafQ3 4) (.leafQ3 3)))))
private theorem c_94 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (425984) (835584) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (425984) (819200) (32768) (32768) t_95 = true := combine_splitY3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .skip
private theorem c_96 : checkTwoVarTree true (-851968) (753664) (65536) (32768) (425984) (819200) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (425984) (819200) (32768) (32768) t_97 = true := combine_splitY2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨21,61⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.splitX2 .skip (.leaf ⟨4,37⟩ ⟨0,-1⟩ ⟨142,-12⟩ 6)) (.splitX2 .skip (.leaf ⟨6,19⟩ ⟨0,-1⟩ ⟨120,-36⟩ 5)))) (.splitY3 (.splitY2 (.leaf ⟨13,62⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 .skip (.leaf ⟨2,3⟩ ⟨1,-1⟩ ⟨154,6⟩ 3))) (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.leafQ3 4))))) .skip)
private theorem c_98 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (491520) (802816) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.leafQ3 4)) (.leafQ3 4)) (.splitY3 (.leafQ3 5) (.leaf ⟨4,3⟩ ⟨0,-1⟩ ⟨118,-84⟩ 5)))) .skip)
private theorem c_99 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (491520) (835584) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (491520) (819200) (32768) (32768) t_100 = true := combine_splitY3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitX3 t_97 t_100
private theorem c_101 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (458752) (819200) (65536) (32768) t_101 = true := combine_splitX3 (by decide) c_97 c_100
private def t_102 : TwoVarTree := .splitX2 t_92 t_101
private theorem c_102 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (458752) (819200) (65536) (32768) t_102 = true := combine_splitX2 (by decide) c_92 c_101
private def t_103 : TwoVarTree := .splitY2 t_91 t_102
private theorem c_103 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (458752) (819200) (65536) (32768) t_103 = true := combine_splitY2 (by decide) c_91 c_102
private def t_104 : TwoVarTree := .skip
private theorem c_104 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (458752) (884736) (65536) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨2,6⟩ ⟨1,-1⟩ ⟨158,0⟩ 3) (.leaf ⟨8,39⟩ ⟨0,-1⟩ ⟨148,-40⟩ 4)) (.splitX2 (.leaf ⟨0,23⟩ ⟨1,-1⟩ ⟨206,8⟩ 4) (.leaf ⟨2,37⟩ ⟨0,-1⟩ ⟨138,-18⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨1,39⟩ ⟨0,-1⟩ ⟨148,-24⟩ 6) (.leafQ3 4)) (.leafQ3 4)))
private theorem c_105 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (409600) (868352) (16384) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitY3 (.leaf ⟨3,7⟩ ⟨1,0⟩ ⟨154,8⟩ 5) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨146,22⟩ 4) (.leafQ3 3)))
private theorem c_106 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (442368) (868352) (16384) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (425984) (868352) (32768) (16384) t_107 = true := combine_splitX3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨2,37⟩ ⟨0,-1⟩ ⟨134,-12⟩ 5) (.leaf ⟨1,39⟩ ⟨0,-1⟩ ⟨148,-8⟩ 4)) (.splitX2 (.leaf ⟨0,39⟩ ⟨0,-1⟩ ⟨148,-10⟩ 4) (.leaf ⟨1,4⟩ ⟨0,-1⟩ ⟨84,-16⟩ 4))) (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 4)) (.leafQ3 4)))
private theorem c_108 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (409600) (868352) (16384) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitY3 (.leaf ⟨2,9⟩ ⟨1,0⟩ ⟨164,26⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨192,34⟩ 4) (.leafQ3 3)) (.leaf ⟨0,5⟩ ⟨1,-1⟩ ⟨196,40⟩ 4)))
private theorem c_109 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (442368) (868352) (16384) (16384) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX3 t_108 t_109
private theorem c_110 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (425984) (868352) (32768) (16384) t_110 = true := combine_splitX3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitX2 t_107 t_110
private theorem c_111 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (425984) (868352) (32768) (16384) t_111 = true := combine_splitX2 (by decide) c_107 c_110
private def t_112 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 6) .skip) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.leafQ3 3)))
private theorem c_112 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (425984) (868352) (32768) (16384) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨-2,39⟩ ⟨0,-1⟩ ⟨160,-6⟩ 5) (.leaf ⟨0,2⟩ ⟨3,-5⟩ ⟨218,90⟩ 3)) (.leafQ3 4)) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_113 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (425984) (868352) (32768) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX2 t_112 t_113
private theorem c_114 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (425984) (868352) (32768) (16384) t_114 = true := combine_splitX2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitY2 t_111 t_114
private theorem c_115 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (425984) (868352) (32768) (16384) t_115 = true := combine_splitY2 (by decide) c_111 c_114
private def t_116 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨3,3⟩ ⟨0,-1⟩ ⟨120,-78⟩ 4)) (.splitY3 (.leaf ⟨0,7⟩ ⟨1,0⟩ ⟨172,48⟩ 3) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 6) (.leaf ⟨3,5⟩ ⟨0,-1⟩ ⟨148,-64⟩ 5)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_116 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (425984) (901120) (32768) (16384) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.leafQ3 4) (.leafQ3 4)))
private theorem c_117 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (425984) (901120) (32768) (16384) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitY2 t_116 t_117
private theorem c_118 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (425984) (901120) (32768) (16384) t_118 = true := combine_splitY2 (by decide) c_116 c_117
private def t_119 : TwoVarTree := .splitY3 t_115 t_118
private theorem c_119 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (425984) (884736) (32768) (32768) t_119 = true := combine_splitY3 (by decide) c_115 c_118
private def t_120 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,1⟩ ⟨2,-3⟩ ⟨188,26⟩ 8) (.leaf ⟨0,2⟩ ⟨2,-3⟩ ⟨146,26⟩ 3)) (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨160,16⟩ 4)) (.leaf ⟨7,7⟩ ⟨1,0⟩ ⟨180,-48⟩ 3)))
private theorem c_120 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (491520) (868352) (32768) (16384) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨4,9⟩ ⟨1,0⟩ ⟨162,22⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-2⟩ ⟨128,0⟩ 5)) (.leaf ⟨2,6⟩ ⟨1,-1⟩ ⟨192,48⟩ 7)) (.splitY2 (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨218,42⟩ 5) (.leaf ⟨4,7⟩ ⟨1,0⟩ ⟨184,16⟩ 3))) (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 3)) (.leaf ⟨2,4⟩ ⟨1,-1⟩ ⟨218,54⟩ 6)))
private theorem c_121 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (491520) (868352) (32768) (16384) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitX2 t_120 t_121
private theorem c_122 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (491520) (868352) (32768) (16384) t_122 = true := combine_splitX2 (by decide) c_120 c_121
private def t_123 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 6)) (.splitX3 (.splitY3 (.leafQ3 5) (.leaf ⟨4,3⟩ ⟨0,-1⟩ ⟨132,-80⟩ 4)) (.leafQ3 8)))
private theorem c_123 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (491520) (868352) (32768) (16384) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY2 t_122 t_123
private theorem c_124 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (491520) (868352) (32768) (16384) t_124 = true := combine_splitY2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 3)) (.splitX3 (.splitY3 (.leaf ⟨2,9⟩ ⟨1,0⟩ ⟨204,26⟩ 3) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_125 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (491520) (901120) (32768) (16384) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_126 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (491520) (901120) (32768) (16384) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitY2 t_125 t_126
private theorem c_127 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (491520) (901120) (32768) (16384) t_127 = true := combine_splitY2 (by decide) c_125 c_126
private def t_128 : TwoVarTree := .splitY3 t_124 t_127
private theorem c_128 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (491520) (884736) (32768) (32768) t_128 = true := combine_splitY3 (by decide) c_124 c_127
private def t_129 : TwoVarTree := .splitX3 t_119 t_128
private theorem c_129 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (458752) (884736) (65536) (32768) t_129 = true := combine_splitX3 (by decide) c_119 c_128
private def t_130 : TwoVarTree := .splitX2 t_104 t_129
private theorem c_130 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (458752) (884736) (65536) (32768) t_130 = true := combine_splitX2 (by decide) c_104 c_129
private def t_131 : TwoVarTree := .skip
private theorem c_131 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (458752) (884736) (65536) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨4,7⟩ ⟨0,-1⟩ ⟨126,-62⟩ 5)) (.splitY3 (.leaf ⟨2,7⟩ ⟨1,-1⟩ ⟨204,-8⟩ 4) (.leaf ⟨1,9⟩ ⟨0,-2⟩ ⟨154,-16⟩ 4)))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 3))) .skip))
private theorem c_132 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (425984) (884736) (32768) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 4) (.leafQ3 3))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 2))) .skip))
private theorem c_133 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (491520) (884736) (32768) (32768) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := .splitX3 t_132 t_133
private theorem c_134 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (458752) (884736) (65536) (32768) t_134 = true := combine_splitX3 (by decide) c_132 c_133
private def t_135 : TwoVarTree := .splitX2 t_131 t_134
private theorem c_135 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (458752) (884736) (65536) (32768) t_135 = true := combine_splitX2 (by decide) c_131 c_134
private def t_136 : TwoVarTree := .splitY2 t_130 t_135
private theorem c_136 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (458752) (884736) (65536) (32768) t_136 = true := combine_splitY2 (by decide) c_130 c_135
private def t_137 : TwoVarTree := .splitY3 t_103 t_136
private theorem c_137 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (458752) (851968) (65536) (65536) t_137 = true := combine_splitY3 (by decide) c_103 c_136
private def t_138 : TwoVarTree := .splitX3 t_62 t_137
private theorem c_138 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (393216) (851968) (131072) (65536) t_138 = true := combine_splitX3 (by decide) c_62 c_137

def s3_tree_124 : TwoVarTree := t_138
theorem s3_cert_124 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (393216) (851968) (131072) (65536) s3_tree_124 = true := c_138

end DualSmale
