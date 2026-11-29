import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨47,-119⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨49,-118⟩ 3))))
private theorem c_0 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (557056) (671744) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨19,-61⟩ 3) (.splitY3 (.leaf ⟨15,24⟩ ⟨1,-3⟩ ⟨212,-8⟩ 2) (.leaf ⟨8,18⟩ ⟨0,-3⟩ ⟨192,16⟩ 3))) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨20,-61⟩ 3) (.splitY3 (.leaf ⟨19,24⟩ ⟨1,-3⟩ ⟨216,-24⟩ 2) (.splitY2 (.leaf ⟨18,35⟩ ⟨0,0⟩ ⟨128,-8⟩ 8) (.leaf ⟨4,5⟩ ⟨0,-1⟩ ⟨80,0⟩ 3)))))
private theorem c_1 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (557056) (704512) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨23,41⟩ ⟨6,-14⟩ ⟨200,0⟩ 3) (.leaf ⟨16,29⟩ ⟨3,-13⟩ ⟨188,-2⟩ 4)) (.splitY3 (.leaf ⟨9,11⟩ ⟨1,-3⟩ ⟨150,-8⟩ 2) (.leaf ⟨9,14⟩ ⟨1,-3⟩ ⟨208,-4⟩ 2))) (.splitX3 (.splitY3 (.leaf ⟨12,29⟩ ⟨0,0⟩ ⟨64,0⟩ 2) (.leaf ⟨7,15⟩ ⟨2,-3⟩ ⟨188,6⟩ 3)) (.splitY3 (.leaf ⟨13,14⟩ ⟨1,-3⟩ ⟨212,-28⟩ 2) (.leafQ3 5))))
private theorem c_2 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (557056) (704512) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (557056) (704512) (32768) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (557056) (688128) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨27,29⟩ ⟨0,-4⟩ ⟨146,-32⟩ 2) (.splitY2 (.leaf ⟨27,41⟩ ⟨0,0⟩ ⟨144,-18⟩ 4) (.leaf ⟨16,27⟩ ⟨1,-4⟩ ⟨184,0⟩ 2))) (.splitY3 (.leaf ⟨22,33⟩ ⟨0,0⟩ ⟨136,-10⟩ 7) (.leafQ3 3)))
private theorem c_5 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (622592) (671744) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨9,12⟩ ⟨0,-1⟩ ⟨106,-2⟩ 3) (.leaf ⟨9,10⟩ ⟨0,-1⟩ ⟨128,0⟩ 6)) (.splitY3 (.leaf ⟨9,10⟩ ⟨0,-1⟩ ⟨104,0⟩ 3) (.leafQ3 3)))
private theorem c_6 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (622592) (671744) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (622592) (671744) (32768) (16384) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨18,20⟩ ⟨1,-4⟩ ⟨188,-28⟩ 2) (.leaf ⟨9,12⟩ ⟨-1,-4⟩ ⟨144,-6⟩ 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitX3 (.splitY3 (.leaf ⟨12,17⟩ ⟨0,-3⟩ ⟨144,0⟩ 2) (.leafQ3 7)) (.leafQ3 5)))
private theorem c_8 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (622592) (671744) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (622592) (671744) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 3)) (.leafQ3 4)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leaf ⟨9,10⟩ ⟨0,-1⟩ ⟨144,-8⟩ 4) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_10 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (622592) (704512) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_11 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (622592) (704512) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (622592) (704512) (32768) (16384) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY3 t_9 t_12
private theorem c_13 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (622592) (688128) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitX3 t_4 t_13
private theorem c_14 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (589824) (688128) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_4 c_13
private def t_15 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨51,-117⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨53,-116⟩ 2)))
private theorem c_15 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (557056) (671744) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨-9,-11⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨51,-117⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨27,-58⟩ 1) (.leaf ⟨9,10⟩ ⟨0,-1⟩ ⟨106,-14⟩ 6))))
private theorem c_16 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (557056) (671744) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (557056) (671744) (32768) (16384) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨26,57⟩ ⟨0,0⟩ ⟨162,-8⟩ 4) (.leaf ⟨4,5⟩ ⟨0,-1⟩ ⟨60,-4⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨9,10⟩ ⟨0,-1⟩ ⟨120,-16⟩ 3) (.leaf ⟨6,10⟩ ⟨0,-1⟩ ⟨112,0⟩ 3)) (.splitY2 (.leaf ⟨19,35⟩ ⟨0,0⟩ ⟨136,-12⟩ 8) (.leafQ3 3))))
private theorem c_18 : checkTwoVarTree true (-360448) (819200) (32768) (32768) (557056) (704512) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨27,58⟩ ⟨0,0⟩ ⟨178,-8⟩ 5) (.splitY2 (.leaf ⟨6,7⟩ ⟨0,-1⟩ ⟨82,-14⟩ 4) (.leaf ⟨15,36⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitY3 (.leaf ⟨6,10⟩ ⟨0,-1⟩ ⟨104,4⟩ 5) (.leaf ⟨19,36⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_19 : checkTwoVarTree true (-294912) (819200) (32768) (32768) (557056) (704512) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (557056) (704512) (32768) (16384) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨15,29⟩ ⟨3,-7⟩ ⟨176,0⟩ 3) (.leaf ⟨6,13⟩ ⟨1,-3⟩ ⟨184,16⟩ 3)) (.splitY3 (.leaf ⟨19,23⟩ ⟨0,-8⟩ ⟨200,-24⟩ 4) (.leafQ3 4)))
private theorem c_21 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (557056) (704512) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨16,35⟩ ⟨0,0⟩ ⟨128,-8⟩ 6) (.leaf ⟨8,10⟩ ⟨1,-3⟩ ⟨128,-16⟩ 2)) (.leaf ⟨15,37⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.leaf ⟨20,35⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 3)))
private theorem c_22 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (557056) (704512) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (557056) (704512) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (557056) (704512) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitY3 t_17 t_24
private theorem c_25 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (557056) (688128) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_17 c_24
private def t_26 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨9,12⟩ ⟨0,-1⟩ ⟨100,-2⟩ 2) (.leaf ⟨9,12⟩ ⟨0,-1⟩ ⟨126,0⟩ 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitX3 (.splitY3 (.leaf ⟨9,12⟩ ⟨0,-1⟩ ⟨98,-2⟩ 3) (.leaf ⟨9,10⟩ ⟨0,-1⟩ ⟨108,-8⟩ 3)) (.splitY3 (.leafQ3 3) .skip)))
private theorem c_26 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (622592) (671744) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨5,5⟩ ⟨0,-1⟩ ⟨52,-8⟩ 3) (.leafQ3 4)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leaf ⟨9,10⟩ ⟨0,-1⟩ ⟨120,-8⟩ 4) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_27 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (622592) (671744) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (622592) (671744) (32768) (16384) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨9,10⟩ ⟨0,-1⟩ ⟨144,0⟩ 4) (.leafQ3 3)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 4) .skip) .skip)) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_29 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (622592) (704512) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (622592) (688128) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX3 t_25 t_30
private theorem c_31 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (589824) (688128) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_25 c_30
private def t_32 : TwoVarTree := .splitX2 t_14 t_31
private theorem c_32 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (589824) (688128) (65536) (32768) t_32 = true := combine_splitX2 (by decide) c_14 c_31
private def t_33 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨-9,-26⟩ ⟨0,0⟩ 3) (.leaf ⟨96,-4⟩ ⟨-55,-46⟩ ⟨47,-81⟩ 5)) .skip) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨43,-121⟩ 2) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨49,-118⟩ 3) (.splitX2 (.leaf ⟨18,41⟩ ⟨12,-34⟩ ⟨38,4⟩ 2) (.leaf ⟨24,37⟩ ⟨6,-30⟩ ⟨38,-4⟩ 2)))))
private theorem c_33 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (557056) (671744) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨-126,87⟩ ⟨128,20⟩ ⟨18,91⟩ 2) (.leaf ⟨76,-4⟩ ⟨-47,-36⟩ ⟨19,-45⟩ 3)) .skip) (.splitY3 (.leaf ⟨5,9⟩ ⟨1,-5⟩ ⟨124,4⟩ 3) (.leafQ3 4)))
private theorem c_34 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (557056) (704512) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨52,-2⟩ ⟨-25,-19⟩ ⟨24,-61⟩ 3) (.leaf ⟨18,37⟩ ⟨11,-34⟩ ⟨38,0⟩ 3)) (.leaf ⟨7,12⟩ ⟨3,-6⟩ ⟨184,0⟩ 3)) (.splitY3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_35 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (557056) (704512) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (557056) (704512) (32768) (16384) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitY3 t_33 t_36
private theorem c_37 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (557056) (688128) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_33 c_36
private def t_38 : TwoVarTree := .skip
private theorem c_38 : checkTwoVarTree true (-458752) (1015808) (65536) (32768) (557056) (688128) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (557056) (688128) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨17,30⟩ ⟨5,-14⟩ ⟨176,4⟩ 3) (.leafQ3 3)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.leafQ3 3))) .skip)
private theorem c_40 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (622592) (671744) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip)
private theorem c_41 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (622592) (704512) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (622592) (688128) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX3 t_39 t_42
private theorem c_43 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (589824) (688128) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_39 c_42
private def t_44 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨45,-120⟩ 2) (.splitY3 (.leaf ⟨21,37⟩ ⟨7,-14⟩ ⟨128,0⟩ 4) (.leaf ⟨16,22⟩ ⟨3,-9⟩ ⟨200,-16⟩ 3))) (.splitX3 (.leaf ⟨128,0⟩ ⟨-16,-23⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨21,45⟩ ⟨8,-13⟩ ⟨144,0⟩ 5) (.leafQ3 7))))
private theorem c_44 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (557056) (671744) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-11,63⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨-8,-55⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨128,0⟩ ⟨-15,-117⟩ ⟨0,0⟩ 3) (.leaf ⟨28,45⟩ ⟨15,-44⟩ ⟨38,0⟩ 2))) .skip)
private theorem c_45 : checkTwoVarTree true (-360448) (1015808) (32768) (32768) (557056) (671744) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-19,127⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨64,0⟩ ⟨-13,-20⟩ ⟨0,0⟩ 2) (.leafQ3 5))) (.splitY3 (.leaf ⟨12,19⟩ ⟨5,-16⟩ ⟨38,0⟩ 3) (.leafQ3 3))) .skip)
private theorem c_46 : checkTwoVarTree true (-294912) (1015808) (32768) (32768) (557056) (671744) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (557056) (671744) (32768) (16384) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitY2 t_44 t_47
private theorem c_48 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (557056) (671744) (32768) (16384) t_48 = true := combine_splitY2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨42,-121⟩ 3) (.leafQ3 6)) (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitX3 (.splitY3 (.leaf ⟨15,36⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_49 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (557056) (704512) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨19,36⟩ ⟨17,-40⟩ ⟨38,0⟩ 2) (.leafQ3 7)) .skip) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leaf ⟨2,5⟩ ⟨2,-4⟩ ⟨112,12⟩ 3))) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.splitY2 (.leafQ3 2) .skip)) (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 4))))
private theorem c_50 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (557056) (704512) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (557056) (704512) (32768) (16384) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY3 t_48 t_51
private theorem c_52 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (557056) (688128) (32768) (32768) t_52 = true := combine_splitY3 (by decide) c_48 c_51
private def t_53 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 2)))
private theorem c_53 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (622592) (671744) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 2) .skip)) (.leafQ3 7)) (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_54 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (622592) (671744) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (622592) (671744) (32768) (16384) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_56 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (622592) (704512) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)) (.splitX3 (.leafQ3 4) (.leafQ3 2)))
private theorem c_57 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (622592) (704512) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (622592) (704512) (32768) (16384) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY3 t_55 t_58
private theorem c_59 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (622592) (688128) (32768) (32768) t_59 = true := combine_splitY3 (by decide) c_55 c_58
private def t_60 : TwoVarTree := .splitX3 t_52 t_59
private theorem c_60 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (589824) (688128) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_52 c_59
private def t_61 : TwoVarTree := .splitX2 t_43 t_60
private theorem c_61 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (589824) (688128) (65536) (32768) t_61 = true := combine_splitX2 (by decide) c_43 c_60
private def t_62 : TwoVarTree := .splitY2 t_32 t_61
private theorem c_62 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (589824) (688128) (65536) (32768) t_62 = true := combine_splitY2 (by decide) c_32 c_61
private def t_63 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨6,16⟩ ⟨0,-3⟩ ⟨212,24⟩ 5) (.leaf ⟨7,11⟩ ⟨0,-3⟩ ⟨204,-8⟩ 3)) (.splitY3 (.leaf ⟨7,14⟩ ⟨0,-3⟩ ⟨200,28⟩ 3) (.leafQ3 3)))
private theorem c_63 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (557056) (737280) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨12,15⟩ ⟨1,-2⟩ ⟨212,-24⟩ 3) (.leaf ⟨6,14⟩ ⟨1,-2⟩ ⟨200,20⟩ 3)) (.splitY2 (.leafQ3 6) (.leaf ⟨7,11⟩ ⟨1,-2⟩ ⟨200,-14⟩ 3))) (.splitY3 (.leaf ⟨17,36⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨9,13⟩ ⟨1,-2⟩ ⟨212,-4⟩ 3)))
private theorem c_64 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (557056) (737280) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (557056) (737280) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨11,33⟩ ⟨6,-10⟩ ⟨212,20⟩ 4) (.leaf ⟨7,7⟩ ⟨0,-3⟩ ⟨212,-28⟩ 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitX3 (.splitY3 (.leaf ⟨8,11⟩ ⟨2,-3⟩ ⟨208,8⟩ 3) (.leafQ3 3)) (.leafQ3 7)))
private theorem c_66 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (557056) (737280) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (557056) (737280) (32768) (16384) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨8,15⟩ ⟨1,-3⟩ ⟨218,-16⟩ 2) (.leaf ⟨8,12⟩ ⟨1,-3⟩ ⟨218,-22⟩ 2)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_68 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (557056) (770048) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.leafQ3 4) (.leafQ3 2)))
private theorem c_69 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (557056) (770048) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (557056) (770048) (32768) (16384) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY3 t_67 t_70
private theorem c_71 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (557056) (753664) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_67 c_70
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_72 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (622592) (737280) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.leafQ3 5) (.leafQ3 4)))
private theorem c_73 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (622592) (770048) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (622592) (753664) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX3 t_71 t_74
private theorem c_75 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (589824) (753664) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_71 c_74
private def t_76 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨4,11⟩ ⟨0,-1⟩ ⟨136,20⟩ 5) (.leaf ⟨6,11⟩ ⟨0,-1⟩ ⟨140,0⟩ 5)) (.leafQ3 6)) (.leaf ⟨6,19⟩ ⟨0,0⟩ ⟨64,0⟩ 7)) (.splitY3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_76 : checkTwoVarTree true (-360448) (819200) (32768) (32768) (557056) (737280) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 4)) (.leafQ3 7)) (.splitY3 (.leafQ3 4) .skip))
private theorem c_77 : checkTwoVarTree true (-294912) (819200) (32768) (32768) (557056) (737280) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (557056) (737280) (32768) (16384) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨13,38⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 3)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_79 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (557056) (737280) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (557056) (737280) (32768) (16384) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_81 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (557056) (770048) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (557056) (753664) (32768) (32768) t_82 = true := combine_splitY3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_83 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (622592) (753664) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (589824) (753664) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitX2 t_75 t_84
private theorem c_85 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (589824) (753664) (65536) (32768) t_85 = true := combine_splitX2 (by decide) c_75 c_84
private def t_86 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨6,18⟩ ⟨5,-14⟩ ⟨200,24⟩ 3) (.leaf ⟨4,5⟩ ⟨1,-5⟩ ⟨148,-2⟩ 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3))) .skip)
private theorem c_86 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (557056) (737280) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip)
private theorem c_87 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (557056) (770048) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (557056) (753664) (32768) (32768) t_88 = true := combine_splitY3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) .skip) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) .skip))
private theorem c_89 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (622592) (753664) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX3 t_88 t_89
private theorem c_90 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (589824) (753664) (65536) (32768) t_90 = true := combine_splitX3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.leafQ3 4) (.leafQ3 2)))
private theorem c_91 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (557056) (737280) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leaf ⟨3,6⟩ ⟨6,-6⟩ ⟨176,40⟩ 3)) (.splitY3 (.leaf ⟨3,14⟩ ⟨8,-10⟩ ⟨180,44⟩ 4) (.leafQ3 4))) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 4)) (.leafQ3 5)))
private theorem c_92 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (557056) (737280) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (557056) (737280) (32768) (16384) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_94 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (557056) (770048) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨4,5⟩ ⟨5,-8⟩ ⟨200,-4⟩ 3) (.leafQ3 4)) (.leafQ3 4)) (.splitX3 (.leafQ3 4) (.leafQ3 2)))
private theorem c_95 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (557056) (770048) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (557056) (770048) (32768) (16384) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitY3 t_93 t_96
private theorem c_97 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (557056) (753664) (32768) (32768) t_97 = true := combine_splitY3 (by decide) c_93 c_96
private def t_98 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 5)) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_98 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (622592) (737280) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4)))
private theorem c_99 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (622592) (770048) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (622592) (753664) (32768) (32768) t_100 = true := combine_splitY3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitX3 t_97 t_100
private theorem c_101 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (589824) (753664) (65536) (32768) t_101 = true := combine_splitX3 (by decide) c_97 c_100
private def t_102 : TwoVarTree := .splitX2 t_90 t_101
private theorem c_102 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (589824) (753664) (65536) (32768) t_102 = true := combine_splitX2 (by decide) c_90 c_101
private def t_103 : TwoVarTree := .splitY2 t_85 t_102
private theorem c_103 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (589824) (753664) (65536) (32768) t_103 = true := combine_splitY2 (by decide) c_85 c_102
private def t_104 : TwoVarTree := .splitY3 t_62 t_103
private theorem c_104 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (589824) (720896) (65536) (65536) t_104 = true := combine_splitY3 (by decide) c_62 c_103
private def t_105 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_105 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (688128) (671744) (32768) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.leafQ3 4) (.leafQ3 3)))
private theorem c_106 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (688128) (704512) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (688128) (688128) (32768) (32768) t_107 = true := combine_splitY3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.splitY2 (.leafQ3 3) (.leafQ3 2)))
private theorem c_108 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (753664) (688128) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (720896) (688128) (65536) (32768) t_109 = true := combine_splitX3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 5))) (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 3)))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 8)))
private theorem c_110 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (720896) (688128) (65536) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (720896) (688128) (65536) (32768) t_111 = true := combine_splitX2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 5)) .skip) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) .skip)) (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.splitY2 (.leafQ3 3) .skip)))
private theorem c_112 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (720896) (688128) (65536) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_113 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (688128) (671744) (32768) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4)))
private theorem c_114 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (688128) (704512) (32768) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitY3 t_113 t_114
private theorem c_115 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (688128) (688128) (32768) (32768) t_115 = true := combine_splitY3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 2) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_116 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (753664) (688128) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitX3 t_115 t_116
private theorem c_117 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (720896) (688128) (65536) (32768) t_117 = true := combine_splitX3 (by decide) c_115 c_116
private def t_118 : TwoVarTree := .splitX2 t_112 t_117
private theorem c_118 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (720896) (688128) (65536) (32768) t_118 = true := combine_splitX2 (by decide) c_112 c_117
private def t_119 : TwoVarTree := .splitY2 t_111 t_118
private theorem c_119 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (720896) (688128) (65536) (32768) t_119 = true := combine_splitY2 (by decide) c_111 c_118
private def t_120 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 8) (.leafQ3 3))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_120 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (720896) (753664) (65536) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) .skip) .skip)
private theorem c_121 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (720896) (753664) (65536) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitX2 t_120 t_121
private theorem c_122 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (720896) (753664) (65536) (32768) t_122 = true := combine_splitX2 (by decide) c_120 c_121
private def t_123 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) .skip) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip)) (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.splitY2 (.leafQ3 2) .skip)))
private theorem c_123 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (720896) (753664) (65536) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_124 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (688128) (753664) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 6))
private theorem c_125 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (753664) (753664) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX3 t_124 t_125
private theorem c_126 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (720896) (753664) (65536) (32768) t_126 = true := combine_splitX3 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitX2 t_123 t_126
private theorem c_127 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (720896) (753664) (65536) (32768) t_127 = true := combine_splitX2 (by decide) c_123 c_126
private def t_128 : TwoVarTree := .splitY2 t_122 t_127
private theorem c_128 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (720896) (753664) (65536) (32768) t_128 = true := combine_splitY2 (by decide) c_122 c_127
private def t_129 : TwoVarTree := .splitY3 t_119 t_128
private theorem c_129 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (720896) (720896) (65536) (65536) t_129 = true := combine_splitY3 (by decide) c_119 c_128
private def t_130 : TwoVarTree := .splitX3 t_104 t_129
private theorem c_130 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (655360) (720896) (131072) (65536) t_130 = true := combine_splitX3 (by decide) c_104 c_129

def s3_tree_152 : TwoVarTree := t_130
theorem s3_cert_152 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (655360) (720896) (131072) (65536) s3_tree_152 = true := c_130

end DualSmale
