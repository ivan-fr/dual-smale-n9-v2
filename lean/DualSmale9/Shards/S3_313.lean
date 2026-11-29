import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,10⟩ ⟨218,18⟩ ⟨1,-3⟩ 4) (.leaf ⟨1,10⟩ ⟨212,74⟩ ⟨1,-3⟩ 2)) (.leaf ⟨5,9⟩ ⟨218,-4⟩ ⟨1,-2⟩ 3)) (.splitX2 (.leaf ⟨6,7⟩ ⟨212,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 3)))
private theorem c_0 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-458752) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨2,5⟩ ⟨216,26⟩ ⟨0,-3⟩ 3)) .skip) (.splitY2 (.leaf ⟨1,10⟩ ⟨218,38⟩ ⟨2,-3⟩ 3) (.leaf ⟨2,4⟩ ⟨212,12⟩ ⟨1,-2⟩ 4))) (.splitY2 (.leaf ⟨2,7⟩ ⟨218,64⟩ ⟨0,-4⟩ 4) (.leaf ⟨1,6⟩ ⟨212,68⟩ ⟨1,-2⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,6⟩ ⟨212,52⟩ ⟨1,-3⟩ 2)))))
private theorem c_1 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-491520) (884736) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,4⟩ ⟨154,32⟩ ⟨1,-2⟩ 3) (.splitX3 .skip (.leaf ⟨2,3⟩ ⟨108,0⟩ ⟨0,-2⟩ 3))) (.splitY3 (.leaf ⟨2,4⟩ ⟨212,16⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨3,6⟩ ⟨218,24⟩ ⟨2,-3⟩ 3) (.leaf ⟨2,5⟩ ⟨216,16⟩ ⟨2,-3⟩ 3))))
private theorem c_2 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-425984) (884736) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,5⟩ ⟨212,-40⟩ ⟨1,-2⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨2,4⟩ ⟨212,40⟩ ⟨0,-3⟩ 3) (.leaf ⟨3,3⟩ ⟨212,-16⟩ ⟨1,-2⟩ 2)) (.leaf ⟨5,6⟩ ⟨214,-48⟩ ⟨1,-3⟩ 2))) (.leaf ⟨1,2⟩ ⟨107,16⟩ ⟨0,-1⟩ 6))
private theorem c_3 : checkTwoVarTree true (573440) (802816) (16384) (16384) (-425984) (884736) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-425984) (884736) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-458752) (884736) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitY3 t_0 t_5
private theorem c_6 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-458752) (851968) (65536) (65536) t_6 = true := combine_splitY3 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨4,6⟩ ⟨218,-16⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨208,-64⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨184,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨4,3⟩ ⟨200,-60⟩ ⟨0,0⟩ 2)))
private theorem c_7 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-458752) (819200) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,4⟩ ⟨152,32⟩ ⟨1,-1⟩ 6) (.leaf ⟨4,3⟩ ⟨212,-56⟩ ⟨1,-2⟩ 3)) (.splitX3 .skip (.leaf ⟨0,3⟩ ⟨154,58⟩ ⟨1,-3⟩ 3))) (.leaf ⟨1,3⟩ ⟨218,6⟩ ⟨1,-3⟩ 7)) (.splitY2 (.leaf ⟨1,4⟩ ⟨212,60⟩ ⟨1,-2⟩ 4) (.leaf ⟨2,4⟩ ⟨214,64⟩ ⟨1,-2⟩ 3)))
private theorem c_8 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-491520) (884736) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,-32⟩ ⟨0,-1⟩ 4) (.leaf ⟨2,5⟩ ⟨214,8⟩ ⟨1,-3⟩ 3)) (.leaf ⟨4,3⟩ ⟨212,-56⟩ ⟨0,-3⟩ 3)) (.splitY2 (.leaf ⟨2,4⟩ ⟨212,16⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨1,-1⟩ 4)))
private theorem c_9 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-425984) (884736) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-458752) (884736) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY3 t_7 t_10
private theorem c_11 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-458752) (851968) (65536) (65536) t_11 = true := combine_splitY3 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .splitY2 t_6 t_11
private theorem c_12 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-458752) (851968) (65536) (65536) t_12 = true := combine_splitY2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,-64⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨0,-1⟩ 2)) (.splitX2 (.leaf ⟨4,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_13 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-458752) (819200) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,3⟩ ⟨214,-32⟩ ⟨-1,-2⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨1,5⟩ ⟨214,44⟩ ⟨0,-2⟩ 3)) (.leaf ⟨2,5⟩ ⟨216,32⟩ ⟨0,-2⟩ 4))) (.leaf ⟨2,3⟩ ⟨214,12⟩ ⟨0,-2⟩ 6)) (.leaf ⟨3,5⟩ ⟨150,-4⟩ ⟨0,-2⟩ 4)) (.splitX2 (.leaf ⟨2,8⟩ ⟨212,72⟩ ⟨1,-2⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 2))))
private theorem c_14 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-458752) (884736) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-458752) (851968) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨208,-72⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨2,4⟩ ⟨212,48⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-48⟩ ⟨0,-1⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,-72⟩ ⟨0,-1⟩ 4) (.leaf ⟨3,3⟩ ⟨200,-24⟩ ⟨0,0⟩ 3))))
private theorem c_16 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-458752) (851968) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-458752) (851968) (65536) (65536) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX2 t_12 t_17
private theorem c_18 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-458752) (851968) (65536) (65536) t_18 = true := combine_splitX2 (by decide) c_12 c_17
private def t_19 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨6,7⟩ ⟨182,-24⟩ ⟨0,0⟩ 4) (.leaf ⟨4,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,6⟩ ⟨200,-28⟩ ⟨0,0⟩ 4))
private theorem c_19 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-327680) (819200) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,5⟩ ⟨192,-28⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,7⟩ ⟨208,72⟩ ⟨2,-3⟩ 5)) (.splitY3 (.leaf ⟨0,0⟩ ⟨112,-72⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨4,5⟩ ⟨212,-20⟩ ⟨2,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨176,-16⟩ ⟨1,-2⟩ 3)))) (.splitY2 (.leaf ⟨7,5⟩ ⟨214,-68⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨176,-72⟩ ⟨0,-1⟩ 4)))
private theorem c_20 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-360448) (884736) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨112,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨3,5⟩ ⟨168,0⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,0⟩ ⟨96,-40⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 6))
private theorem c_21 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-294912) (884736) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-327680) (884736) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY3 t_19 t_22
private theorem c_23 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-327680) (851968) (65536) (65536) t_23 = true := combine_splitY3 (by decide) c_19 c_22
private def t_24 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨5,5⟩ ⟨200,-56⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨112,-40⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨184,-32⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,0⟩ ⟨192,-64⟩ ⟨1,-2⟩ 4)) (.splitX2 (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 4) (.leaf ⟨4,3⟩ ⟨200,-60⟩ ⟨0,0⟩ 2))))
private theorem c_24 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-327680) (851968) (65536) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-327680) (851968) (65536) (65536) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,6⟩ ⟨140,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨3,5⟩ ⟨176,48⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨4,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨5,4⟩ ⟨200,-56⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨4,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 5) (.leaf ⟨4,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 2))))
private theorem c_26 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-327680) (851968) (65536) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-327680) (851968) (65536) (65536) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX3 t_18 t_27
private theorem c_28 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-393216) (851968) (131072) (65536) t_28 = true := combine_splitX3 (by decide) c_18 c_27
private def t_29 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,3⟩ ⟨178,-32⟩ ⟨0,-2⟩ 4)))) .skip)
private theorem c_29 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-491520) (950272) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨2,5⟩ ⟨214,42⟩ ⟨2,-2⟩ 3) (.leaf ⟨3,4⟩ ⟨218,28⟩ ⟨2,-3⟩ 2))))) (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨2,3⟩ ⟨216,-12⟩ ⟨2,-3⟩ 2))) (.splitX3 (.leaf ⟨1,3⟩ ⟨186,10⟩ ⟨2,-2⟩ 6) (.leaf ⟨2,4⟩ ⟨214,24⟩ ⟨1,-3⟩ 3))) (.splitY2 (.leaf ⟨1,3⟩ ⟨152,-20⟩ ⟨0,-2⟩ 3) (.leaf ⟨3,4⟩ ⟨194,-30⟩ ⟨0,-1⟩ 5)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨214,48⟩ ⟨3,-3⟩ 2))))))
private theorem c_30 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-425984) (950272) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-458752) (950272) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .skip
private theorem c_32 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-458752) (1015808) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-458752) (983040) (65536) (65536) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,4⟩ ⟨214,-28⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨4,4⟩ ⟨218,-28⟩ ⟨-1,-3⟩ 4) (.leaf ⟨1,2⟩ ⟨148,16⟩ ⟨0,-1⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,5⟩ ⟨214,-10⟩ ⟨0,-3⟩ 3) .skip) (.splitY3 (.leaf ⟨1,2⟩ ⟨150,32⟩ ⟨1,-2⟩ 6) (.leaf ⟨3,3⟩ ⟨214,-24⟩ ⟨0,-3⟩ 4))) (.splitY2 (.leaf ⟨2,6⟩ ⟨214,48⟩ ⟨1,-2⟩ 2) (.leaf ⟨1,2⟩ ⟨148,0⟩ ⟨0,-1⟩ 2)))) .skip)
private theorem c_34 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-458752) (983040) (65536) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨148,0⟩ ⟨0,-1⟩ 7) (.leaf ⟨1,1⟩ ⟨76,-16⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨2,4⟩ ⟨212,16⟩ ⟨1,-1⟩ 3) (.leaf ⟨3,2⟩ ⟨212,-48⟩ ⟨0,-1⟩ 2)) (.leaf ⟨3,3⟩ ⟨200,-24⟩ ⟨0,0⟩ 4))) .skip)
private theorem c_35 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-458752) (983040) (65536) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-458752) (983040) (65536) (65536) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX2 t_33 t_36
private theorem c_37 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-458752) (983040) (65536) (65536) t_37 = true := combine_splitX2 (by decide) c_33 c_36
private def t_38 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨218,76⟩ ⟨4,-3⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨3,3⟩ ⟨214,-44⟩ ⟨0,-3⟩ 3)) (.splitX2 (.leaf ⟨4,5⟩ ⟨198,-22⟩ ⟨2,-5⟩ 2) (.leaf ⟨4,3⟩ ⟨218,-36⟩ ⟨2,-4⟩ 2)))) (.splitY2 (.splitX3 (.leaf ⟨2,4⟩ ⟨214,8⟩ ⟨2,-3⟩ 4) (.leaf ⟨4,4⟩ ⟨200,-2⟩ ⟨1,-3⟩ 3)) (.leaf ⟨4,4⟩ ⟨204,0⟩ ⟨1,-3⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨152,8⟩ ⟨1,-3⟩ 2))))))
private theorem c_38 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-360448) (950272) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,7⟩ ⟨210,56⟩ ⟨4,-4⟩ 3) (.leaf ⟨5,3⟩ ⟨184,-56⟩ ⟨1,-4⟩ 2)) (.leaf ⟨3,3⟩ ⟨204,-20⟩ ⟨2,-5⟩ 6)) (.splitX3 (.leaf ⟨1,1⟩ ⟨128,-2⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨96,0⟩ ⟨1,-2⟩ 3)))))
private theorem c_39 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-294912) (950272) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨176,0⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨160,-16⟩ ⟨1,-2⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨4,5⟩ ⟨218,0⟩ ⟨3,-4⟩ 3)) (.splitX2 (.splitY2 .skip (.leaf ⟨3,3⟩ ⟨160,-48⟩ ⟨1,-4⟩ 2)) (.leaf ⟨3,2⟩ ⟨184,-60⟩ ⟨1,-4⟩ 2)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨160,-24⟩ ⟨1,-2⟩ 3) (.leaf ⟨4,4⟩ ⟨202,-16⟩ ⟨1,-4⟩ 6)))
private theorem c_40 : checkTwoVarTree true (573440) (802816) (16384) (16384) (-294912) (950272) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-294912) (950272) (32768) (32768) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX3 t_38 t_41
private theorem c_42 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-327680) (950272) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_38 c_41
private def t_43 : TwoVarTree := .skip
private theorem c_43 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-327680) (1015808) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-327680) (983040) (65536) (65536) t_44 = true := combine_splitY3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,5⟩ ⟨206,-22⟩ ⟨2,-5⟩ 5) .skip) (.splitY3 (.leaf ⟨2,3⟩ ⟨184,0⟩ ⟨2,-3⟩ 4) (.splitX3 (.leaf ⟨1,3⟩ ⟨168,-26⟩ ⟨2,-4⟩ 3) (.leaf ⟨2,3⟩ ⟨214,20⟩ ⟨3,-4⟩ 4)))) (.splitY2 (.leaf ⟨2,3⟩ ⟨154,-8⟩ ⟨1,-3⟩ 4) (.leaf ⟨3,2⟩ ⟨200,-32⟩ ⟨1,-3⟩ 3)))
private theorem c_45 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-360448) (950272) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨1,-2⟩ 6) (.splitX3 (.leaf ⟨2,3⟩ ⟨214,20⟩ ⟨3,-5⟩ 5) (.leaf ⟨1,1⟩ ⟨88,0⟩ ⟨1,-2⟩ 7))) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-48⟩ ⟨1,-3⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨176,-84⟩ ⟨0,-3⟩ 4))))
private theorem c_46 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-294912) (950272) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨160,-48⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨3,2⟩ ⟨200,-48⟩ ⟨1,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨144,-24⟩ ⟨1,-2⟩ 3))) (.leaf ⟨0,0⟩ ⟨160,-16⟩ ⟨1,-2⟩ 6))
private theorem c_47 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-294912) (950272) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-294912) (950272) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX3 t_45 t_48
private theorem c_49 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-327680) (950272) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_45 c_48
private def t_50 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨152,-42⟩ ⟨2,-4⟩ 4) .skip))) (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨176,-32⟩ ⟨2,-5⟩ 2))) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨2,1⟩ ⟨176,-36⟩ ⟨2,-5⟩ 5)) .skip) (.splitY3 (.leaf ⟨1,1⟩ ⟨71,-14⟩ ⟨1,-2⟩ 4) .skip))))
private theorem c_50 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-327680) (1015808) (65536) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-327680) (983040) (65536) (65536) t_51 = true := combine_splitY3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY2 t_44 t_51
private theorem c_52 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-327680) (983040) (65536) (65536) t_52 = true := combine_splitY2 (by decide) c_44 c_51
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,6⟩ ⟨216,-16⟩ ⟨2,-3⟩ 3) (.leaf ⟨4,5⟩ ⟨218,-4⟩ ⟨2,-3⟩ 5)) (.leaf ⟨4,4⟩ ⟨212,0⟩ ⟨1,-3⟩ 4)) (.splitY2 (.leaf ⟨2,4⟩ ⟨212,0⟩ ⟨0,-1⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨136,-32⟩ ⟨0,-1⟩ 2))))
private theorem c_53 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-360448) (950272) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-48⟩ ⟨1,-2⟩ 3) (.leaf ⟨2,3⟩ ⟨176,16⟩ ⟨2,-3⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,2⟩ ⟨176,0⟩ ⟨1,-2⟩ 3))) (.splitY2 (.leaf ⟨1,2⟩ ⟨57,6⟩ ⟨0,0⟩ 6) (.leaf ⟨1,1⟩ ⟨200,32⟩ ⟨0,0⟩ 3)))
private theorem c_54 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-294912) (950272) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-327680) (950272) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨112,16⟩ ⟨1,-1⟩ 3) .skip) (.leaf ⟨1,2⟩ ⟨88,16⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨136,0⟩ ⟨1,-2⟩ 2)) (.leaf ⟨1,2⟩ ⟨184,0⟩ ⟨3,-4⟩ 3)) .skip)) (.splitY2 (.leaf ⟨1,2⟩ ⟨80,16⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨112,0⟩ ⟨0,0⟩ 4))))
private theorem c_56 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-327680) (1015808) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-327680) (983040) (65536) (65536) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨200,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨3,3⟩ ⟨200,-24⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨160,-48⟩ ⟨1,-2⟩ 4) (.leaf ⟨2,1⟩ ⟨200,-24⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,3⟩ ⟨200,24⟩ ⟨0,0⟩ 3)))
private theorem c_58 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-327680) (950272) (65536) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,4⟩ ⟨204,16⟩ ⟨2,-4⟩ 3) (.leaf ⟨1,2⟩ ⟨160,32⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,2⟩ ⟨160,32⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨204,36⟩ ⟨2,-1⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨176,0⟩ ⟨1,-2⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,16⟩ ⟨3,-3⟩ 3) .skip)) (.splitY2 (.leaf ⟨0,0⟩ ⟨68,12⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_59 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-327680) (1015808) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-327680) (983040) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-327680) (983040) (65536) (65536) t_61 = true := combine_splitY2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := .splitX2 t_52 t_61
private theorem c_62 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-327680) (983040) (65536) (65536) t_62 = true := combine_splitX2 (by decide) c_52 c_61
private def t_63 : TwoVarTree := .splitX3 t_37 t_62
private theorem c_63 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-393216) (983040) (131072) (65536) t_63 = true := combine_splitX3 (by decide) c_37 c_62
private def t_64 : TwoVarTree := .splitY3 t_28 t_63
private theorem c_64 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-393216) (917504) (131072) (131072) t_64 = true := combine_splitY3 (by decide) c_28 c_63
private def t_65 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨2,1⟩ ⟨200,-68⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨218,16⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨148,48⟩ ⟨0,-1⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨-1,13⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨1,-1⟩ 3))))
private theorem c_65 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-458752) (851968) (65536) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨212,-64⟩ ⟨0,0⟩ 3) (.leaf ⟨3,3⟩ ⟨212,-60⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨184,-48⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨2,1⟩ ⟨212,-32⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨2,1⟩ ⟨212,-72⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_66 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-458752) (851968) (65536) (65536) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (557056) (884736) (32768) (32768) (-458752) (851968) (65536) (65536) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,3⟩ ⟨208,-68⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-72⟩ ⟨0,-1⟩ 3) .skip) (.leaf ⟨4,3⟩ ⟨208,-60⟩ ⟨0,0⟩ 4))) .skip)
private theorem c_68 : checkTwoVarTree true (622592) (884736) (32768) (32768) (-458752) (851968) (65536) (65536) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-458752) (851968) (65536) (65536) t_69 = true := combine_splitX2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨3,3⟩ ⟨212,-60⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,1⟩ ⟨212,-60⟩ ⟨0,0⟩ 3) (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2))))
private theorem c_70 : checkTwoVarTree true (557056) (884736) (32768) (32768) (-327680) (851968) (65536) (65536) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,3⟩ ⟨200,-60⟩ ⟨0,0⟩ 1) (.leaf ⟨4,3⟩ ⟨208,-64⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_71 : checkTwoVarTree true (622592) (884736) (32768) (32768) (-327680) (851968) (65536) (65536) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-327680) (851968) (65536) (65536) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitX3 t_69 t_72
private theorem c_73 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-393216) (851968) (131072) (65536) t_73 = true := combine_splitX3 (by decide) c_69 c_72
private def t_74 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨188,4⟩ ⟨2,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨158,-24⟩ ⟨0,-2⟩ 4)) (.splitY2 (.leaf ⟨2,3⟩ ⟨102,-12⟩ ⟨0,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨200,-16⟩ ⟨1,-2⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨154,-20⟩ ⟨1,-3⟩ 5) (.leaf ⟨3,1⟩ ⟨194,-76⟩ ⟨0,-2⟩ 4)) (.leaf ⟨1,1⟩ ⟨208,-72⟩ ⟨1,-4⟩ 4)) (.leaf ⟨0,2⟩ ⟨176,64⟩ ⟨1,-1⟩ 3))) .skip)
private theorem c_74 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-458752) (983040) (65536) (65536) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨54,16⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨212,56⟩ ⟨2,-1⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨176,-32⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨212,56⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨148,84⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_75 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-458752) (983040) (65536) (65536) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (557056) (884736) (32768) (32768) (-458752) (983040) (65536) (65536) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨184,48⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨1,1⟩ ⟨204,-48⟩ ⟨0,0⟩ 3) .skip)) .skip) .skip)
private theorem c_77 : checkTwoVarTree true (622592) (884736) (32768) (32768) (-458752) (983040) (65536) (65536) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-458752) (983040) (65536) (65536) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,3⟩ ⟨212,-56⟩ ⟨1,-5⟩ 6) (.leaf ⟨1,2⟩ ⟨192,0⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,1⟩ ⟨65,-1⟩ ⟨0,-1⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨176,-84⟩ ⟨0,-3⟩ 5)) (.leaf ⟨0,0⟩ ⟨176,-84⟩ ⟨0,-1⟩ 3)) (.leaf ⟨4,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 4)))
private theorem c_79 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-327680) (950272) (65536) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨200,-16⟩ ⟨4,-5⟩ 5)) (.splitY2 (.leaf ⟨1,1⟩ ⟨160,-48⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨204,-20⟩ ⟨3,-3⟩ 5))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,2⟩ ⟨176,-72⟩ ⟨1,-6⟩ 6) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,-4⟩ ⟨2,-3⟩ 5) .skip)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨160,-16⟩ ⟨2,-3⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨208,-4⟩ ⟨2,-3⟩ 3))))
private theorem c_80 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-327680) (1015808) (65536) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-327680) (983040) (65536) (65536) t_81 = true := combine_splitY3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-72⟩ ⟨0,-1⟩ 5) (.leaf ⟨2,1⟩ ⟨200,-24⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨2,1⟩ ⟨212,-72⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_82 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-327680) (950272) (65536) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-36⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,-20⟩ ⟨3,-3⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨4,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-12⟩ ⟨2,-3⟩ 2)))
private theorem c_83 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-327680) (1015808) (65536) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-327680) (983040) (65536) (65536) t_84 = true := combine_splitY3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitY2 t_81 t_84
private theorem c_85 : checkTwoVarTree true (557056) (884736) (32768) (32768) (-327680) (983040) (65536) (65536) t_85 = true := combine_splitY2 (by decide) c_81 c_84
private def t_86 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,3⟩ ⟨200,-32⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨4,3⟩ ⟨204,-60⟩ ⟨0,0⟩ 2) .skip)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-28⟩ ⟨2,-3⟩ 6) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-20⟩ ⟨3,-3⟩ 3) .skip))) .skip)
private theorem c_86 : checkTwoVarTree true (622592) (884736) (32768) (32768) (-327680) (983040) (65536) (65536) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-327680) (983040) (65536) (65536) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitX3 t_78 t_87
private theorem c_88 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-393216) (983040) (131072) (65536) t_88 = true := combine_splitX3 (by decide) c_78 c_87
private def t_89 : TwoVarTree := .splitY3 t_73 t_88
private theorem c_89 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-393216) (917504) (131072) (131072) t_89 = true := combine_splitY3 (by decide) c_73 c_88
private def t_90 : TwoVarTree := .splitY2 t_64 t_89
private theorem c_90 : checkTwoVarTree true (589824) (851968) (65536) (65536) (-393216) (917504) (131072) (131072) t_90 = true := combine_splitY2 (by decide) c_64 c_89
private def t_91 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,3⟩ ⟨192,-60⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,13⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨4,3⟩ ⟨200,-8⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨3,5⟩ ⟨184,56⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))) .skip) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,6⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 3)) .skip) .skip))
private theorem c_91 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-393216) (851968) (131072) (65536) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨152,32⟩ ⟨0,0⟩ 6) (.leaf ⟨4,3⟩ ⟨208,-40⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨80,0⟩ ⟨0,0⟩ 5) (.leaf ⟨4,3⟩ ⟨200,-16⟩ ⟨0,0⟩ 2))) .skip) .skip) .skip)
private theorem c_92 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-458752) (983040) (65536) (65536) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,3⟩ ⟨200,16⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)) (.splitX2 (.leaf ⟨1,1⟩ ⟨192,36⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨112,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨4,3⟩ ⟨204,-28⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨3,3⟩ ⟨200,24⟩ ⟨0,0⟩ 4) (.leaf ⟨4,3⟩ ⟨200,-8⟩ ⟨0,0⟩ 2)))) .skip) .skip)
private theorem c_93 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-327680) (983040) (65536) (65536) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-393216) (983040) (131072) (65536) t_94 = true := combine_splitX3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY3 t_91 t_94
private theorem c_95 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-393216) (917504) (131072) (131072) t_95 = true := combine_splitY3 (by decide) c_91 c_94
private def t_96 : TwoVarTree := .skip
private theorem c_96 : checkTwoVarTree true (720896) (884736) (65536) (32768) (-393216) (917504) (131072) (131072) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (720896) (851968) (65536) (65536) (-393216) (917504) (131072) (131072) t_97 = true := combine_splitY2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitX2 t_90 t_97
private theorem c_98 : checkTwoVarTree true (655360) (851968) (131072) (65536) (-393216) (917504) (131072) (131072) t_98 = true := combine_splitX2 (by decide) c_90 c_97

def s3_tree_313 : TwoVarTree := t_98
theorem s3_cert_313 : checkTwoVarTree true (655360) (851968) (131072) (65536) (-393216) (917504) (131072) (131072) s3_tree_313 = true := c_98

end DualSmale
