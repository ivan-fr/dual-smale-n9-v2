import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-983040) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨180,-44⟩ ⟨4,-16⟩ 5) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨184,-32⟩ ⟨3,-9⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨156,-32⟩ ⟨1,-4⟩ 4)) .skip))))) .skip) .skip))) .skip) .skip)
private theorem c_1 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-851968) (589824) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-884736) (557056) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨204,28⟩ ⟨10,-9⟩ 3) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨212,-54⟩ ⟨4,-20⟩ 3)))))
private theorem c_3 : checkTwoVarTree true (-245760) (925696) (16384) (8192) (-819200) (557056) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,10⟩ ⟨10,-10⟩ 3) (.leaf ⟨1,0⟩ ⟨194,-44⟩ ⟨4,-20⟩ 5)) (.leaf ⟨1,1⟩ ⟨174,0⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨142,16⟩ ⟨16,-19⟩ 6) (.splitY2 (.leaf ⟨1,0⟩ ⟨216,20⟩ ⟨10,-10⟩ 2) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))))
private theorem c_4 : checkTwoVarTree true (-245760) (942080) (16384) (8192) (-819200) (557056) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-245760) (933888) (16384) (16384) (-819200) (557056) (32768) (32768) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,38⟩ ⟨11,-12⟩ 7)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨182,-18⟩ ⟨6,-11⟩ 3))) (.splitX2 (.leaf ⟨1,1⟩ ⟨132,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨188,8⟩ ⟨0,0⟩ 4)))) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,20⟩ ⟨12,-19⟩ 4))))
private theorem c_6 : checkTwoVarTree true (-212992) (933888) (16384) (16384) (-819200) (557056) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-819200) (557056) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_2 t_7
private theorem c_8 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-851968) (557056) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,28⟩ ⟨10,-9⟩ 3) .skip)) .skip)) .skip))
private theorem c_9 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-851968) (622592) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-851968) (589824) (65536) (65536) t_10 = true := combine_splitY3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨210,-20⟩ ⟨9,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨200,-4⟩ ⟨9,-14⟩ 4))) .skip)))
private theorem c_11 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-884736) (557056) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨58,12⟩ ⟨7,-10⟩ 5) (.leaf ⟨1,0⟩ ⟨218,8⟩ ⟨10,-10⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,-42⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,0⟩ ⟨10,-10⟩ 3) (.leaf ⟨1,0⟩ ⟨218,8⟩ ⟨10,-10⟩ 3)) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_12 : checkTwoVarTree true (-245760) (958464) (16384) (8192) (-819200) (557056) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨152,0⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨218,12⟩ ⟨13,-16⟩ 2) (.leaf ⟨1,1⟩ ⟨146,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨76,4⟩ ⟨4,-5⟩ 3)))
private theorem c_13 : checkTwoVarTree true (-245760) (974848) (16384) (8192) (-819200) (557056) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-245760) (966656) (16384) (16384) (-819200) (557056) (32768) (32768) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,6⟩ ⟨10,-13⟩ 4) (.leaf ⟨1,1⟩ ⟨196,-24⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨216,14⟩ ⟨10,-10⟩ 4) .skip) (.splitX2 (.leaf ⟨1,1⟩ ⟨204,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨200,0⟩ ⟨0,0⟩ 4)))) (.splitY3 (.leaf ⟨1,0⟩ ⟨218,-12⟩ ⟨7,-10⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-6⟩ ⟨10,-14⟩ 3) (.leaf ⟨1,1⟩ ⟨186,-40⟩ ⟨0,0⟩ 4))))
private theorem c_15 : checkTwoVarTree true (-212992) (966656) (16384) (16384) (-819200) (557056) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-819200) (557056) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX3 t_11 t_16
private theorem c_17 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-851968) (557056) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_11 c_16
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-884736) (622592) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-40⟩ ⟨5,-24⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨126,4⟩ ⟨15,-22⟩ 7) (.leaf ⟨1,1⟩ ⟨160,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_19 : checkTwoVarTree true (-245760) (958464) (16384) (8192) (-819200) (622592) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,2⟩ ⟨15,-18⟩ 2) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨166,8⟩ ⟨10,-10⟩ 3))) (.leaf ⟨1,1⟩ ⟨216,-20⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨68,-20⟩ ⟨3,-12⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_20 : checkTwoVarTree true (-245760) (974848) (16384) (8192) (-819200) (622592) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (-245760) (966656) (16384) (16384) (-819200) (622592) (32768) (32768) t_21 = true := combine_splitY2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,22⟩ ⟨13,-17⟩ 4)) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,0⟩ ⟨10,-10⟩ 3) .skip) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,4⟩ ⟨13,-19⟩ 7))))
private theorem c_22 : checkTwoVarTree true (-212992) (966656) (16384) (16384) (-819200) (622592) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-819200) (622592) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX3 t_18 t_23
private theorem c_24 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-851968) (622592) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_18 c_23
private def t_25 : TwoVarTree := .splitY3 t_17 t_24
private theorem c_25 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-851968) (589824) (65536) (65536) t_25 = true := combine_splitY3 (by decide) c_17 c_24
private def t_26 : TwoVarTree := .splitY2 t_10 t_25
private theorem c_26 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-851968) (589824) (65536) (65536) t_26 = true := combine_splitY2 (by decide) c_10 c_25
private def t_27 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨190,8⟩ ⟨10,-13⟩ 5) .skip)) .skip))) .skip)
private theorem c_27 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-884736) (557056) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨188,-14⟩ ⟨6,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨172,-16⟩ ⟨5,-12⟩ 5)) (.splitX2 (.leaf ⟨1,1⟩ ⟨146,0⟩ ⟨3,-6⟩ 5) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨4,-6⟩ 6))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨176,-24⟩ ⟨4,-12⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨160,-20⟩ ⟨2,-6⟩ 4))) (.leaf ⟨1,0⟩ ⟨154,-12⟩ ⟨5,-8⟩ 3))))
private theorem c_28 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-819200) (540672) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨204,-26⟩ ⟨6,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨182,-28⟩ ⟨5,-13⟩ 5))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨118,8⟩ ⟨3,-5⟩ 6)) .skip))))
private theorem c_29 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-819200) (573440) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-819200) (557056) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨188,-36⟩ ⟨5,-11⟩ 4) (.leaf ⟨1,0⟩ ⟨180,-32⟩ ⟨5,-11⟩ 4)) (.leaf ⟨1,1⟩ ⟨148,-16⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨172,0⟩ ⟨5,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨146,0⟩ ⟨1,-3⟩ 5))))
private theorem c_31 : checkTwoVarTree true (-180224) (958464) (16384) (8192) (-819200) (557056) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨156,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨144,0⟩ ⟨3,-3⟩ 4)) (.leaf ⟨1,1⟩ ⟨218,-48⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,50⟩ ⟨13,-11⟩ 5) (.leaf ⟨1,1⟩ ⟨196,-16⟩ ⟨0,0⟩ 4)))
private theorem c_32 : checkTwoVarTree true (-180224) (974848) (16384) (8192) (-819200) (557056) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-180224) (966656) (16384) (16384) (-819200) (557056) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨104,0⟩ ⟨4,-6⟩ 6)) (.leaf ⟨1,0⟩ ⟨162,-36⟩ ⟨2,-13⟩ 5)) (.leaf ⟨1,1⟩ ⟨212,0⟩ ⟨1,-3⟩ 5)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,46⟩ ⟨11,-12⟩ 4)))
private theorem c_34 : checkTwoVarTree true (-147456) (958464) (16384) (8192) (-819200) (557056) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,58⟩ ⟨9,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨184,-52⟩ ⟨2,-4⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨180,-48⟩ ⟨4,-13⟩ 4) (.leaf ⟨1,0⟩ ⟨176,-38⟩ ⟨4,-10⟩ 6)) (.leaf ⟨1,1⟩ ⟨188,-16⟩ ⟨3,-6⟩ 5)))
private theorem c_35 : checkTwoVarTree true (-147456) (974848) (16384) (8192) (-819200) (557056) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-147456) (966656) (16384) (16384) (-819200) (557056) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX2 t_33 t_36
private theorem c_37 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-819200) (557056) (32768) (32768) t_37 = true := combine_splitX2 (by decide) c_33 c_36
private def t_38 : TwoVarTree := .splitY2 t_30 t_37
private theorem c_38 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-819200) (557056) (32768) (32768) t_38 = true := combine_splitY2 (by decide) c_30 c_37
private def t_39 : TwoVarTree := .splitX3 t_27 t_38
private theorem c_39 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-851968) (557056) (65536) (32768) t_39 = true := combine_splitX3 (by decide) c_27 c_38
private def t_40 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-28⟩ ⟨7,-16⟩ 4) (.leaf ⟨1,0⟩ ⟨196,-40⟩ ⟨5,-15⟩ 5)) (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-56⟩ ⟨4,-8⟩ 2) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨218,44⟩ ⟨12,-12⟩ 3))))) .skip))
private theorem c_40 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-851968) (622592) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-851968) (589824) (65536) (65536) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX2 t_26 t_41
private theorem c_42 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-851968) (589824) (65536) (65536) t_42 = true := combine_splitX2 (by decide) c_26 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨218,-26⟩ ⟨11,-16⟩ 5) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-22⟩ ⟨13,-18⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-44⟩ ⟨11,-19⟩ 3) (.leaf ⟨1,1⟩ ⟨218,-12⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-68⟩ ⟨12,-22⟩ 3) (.leaf ⟨1,1⟩ ⟨216,-18⟩ ⟨10,-14⟩ 3))))
private theorem c_43 : checkTwoVarTree true (-245760) (999424) (16384) (16384) (-884736) (557056) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-20⟩ ⟨9,-13⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-44⟩ ⟨9,-18⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨196,8⟩ ⟨10,-11⟩ 7) (.leaf ⟨1,0⟩ ⟨218,-48⟩ ⟨7,-12⟩ 2)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_44 : checkTwoVarTree true (-212992) (999424) (16384) (16384) (-884736) (557056) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-884736) (557056) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,1⟩ ⟨214,-52⟩ ⟨0,0⟩ 5)))
private theorem c_46 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-819200) (557056) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-851968) (557056) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,-22⟩ ⟨12,-14⟩ 3)) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,-16⟩ ⟨12,-14⟩ 5)) .skip)))
private theorem c_48 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-884736) (622592) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨132,-44⟩ ⟨2,-13⟩ 3)) (.splitX3 (.leaf ⟨1,1⟩ ⟨206,-20⟩ ⟨13,-17⟩ 6) (.leaf ⟨1,1⟩ ⟨218,-32⟩ ⟨0,0⟩ 5))) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_49 : checkTwoVarTree true (-245760) (999424) (16384) (16384) (-819200) (622592) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-10⟩ ⟨12,-18⟩ 3) (.leaf ⟨1,1⟩ ⟨204,-52⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_50 : checkTwoVarTree true (-212992) (999424) (16384) (16384) (-819200) (622592) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-819200) (622592) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX3 t_48 t_51
private theorem c_52 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-851968) (622592) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_48 c_51
private def t_53 : TwoVarTree := .splitY3 t_47 t_52
private theorem c_53 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-851968) (589824) (65536) (65536) t_53 = true := combine_splitY3 (by decide) c_47 c_52
private def t_54 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨140,-32⟩ ⟨1,-3⟩ 3) (.leaf ⟨1,1⟩ ⟨212,-90⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-56⟩ ⟨3,-13⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_54 : checkTwoVarTree true (-229376) (1032192) (32768) (16384) (-851968) (589824) (65536) (65536) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-229376) (1015808) (32768) (32768) (-851968) (589824) (65536) (65536) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,20⟩ ⟨11,-12⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-32⟩ ⟨9,-18⟩ 3) .skip))) (.splitY3 (.leaf ⟨1,0⟩ ⟨218,6⟩ ⟨11,-13⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-14⟩ ⟨12,-18⟩ 4)))
private theorem c_56 : checkTwoVarTree true (-180224) (999424) (16384) (16384) (-884736) (557056) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨190,-48⟩ ⟨4,-13⟩ 4) (.leaf ⟨1,0⟩ ⟨170,-44⟩ ⟨3,-10⟩ 4))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨134,0⟩ ⟨6,-11⟩ 4) .skip) (.leaf ⟨1,1⟩ ⟨166,0⟩ ⟨1,-3⟩ 7)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-10⟩ ⟨9,-13⟩ 3))))
private theorem c_57 : checkTwoVarTree true (-147456) (999424) (16384) (16384) (-884736) (557056) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-884736) (557056) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨218,-24⟩ ⟨0,0⟩ 5) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨1,1⟩ ⟨218,-36⟩ ⟨0,0⟩ 6)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨218,-20⟩ ⟨5,-7⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,18⟩ ⟨10,-13⟩ 3) (.leaf ⟨1,1⟩ ⟨184,-56⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨218,-18⟩ ⟨5,-7⟩ 4)))
private theorem c_59 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-819200) (557056) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-851968) (557056) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .skip
private theorem c_61 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-884736) (622592) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,20⟩ ⟨14,-19⟩ 3) (.leaf ⟨1,1⟩ ⟨174,-32⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_62 : checkTwoVarTree true (-180224) (999424) (16384) (16384) (-819200) (622592) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨158,0⟩ ⟨7,-10⟩ 3)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨146,0⟩ ⟨6,-9⟩ 4))) (.leaf ⟨1,1⟩ ⟨208,-24⟩ ⟨4,-8⟩ 5)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,24⟩ ⟨12,-15⟩ 3))) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 8))
private theorem c_63 : checkTwoVarTree true (-147456) (999424) (16384) (16384) (-819200) (622592) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-819200) (622592) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX3 t_61 t_64
private theorem c_65 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-851968) (622592) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_61 c_64
private def t_66 : TwoVarTree := .splitY3 t_60 t_65
private theorem c_66 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-851968) (589824) (65536) (65536) t_66 = true := combine_splitY3 (by decide) c_60 c_65
private def t_67 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-90⟩ ⟨4,-13⟩ 5) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 8)) (.splitX2 (.leaf ⟨1,1⟩ ⟨212,-90⟩ ⟨0,0⟩ 7) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_67 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-851968) (557056) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,1⟩ ⟨218,-62⟩ ⟨5,-11⟩ 8))) (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_68 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-851968) (622592) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-851968) (589824) (65536) (65536) t_69 = true := combine_splitY3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY2 t_66 t_69
private theorem c_70 : checkTwoVarTree true (-163840) (1015808) (32768) (32768) (-851968) (589824) (65536) (65536) t_70 = true := combine_splitY2 (by decide) c_66 c_69
private def t_71 : TwoVarTree := .splitX2 t_55 t_70
private theorem c_71 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-851968) (589824) (65536) (65536) t_71 = true := combine_splitX2 (by decide) c_55 c_70
private def t_72 : TwoVarTree := .splitY2 t_42 t_71
private theorem c_72 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-851968) (589824) (65536) (65536) t_72 = true := combine_splitY2 (by decide) c_42 c_71
private def t_73 : TwoVarTree := .skip
private theorem c_73 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-884736) (557056) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨158,-16⟩ ⟨5,-9⟩ 5) (.splitY2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨118,0⟩ ⟨2,-4⟩ 4) .skip))) (.splitX2 (.leaf ⟨1,0⟩ ⟨154,-42⟩ ⟨3,-9⟩ 3) (.leaf ⟨1,1⟩ ⟨184,36⟩ ⟨7,-8⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨130,0⟩ ⟨1,-2⟩ 5) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨2,-4⟩ 5)))))
private theorem c_74 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-835584) (540672) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨154,16⟩ ⟨5,-8⟩ 7) (.leaf ⟨1,1⟩ ⟨150,24⟩ ⟨5,-5⟩ 6))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨138,16⟩ ⟨4,-8⟩ 6) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨142,0⟩ ⟨1,-2⟩ 2)) .skip) (.leaf ⟨1,0⟩ ⟨192,50⟩ ⟨8,-13⟩ 3)))))
private theorem c_75 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-802816) (540672) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨206,-72⟩ ⟨0,-8⟩ 4) (.leaf ⟨1,1⟩ ⟨218,20⟩ ⟨6,-7⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨158,0⟩ ⟨1,-2⟩ 8) (.leaf ⟨1,1⟩ ⟨164,-32⟩ ⟨1,-2⟩ 4)))
private theorem c_76 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-802816) (540672) (16384) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-802816) (540672) (16384) (16384) t_77 = true := combine_splitY2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitX3 t_74 t_77
private theorem c_78 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-819200) (540672) (32768) (16384) t_78 = true := combine_splitX3 (by decide) c_74 c_77
private def t_79 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨172,-24⟩ ⟨5,-12⟩ 5) .skip)) .skip)) (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨154,8⟩ ⟨5,-9⟩ 6) (.leaf ⟨1,0⟩ ⟨202,38⟩ ⟨6,-5⟩ 4)) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨198,74⟩ ⟨9,-11⟩ 4) (.leaf ⟨1,1⟩ ⟨150,16⟩ ⟨4,-9⟩ 6)) (.splitX2 (.leaf ⟨1,1⟩ ⟨144,-16⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,0⟩ ⟨218,22⟩ ⟨5,-5⟩ 3))))))
private theorem c_79 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-819200) (573440) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-819200) (557056) (32768) (32768) t_80 = true := combine_splitY3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨138,0⟩ ⟨1,-2⟩ 3) .skip) (.leaf ⟨1,1⟩ ⟨150,0⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,1⟩ ⟨144,0⟩ ⟨2,-2⟩ 8))) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨118,-2⟩ ⟨2,-6⟩ 3))))
private theorem c_81 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-835584) (540672) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨170,24⟩ ⟨5,-5⟩ 7)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨148,16⟩ ⟨3,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨180,54⟩ ⟨3,-5⟩ 4))) .skip))
private theorem c_82 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-802816) (540672) (16384) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨158,-4⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨142,-16⟩ ⟨2,-3⟩ 4)) (.leaf ⟨1,1⟩ ⟨216,-16⟩ ⟨3,-4⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨178,16⟩ ⟨3,-3⟩ 5) (.leaf ⟨3,6⟩ ⟨168,0⟩ ⟨1,-1⟩ 5)) (.leaf ⟨1,1⟩ ⟨218,32⟩ ⟨4,-3⟩ 3)))
private theorem c_83 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-802816) (540672) (16384) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-802816) (540672) (16384) (16384) t_84 = true := combine_splitY2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitX3 t_81 t_84
private theorem c_85 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-819200) (540672) (32768) (16384) t_85 = true := combine_splitX3 (by decide) c_81 c_84
private def t_86 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨140,8⟩ ⟨3,-9⟩ 8) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨142,0⟩ ⟨2,-3⟩ 4))) (.splitX2 (.leaf ⟨1,1⟩ ⟨144,-16⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨160,-16⟩ ⟨2,-3⟩ 4))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨140,0⟩ ⟨2,-3⟩ 4)) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨158,16⟩ ⟨4,-4⟩ 5))) (.leaf ⟨1,1⟩ ⟨166,12⟩ ⟨4,-4⟩ 4)))))
private theorem c_86 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-819200) (573440) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-819200) (557056) (32768) (32768) t_87 = true := combine_splitY3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitX2 t_80 t_87
private theorem c_88 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-819200) (557056) (32768) (32768) t_88 = true := combine_splitX2 (by decide) c_80 c_87
private def t_89 : TwoVarTree := .splitX3 t_73 t_88
private theorem c_89 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-851968) (557056) (65536) (32768) t_89 = true := combine_splitX3 (by decide) c_73 c_88
private def t_90 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,16⟩ ⟨9,-12⟩ 3) (.leaf ⟨1,0⟩ ⟨184,40⟩ ⟨7,-5⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨216,82⟩ ⟨12,-11⟩ 4) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨154,6⟩ ⟨5,-6⟩ 3))))))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,2⟩ ⟨206,58⟩ ⟨8,-5⟩ 3) .skip)) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨146,16⟩ ⟨5,-7⟩ 5)))) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨158,0⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨192,36⟩ ⟨5,-8⟩ 3))) .skip)))) .skip)))
private theorem c_90 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-851968) (622592) (65536) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY3 t_89 t_90
private theorem c_91 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-851968) (589824) (65536) (65536) t_91 = true := combine_splitY3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨174,-24⟩ ⟨5,-11⟩ 4) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨4,-7⟩ 5)))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,22⟩ ⟨7,-9⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨212,-44⟩ ⟨6,-13⟩ 3) (.leaf ⟨1,1⟩ ⟨166,0⟩ ⟨5,-8⟩ 4)))))
private theorem c_92 : checkTwoVarTree true (-114688) (999424) (16384) (16384) (-884736) (557056) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨4,-7⟩ 4)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨146,16⟩ ⟨4,-7⟩ 3)))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨214,34⟩ ⟨8,-9⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨156,0⟩ ⟨5,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨194,-48⟩ ⟨1,-15⟩ 3)))))
private theorem c_93 : checkTwoVarTree true (-81920) (999424) (16384) (16384) (-884736) (557056) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-884736) (557056) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨218,26⟩ ⟨6,-7⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨166,0⟩ ⟨3,-4⟩ 5) (.leaf ⟨1,1⟩ ⟨158,0⟩ ⟨1,-2⟩ 6)) (.leaf ⟨1,1⟩ ⟨218,8⟩ ⟨6,-7⟩ 3))) (.leaf ⟨1,1⟩ ⟨218,24⟩ ⟨6,-7⟩ 5))
private theorem c_95 : checkTwoVarTree true (-114688) (999424) (16384) (16384) (-819200) (557056) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨218,-10⟩ ⟨4,-7⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨152,0⟩ ⟨5,-6⟩ 5) (.leaf ⟨1,1⟩ ⟨146,0⟩ ⟨2,-4⟩ 5)) (.leaf ⟨1,2⟩ ⟨180,-8⟩ ⟨1,-2⟩ 7))) (.splitY3 (.leaf ⟨1,1⟩ ⟨218,-48⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,0⟩ ⟨218,-12⟩ ⟨5,-7⟩ 3)))
private theorem c_96 : checkTwoVarTree true (-81920) (999424) (16384) (16384) (-819200) (557056) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-819200) (557056) (32768) (32768) t_97 = true := combine_splitX2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitX3 t_94 t_97
private theorem c_98 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-851968) (557056) (65536) (32768) t_98 = true := combine_splitX3 (by decide) c_94 c_97
private def t_99 : TwoVarTree := .skip
private theorem c_99 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-884736) (622592) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,10⟩ ⟨9,-12⟩ 5))) (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,1⟩ ⟨190,-56⟩ ⟨2,-4⟩ 4)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_100 : checkTwoVarTree true (-114688) (999424) (16384) (16384) (-819200) (622592) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨176,-16⟩ ⟨2,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨212,36⟩ ⟨6,-5⟩ 3))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨218,64⟩ ⟨12,-11⟩ 3)) .skip)))
private theorem c_101 : checkTwoVarTree true (-81920) (991232) (16384) (8192) (-819200) (622592) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨164,-12⟩ ⟨5,-6⟩ 4) (.leaf ⟨1,2⟩ ⟨218,42⟩ ⟨9,-7⟩ 4)) (.leaf ⟨1,1⟩ ⟨190,-52⟩ ⟨2,-6⟩ 4)) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨178,-16⟩ ⟨1,-3⟩ 3) (.leaf ⟨1,2⟩ ⟨214,0⟩ ⟨1,-3⟩ 4)) (.leaf ⟨1,1⟩ ⟨218,60⟩ ⟨11,-10⟩ 2))))
private theorem c_102 : checkTwoVarTree true (-81920) (1007616) (16384) (8192) (-819200) (622592) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-81920) (999424) (16384) (16384) (-819200) (622592) (32768) (32768) t_103 = true := combine_splitY2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitX2 t_100 t_103
private theorem c_104 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-819200) (622592) (32768) (32768) t_104 = true := combine_splitX2 (by decide) c_100 c_103
private def t_105 : TwoVarTree := .splitX3 t_99 t_104
private theorem c_105 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-851968) (622592) (65536) (32768) t_105 = true := combine_splitX3 (by decide) c_99 c_104
private def t_106 : TwoVarTree := .splitY3 t_98 t_105
private theorem c_106 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-851968) (589824) (65536) (65536) t_106 = true := combine_splitY3 (by decide) c_98 c_105
private def t_107 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨218,28⟩ ⟨11,-13⟩ 5) (.leaf ⟨1,1⟩ ⟨218,-42⟩ ⟨3,-5⟩ 5)) (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,1⟩ ⟨204,-44⟩ ⟨0,0⟩ 6))) (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_107 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-851968) (557056) (65536) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,1⟩ ⟨218,-32⟩ ⟨7,-12⟩ 5))) (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.splitY2 (.leaf ⟨1,0⟩ ⟨218,-90⟩ ⟨3,-9⟩ 4) (.leaf ⟨1,1⟩ ⟨212,-90⟩ ⟨0,0⟩ 5))))
private theorem c_108 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-851968) (622592) (65536) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-851968) (589824) (65536) (65536) t_109 = true := combine_splitY3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitY2 t_106 t_109
private theorem c_110 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-851968) (589824) (65536) (65536) t_110 = true := combine_splitY2 (by decide) c_106 c_109
private def t_111 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨124,0⟩ ⟨3,-7⟩ 4)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨132,0⟩ ⟨1,-3⟩ 4)))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨154,-42⟩ ⟨2,-7⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨160,0⟩ ⟨4,-8⟩ 4) .skip)))) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨178,50⟩ ⟨6,-5⟩ 3) (.leaf ⟨1,2⟩ ⟨182,34⟩ ⟨3,-4⟩ 3))) .skip)))
private theorem c_111 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-884736) (557056) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨208,-4⟩ ⟨3,-5⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨198,28⟩ ⟨7,-9⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨206,24⟩ ⟨7,-9⟩ 3)) (.leaf ⟨1,1⟩ ⟨162,0⟩ ⟨2,-3⟩ 7)) (.leaf ⟨1,1⟩ ⟨184,-32⟩ ⟨1,-2⟩ 4))) (.splitY3 (.leaf ⟨1,1⟩ ⟨218,-6⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨1,1⟩ ⟨184,-86⟩ ⟨0,-2⟩ 3))))
private theorem c_112 : checkTwoVarTree true (-49152) (999424) (16384) (16384) (-819200) (557056) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨70,-6⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨154,0⟩ ⟨2,-3⟩ 5) (.splitY2 (.leaf ⟨1,2⟩ ⟨128,8⟩ ⟨3,-5⟩ 5) (.leaf ⟨1,1⟩ ⟨204,32⟩ ⟨4,-9⟩ 3))) (.leaf ⟨1,1⟩ ⟨214,-4⟩ ⟨1,-2⟩ 3))) (.leaf ⟨1,1⟩ ⟨212,36⟩ ⟨4,-3⟩ 5))
private theorem c_113 : checkTwoVarTree true (-16384) (999424) (16384) (16384) (-819200) (557056) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX2 t_112 t_113
private theorem c_114 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-819200) (557056) (32768) (32768) t_114 = true := combine_splitX2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitX3 t_111 t_114
private theorem c_115 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-851968) (557056) (65536) (32768) t_115 = true := combine_splitX3 (by decide) c_111 c_114
private def t_116 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨154,-18⟩ ⟨4,-9⟩ 3)) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨214,8⟩ ⟨7,-9⟩ 5) (.leaf ⟨1,1⟩ ⟨192,-56⟩ ⟨1,-3⟩ 5)) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨218,36⟩ ⟨9,-9⟩ 5)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨134,2⟩ ⟨4,-5⟩ 3)) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨210,34⟩ ⟨6,-7⟩ 7) (.leaf ⟨1,1⟩ ⟨216,-8⟩ ⟨1,-2⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨208,0⟩ ⟨5,-6⟩ 8))))))
private theorem c_116 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-851968) (622592) (65536) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitY3 t_115 t_116
private theorem c_117 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-851968) (589824) (65536) (65536) t_117 = true := combine_splitY3 (by decide) c_115 c_116
private def t_118 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨214,-52⟩ ⟨2,-7⟩ 5) (.leaf ⟨1,0⟩ ⟨214,-48⟩ ⟨1,-6⟩ 6)) (.leaf ⟨1,0⟩ ⟨218,-20⟩ ⟨5,-11⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨202,46⟩ ⟨7,-6⟩ 5) (.leaf ⟨1,0⟩ ⟨154,-22⟩ ⟨4,-9⟩ 3)) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_118 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-884736) (557056) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-74⟩ ⟨1,-3⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,-30⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨170,-90⟩ ⟨0,-2⟩ 3)))
private theorem c_119 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-819200) (557056) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-851968) (557056) (65536) (32768) t_120 = true := combine_splitX3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨218,-48⟩ ⟨7,-15⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨218,4⟩ ⟨9,-14⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨218,-42⟩ ⟨4,-9⟩ 3) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨188,-90⟩ ⟨0,-2⟩ 7)) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,-2⟩ ⟨5,-7⟩ 5) (.leaf ⟨1,1⟩ ⟨188,-90⟩ ⟨0,-2⟩ 6))))
private theorem c_121 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-851968) (622592) (65536) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitY3 t_120 t_121
private theorem c_122 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-851968) (589824) (65536) (65536) t_122 = true := combine_splitY3 (by decide) c_120 c_121
private def t_123 : TwoVarTree := .splitY2 t_117 t_122
private theorem c_123 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-851968) (589824) (65536) (65536) t_123 = true := combine_splitY2 (by decide) c_117 c_122
private def t_124 : TwoVarTree := .splitX2 t_110 t_123
private theorem c_124 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-851968) (589824) (65536) (65536) t_124 = true := combine_splitX2 (by decide) c_110 c_123
private def t_125 : TwoVarTree := .splitY2 t_91 t_124
private theorem c_125 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-851968) (589824) (65536) (65536) t_125 = true := combine_splitY2 (by decide) c_91 c_124
private def t_126 : TwoVarTree := .splitX2 t_72 t_125
private theorem c_126 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-851968) (589824) (65536) (65536) t_126 = true := combine_splitX2 (by decide) c_72 c_125
private def t_127 : TwoVarTree := .splitY2 t_1 t_126
private theorem c_127 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-851968) (589824) (65536) (65536) t_127 = true := combine_splitY2 (by decide) c_1 c_126
private def t_128 : TwoVarTree := .splitX3 t_0 t_127
private theorem c_128 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-917504) (589824) (131072) (65536) t_128 = true := combine_splitX3 (by decide) c_0 c_127
private def t_129 : TwoVarTree := .skip
private theorem c_129 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-983040) (720896) (65536) (65536) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .skip
private theorem c_130 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-851968) (720896) (65536) (65536) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .skip
private theorem c_131 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-851968) (720896) (65536) (65536) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,-42⟩ ⟨11,-15⟩ 4)) .skip) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,0⟩ ⟨11,-9⟩ 4)) .skip) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨76,-16⟩ ⟨3,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_132 : checkTwoVarTree true (-229376) (1015808) (32768) (32768) (-851968) (720896) (65536) (65536) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,1⟩ ⟨214,-58⟩ ⟨10,-18⟩ 8) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-10⟩ 5)))) .skip))
private theorem c_133 : checkTwoVarTree true (-163840) (1015808) (32768) (32768) (-851968) (720896) (65536) (65536) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := .splitX2 t_132 t_133
private theorem c_134 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-851968) (720896) (65536) (65536) t_134 = true := combine_splitX2 (by decide) c_132 c_133
private def t_135 : TwoVarTree := .splitY2 t_131 t_134
private theorem c_135 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-851968) (720896) (65536) (65536) t_135 = true := combine_splitY2 (by decide) c_131 c_134
private def t_136 : TwoVarTree := .skip
private theorem c_136 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-851968) (720896) (65536) (65536) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6) .skip)) .skip)) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨218,-32⟩ ⟨11,-17⟩ 6) (.leaf ⟨1,1⟩ ⟨212,-86⟩ ⟨7,-14⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,6⟩ ⟨13,-16⟩ 5) (.leaf ⟨1,1⟩ ⟨218,-32⟩ ⟨10,-15⟩ 3)))) .skip))
private theorem c_137 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-851968) (720896) (65536) (65536) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨218,-30⟩ ⟨9,-13⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨1,1⟩ ⟨212,-84⟩ ⟨0,0⟩ 8)))) .skip))
private theorem c_138 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-851968) (720896) (65536) (65536) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitX2 t_137 t_138
private theorem c_139 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-851968) (720896) (65536) (65536) t_139 = true := combine_splitX2 (by decide) c_137 c_138
private def t_140 : TwoVarTree := .splitY2 t_136 t_139
private theorem c_140 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-851968) (720896) (65536) (65536) t_140 = true := combine_splitY2 (by decide) c_136 c_139
private def t_141 : TwoVarTree := .splitX2 t_135 t_140
private theorem c_141 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-851968) (720896) (65536) (65536) t_141 = true := combine_splitX2 (by decide) c_135 c_140
private def t_142 : TwoVarTree := .splitY2 t_130 t_141
private theorem c_142 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-851968) (720896) (65536) (65536) t_142 = true := combine_splitY2 (by decide) c_130 c_141
private def t_143 : TwoVarTree := .splitX3 t_129 t_142
private theorem c_143 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-917504) (720896) (131072) (65536) t_143 = true := combine_splitX3 (by decide) c_129 c_142
private def t_144 : TwoVarTree := .splitY3 t_128 t_143
private theorem c_144 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-917504) (655360) (131072) (131072) t_144 = true := combine_splitY3 (by decide) c_128 c_143

def s3_tree_86 : TwoVarTree := t_144
theorem s3_cert_86 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-917504) (655360) (131072) (131072) s3_tree_86 = true := c_144

end DualSmale
