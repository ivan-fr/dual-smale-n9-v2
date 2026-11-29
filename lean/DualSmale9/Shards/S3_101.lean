import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (-196608) (950272) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_1 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-229376) (933888) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨80,-8⟩ ⟨131,136⟩ 3) (.leaf ⟨0,0⟩ ⟨25,-47⟩ ⟨140,-20⟩ 3))) .skip) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨96,-8⟩ ⟨121,156⟩ 2) (.leaf ⟨0,0⟩ ⟨26,-39⟩ ⟨112,0⟩ 3))) .skip)) (.splitX3 (.leafQ3 4) (.splitY3 (.leafQ3 7) (.leafQ3 3))))
private theorem c_2 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-229376) (933888) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-229376) (933888) (32768) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leafQ3 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨9,-24⟩ ⟨214,-66⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-18⟩ ⟨218,-54⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨17,-28⟩ ⟨218,-42⟩ 3) (.leaf ⟨1,0⟩ ⟨10,-21⟩ ⟨218,-76⟩ 3)))))
private theorem c_4 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-229376) (966656) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.leafQ3 2) (.leafQ3 3))
private theorem c_5 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-229376) (966656) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-229376) (966656) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨24,-44⟩ ⟨212,-46⟩ 3) .skip) (.splitY2 (.leafQ3 4) .skip)) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨19,-36⟩ ⟨200,-56⟩ 4) .skip) (.splitY2 (.leaf ⟨1,0⟩ ⟨19,-29⟩ ⟨218,-54⟩ 3) .skip))) (.splitX3 (.leafQ3 2) (.leafQ3 3)))
private theorem c_7 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-229376) (966656) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-229376) (966656) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY3 t_3 t_8
private theorem c_9 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-229376) (950272) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_3 c_8
private def t_10 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_10 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-163840) (933888) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨13,-16⟩ ⟨218,4⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨24,-33⟩ ⟨120,16⟩ 4) (.leaf ⟨1,0⟩ ⟨14,-17⟩ ⟨218,-6⟩ 2))) (.leafQ3 4))
private theorem c_11 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-180224) (933888) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨9,-15⟩ ⟨208,-36⟩ 4) (.leaf ⟨1,1⟩ ⟨5,-6⟩ ⟨162,0⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨9,-18⟩ ⟨192,-64⟩ 4) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨144,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨10,-15⟩ ⟨218,-16⟩ 5))
private theorem c_12 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-147456) (933888) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-163840) (933888) (32768) (16384) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX2 t_10 t_13
private theorem c_14 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-163840) (933888) (32768) (16384) t_14 = true := combine_splitX2 (by decide) c_10 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨96,-4⟩ ⟨103,160⟩ 3) (.leaf ⟨1,0⟩ ⟨18,-32⟩ ⟨200,-52⟩ 3))) .skip) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨31,-65⟩ ⟨128,-6⟩ 3) (.leaf ⟨1,0⟩ ⟨18,-29⟩ ⟨212,-40⟩ 3))) .skip))
private theorem c_15 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (-163840) (933888) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨18,-20⟩ ⟨170,2⟩ 5) (.leaf ⟨1,1⟩ ⟨12,-18⟩ ⟨174,-16⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨31,-55⟩ ⟨148,-12⟩ 3) (.leaf ⟨1,1⟩ ⟨14,-24⟩ ⟨170,-28⟩ 4))) (.splitY2 (.leafQ3 4) (.leafQ3 6)))
private theorem c_16 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (-180224) (933888) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨21,-24⟩ ⟨218,4⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨48,-8⟩ ⟨69,75⟩ 3) (.leaf ⟨1,1⟩ ⟨16,-20⟩ ⟨182,-6⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨12,-14⟩ ⟨148,-4⟩ 4) (.leaf ⟨1,1⟩ ⟨10,-14⟩ ⟨198,-10⟩ 4)) (.leaf ⟨1,0⟩ ⟨22,-29⟩ ⟨218,-16⟩ 3)))
private theorem c_17 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (-147456) (933888) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (-163840) (933888) (32768) (16384) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-163840) (933888) (32768) (16384) t_19 = true := combine_splitX2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := .splitY2 t_14 t_19
private theorem c_20 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-163840) (933888) (32768) (16384) t_20 = true := combine_splitY2 (by decide) c_14 c_19
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨8,-23⟩ ⟨182,-52⟩ 4) (.leaf ⟨1,1⟩ ⟨8,-10⟩ ⟨144,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨21,-26⟩ ⟨218,-2⟩ 4)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨11,-11⟩ ⟨164,12⟩ 3) (.leaf ⟨1,1⟩ ⟨9,-12⟩ ⟨136,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨12,-17⟩ ⟨218,-6⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨21,-26⟩ ⟨218,0⟩ 3) (.leaf ⟨1,1⟩ ⟨10,-11⟩ ⟨172,0⟩ 4))))
private theorem c_21 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-180224) (966656) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨14,-17⟩ ⟨218,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨146,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨16,-22⟩ ⟨218,-2⟩ 4)))
private theorem c_22 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-147456) (966656) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-163840) (966656) (32768) (16384) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitX3 (.leafQ3 4) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leafQ3 3)))
private theorem c_24 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-163840) (966656) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-163840) (966656) (32768) (16384) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨23,-31⟩ ⟨218,-8⟩ 3) .skip)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨13,-15⟩ ⟨174,0⟩ 4)) .skip))) (.splitX3 (.leafQ3 6) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨12,-20⟩ ⟨218,-30⟩ 3) (.leafQ3 6)) (.leaf ⟨1,0⟩ ⟨12,-20⟩ ⟨218,-36⟩ 6))))
private theorem c_26 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-163840) (966656) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-163840) (966656) (32768) (16384) t_27 = true := combine_splitY2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY3 t_20 t_27
private theorem c_28 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-163840) (950272) (32768) (32768) t_28 = true := combine_splitY3 (by decide) c_20 c_27
private def t_29 : TwoVarTree := .splitX3 t_9 t_28
private theorem c_29 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-196608) (950272) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_9 c_28
private def t_30 : TwoVarTree := .splitX2 t_0 t_29
private theorem c_30 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-196608) (950272) (65536) (32768) t_30 = true := combine_splitX2 (by decide) c_0 c_29
private def t_31 : TwoVarTree := .skip
private theorem c_31 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (-196608) (1015808) (65536) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨9,-18⟩ ⟨218,-74⟩ 7) (.leafQ3 3))) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 5) (.splitY3 (.splitY2 (.leafQ3 5) .skip) (.leafQ3 4))) (.leafQ3 3)))
private theorem c_32 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-229376) (999424) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 2)))
private theorem c_33 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-229376) (1032192) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-229376) (1015808) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨11,-18⟩ ⟨218,-38⟩ 4) (.leaf ⟨1,0⟩ ⟨11,-17⟩ ⟨218,-22⟩ 4)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨134,0⟩ 6) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨208,0⟩ 5)) (.splitX2 (.leaf ⟨1,0⟩ ⟨15,-21⟩ ⟨218,-12⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-17⟩ ⟨218,-48⟩ 3))) (.leaf ⟨1,0⟩ ⟨9,-14⟩ ⟨218,-36⟩ 4)))
private theorem c_35 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-163840) (999424) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX3 (.leafQ3 3) (.leafQ3 3))
private theorem c_36 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-163840) (999424) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-163840) (999424) (32768) (16384) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨12,-15⟩ ⟨178,-16⟩ 4)) .skip) (.splitY2 (.leafQ3 5) .skip)) (.splitY3 (.leaf ⟨1,0⟩ ⟨18,-27⟩ ⟨218,-26⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_38 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-163840) (999424) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-163840) (999424) (32768) (16384) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨4,-13⟩ ⟨218,-90⟩ 5) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 8)) (.leafQ3 3)) (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,1⟩ ⟨5,-11⟩ ⟨218,-62⟩ 8))) (.leafQ3 4)))
private theorem c_40 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-163840) (1032192) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-163840) (1015808) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX3 t_34 t_41
private theorem c_42 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-196608) (1015808) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_34 c_41
private def t_43 : TwoVarTree := .splitX2 t_31 t_42
private theorem c_43 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-196608) (1015808) (65536) (32768) t_43 = true := combine_splitX2 (by decide) c_31 c_42
private def t_44 : TwoVarTree := .splitY3 t_30 t_43
private theorem c_44 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-196608) (983040) (65536) (65536) t_44 = true := combine_splitY3 (by decide) c_30 c_43
private def t_45 : TwoVarTree := .skip
private theorem c_45 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (-196608) (983040) (65536) (65536) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 .skip (.splitX3 (.leafQ3 4) (.splitY2 (.splitX2 .skip (.leafQ3 2)) (.splitX2 .skip (.leafQ3 2))))) (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 4)))) .skip)
private theorem c_46 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-229376) (950272) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .skip
private theorem c_47 : checkTwoVarTree true (-884736) (688128) (32768) (32768) (-163840) (950272) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨19,-25⟩ ⟨64,0⟩ 3))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨39,-50⟩ ⟨136,16⟩ 4) (.leaf ⟨0,0⟩ ⟨23,-52⟩ ⟨144,-24⟩ 5)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨21,-24⟩ ⟨64,0⟩ 4))))
private theorem c_48 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (-163840) (933888) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 7) (.leafQ3 3)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨21,-28⟩ ⟨212,-16⟩ 6) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨116,151⟩ 4)) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6)))
private theorem c_49 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (-163840) (966656) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (-163840) (950272) (32768) (32768) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX2 t_47 t_50
private theorem c_51 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-163840) (950272) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_47 c_50
private def t_52 : TwoVarTree := .skip
private theorem c_52 : checkTwoVarTree true (-851968) (753664) (65536) (32768) (-163840) (950272) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-163840) (950272) (32768) (32768) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX3 t_46 t_53
private theorem c_54 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-196608) (950272) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_46 c_53
private def t_55 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 4)) .skip) (.splitY2 (.splitX2 .skip (.leafQ3 2)) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 5))) .skip) (.splitY2 (.splitX2 .skip (.leafQ3 6)) .skip)))
private theorem c_55 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-196608) (1015808) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-196608) (983040) (65536) (65536) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX2 t_45 t_56
private theorem c_57 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (-196608) (983040) (65536) (65536) t_57 = true := combine_splitX2 (by decide) c_45 c_56
private def t_58 : TwoVarTree := .splitY2 t_44 t_57
private theorem c_58 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (-196608) (983040) (65536) (65536) t_58 = true := combine_splitY2 (by decide) c_44 c_57

def s3_tree_101 : TwoVarTree := t_58
theorem s3_cert_101 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (-196608) (983040) (65536) (65536) s3_tree_101 = true := c_58

end DualSmale
