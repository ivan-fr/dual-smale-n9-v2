import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨4,-8⟩ 4)) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨156,-16⟩ ⟨5,-11⟩ 4) (.leaf ⟨1,0⟩ ⟨150,-16⟩ ⟨4,-11⟩ 7))))
private theorem c_0 : checkTwoVarTree true (-245760) (925696) (16384) (8192) (-884736) (425984) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨170,-8⟩ ⟨4,-16⟩ 4) (.leaf ⟨1,0⟩ ⟨140,-16⟩ ⟨4,-9⟩ 8)) (.leaf ⟨1,0⟩ ⟨186,-56⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨154,0⟩ ⟨5,-10⟩ 3)) .skip) (.leaf ⟨1,0⟩ ⟨218,26⟩ ⟨9,-9⟩ 4)))
private theorem c_1 : checkTwoVarTree true (-245760) (942080) (16384) (8192) (-884736) (425984) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-245760) (933888) (16384) (16384) (-884736) (425984) (32768) (32768) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,0⟩ ⟨154,4⟩ ⟨5,-6⟩ 4))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨136,-8⟩ ⟨2,-5⟩ 5) (.leaf ⟨1,0⟩ ⟨146,-16⟩ ⟨4,-7⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨144,-4⟩ ⟨5,-10⟩ 3)))))
private theorem c_3 : checkTwoVarTree true (-212992) (925696) (16384) (8192) (-884736) (425984) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨144,-2⟩ ⟨5,-11⟩ 6) (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨5,-9⟩ 7)) (.leaf ⟨1,0⟩ ⟨180,-40⟩ ⟨2,-10⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨194,2⟩ ⟨7,-10⟩ 3) (.leaf ⟨1,0⟩ ⟨162,-18⟩ ⟨5,-9⟩ 3))))
private theorem c_4 : checkTwoVarTree true (-212992) (942080) (16384) (8192) (-884736) (425984) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-212992) (933888) (16384) (16384) (-884736) (425984) (32768) (32768) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-884736) (425984) (32768) (32768) t_6 = true := combine_splitX2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨218,-10⟩ ⟨5,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨184,-16⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨218,26⟩ ⟨6,-7⟩ 3) (.leaf ⟨1,0⟩ ⟨154,-32⟩ ⟨3,-7⟩ 4)) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_7 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-819200) (425984) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-851968) (425984) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨188,-16⟩ ⟨4,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨166,-20⟩ ⟨6,-12⟩ 4)) (.leaf ⟨1,0⟩ ⟨202,-76⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_9 : checkTwoVarTree true (-245760) (966656) (16384) (16384) (-884736) (425984) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨136,-40⟩ ⟨2,-7⟩ 3) (.leaf ⟨1,0⟩ ⟨156,-16⟩ ⟨3,-6⟩ 4)) (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨154,-16⟩ ⟨5,-12⟩ 5) (.leaf ⟨1,0⟩ ⟨146,-8⟩ ⟨5,-10⟩ 5)) (.leaf ⟨1,0⟩ ⟨196,-56⟩ ⟨2,-10⟩ 3)))
private theorem c_10 : checkTwoVarTree true (-212992) (958464) (16384) (8192) (-884736) (425984) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨198,-60⟩ ⟨2,-9⟩ 6) (.splitX3 (.leaf ⟨1,0⟩ ⟨178,-32⟩ ⟨4,-12⟩ 5) (.leaf ⟨1,1⟩ ⟨172,0⟩ ⟨0,0⟩ 3)))
private theorem c_11 : checkTwoVarTree true (-212992) (974848) (16384) (8192) (-884736) (425984) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-212992) (966656) (16384) (16384) (-884736) (425984) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-884736) (425984) (32768) (32768) t_13 = true := combine_splitX2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitX2 (.leaf ⟨1,1⟩ ⟨200,-64⟩ ⟨0,0⟩ 5) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_14 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-819200) (425984) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-851968) (425984) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_8 t_15
private theorem c_16 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-851968) (425984) (65536) (32768) t_16 = true := combine_splitY2 (by decide) c_8 c_15
private def t_17 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨4,-7⟩ 3)) .skip)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨4,-6⟩ 4) (.leaf ⟨1,0⟩ ⟨142,0⟩ ⟨4,-6⟩ 5)) (.leaf ⟨1,0⟩ ⟨184,-16⟩ ⟨4,-6⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨136,-2⟩ ⟨4,-6⟩ 6) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨3,-6⟩ 5)) (.leaf ⟨1,0⟩ ⟨156,-16⟩ ⟨3,-6⟩ 5))))
private theorem c_17 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-884736) (409600) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨5,-8⟩ 3)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨152,-14⟩ ⟨5,-7⟩ 4) (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨4,-7⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨4,-7⟩ 5) (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨3,-7⟩ 4)))))
private theorem c_18 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-884736) (442368) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-884736) (425984) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨63,6⟩ ⟨-2,-3⟩ ⟨1,1⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨208,24⟩ ⟨6,-5⟩ 6) (.leaf ⟨1,1⟩ ⟨146,-14⟩ ⟨0,-2⟩ 4))) (.leaf ⟨1,0⟩ ⟨218,34⟩ ⟨5,-4⟩ 4))
private theorem c_20 : checkTwoVarTree true (-180224) (933888) (16384) (16384) (-819200) (425984) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨64,2⟩ ⟨0,0⟩ ⟨0,1⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨158,-26⟩ ⟨2,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨152,-16⟩ ⟨2,-4⟩ 3)) (.leaf ⟨1,1⟩ ⟨154,-16⟩ ⟨1,-2⟩ 4))) (.leaf ⟨1,0⟩ ⟨218,14⟩ ⟨3,-4⟩ 5))
private theorem c_21 : checkTwoVarTree true (-147456) (933888) (16384) (16384) (-819200) (425984) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-819200) (425984) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX3 t_19 t_22
private theorem c_23 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-851968) (425984) (65536) (32768) t_23 = true := combine_splitX3 (by decide) c_19 c_22
private def t_24 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨150,-16⟩ ⟨4,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨4,-6⟩ 4)) (.leaf ⟨1,0⟩ ⟨218,-26⟩ ⟨4,-7⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨4,-10⟩ 5) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨150,-2⟩ ⟨4,-8⟩ 3))) (.leaf ⟨1,0⟩ ⟨190,-44⟩ ⟨4,-7⟩ 4)))
private theorem c_24 : checkTwoVarTree true (-180224) (958464) (16384) (8192) (-884736) (425984) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨190,-32⟩ ⟨4,-8⟩ 4) (.leaf ⟨1,1⟩ ⟨212,-12⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨178,-16⟩ ⟨4,-7⟩ 3) (.leaf ⟨1,0⟩ ⟨176,-14⟩ ⟨4,-7⟩ 4)) (.leaf ⟨1,1⟩ ⟨148,0⟩ ⟨0,0⟩ 4)))
private theorem c_25 : checkTwoVarTree true (-180224) (974848) (16384) (8192) (-884736) (425984) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-180224) (966656) (16384) (16384) (-884736) (425984) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨146,-8⟩ ⟨4,-6⟩ 4) (.leaf ⟨1,0⟩ ⟨144,2⟩ ⟨3,-6⟩ 4)) (.leaf ⟨1,1⟩ ⟨132,0⟩ ⟨1,-2⟩ 6)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨166,-32⟩ ⟨3,-7⟩ 4)))
private theorem c_27 : checkTwoVarTree true (-147456) (958464) (16384) (8192) (-884736) (425984) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨160,-32⟩ ⟨3,-6⟩ 4) (.leaf ⟨1,1⟩ ⟨166,-16⟩ ⟨1,-2⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨162,-16⟩ ⟨4,-9⟩ 4) (.leaf ⟨1,0⟩ ⟨148,-20⟩ ⟨3,-7⟩ 4)) (.leaf ⟨1,1⟩ ⟨168,0⟩ ⟨1,-2⟩ 5)))
private theorem c_28 : checkTwoVarTree true (-147456) (974848) (16384) (8192) (-884736) (425984) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-147456) (966656) (16384) (16384) (-884736) (425984) (32768) (32768) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX2 t_26 t_29
private theorem c_30 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-884736) (425984) (32768) (32768) t_30 = true := combine_splitX2 (by decide) c_26 c_29
private def t_31 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-90⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_31 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-819200) (425984) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-851968) (425984) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY2 t_23 t_32
private theorem c_33 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-851968) (425984) (65536) (32768) t_33 = true := combine_splitY2 (by decide) c_23 c_32
private def t_34 : TwoVarTree := .splitX2 t_16 t_33
private theorem c_34 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-851968) (425984) (65536) (32768) t_34 = true := combine_splitX2 (by decide) c_16 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨142,-16⟩ ⟨5,-12⟩ 3)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨208,0⟩ ⟨9,-11⟩ 4) (.leaf ⟨1,0⟩ ⟨174,-28⟩ ⟨4,-16⟩ 5))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨154,-16⟩ ⟨5,-10⟩ 3)))))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip)) .skip)))
private theorem c_35 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-884736) (491520) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨168,0⟩ ⟨9,-15⟩ 7) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨184,10⟩ ⟨9,-11⟩ 4))) (.leaf ⟨1,0⟩ ⟨196,-56⟩ ⟨0,0⟩ 7)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-20⟩ ⟨9,-14⟩ 3) (.leaf ⟨1,0⟩ ⟨216,-10⟩ ⟨9,-13⟩ 4))))
private theorem c_36 : checkTwoVarTree true (-245760) (958464) (16384) (8192) (-884736) (491520) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨218,-72⟩ ⟨5,-11⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨192,-24⟩ ⟨9,-18⟩ 4) (.leaf ⟨1,0⟩ ⟨198,-16⟩ ⟨9,-18⟩ 6)) (.leaf ⟨1,0⟩ ⟨218,-20⟩ ⟨9,-13⟩ 3)))
private theorem c_37 : checkTwoVarTree true (-245760) (974848) (16384) (8192) (-884736) (491520) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-245760) (966656) (16384) (16384) (-884736) (491520) (32768) (32768) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨208,-8⟩ ⟨7,-12⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨198,0⟩ ⟨9,-13⟩ 4) (.leaf ⟨1,0⟩ ⟨168,-16⟩ ⟨6,-13⟩ 5)))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨186,0⟩ ⟨9,-11⟩ 4) (.leaf ⟨1,0⟩ ⟨160,-16⟩ ⟨5,-11⟩ 4)) (.leaf ⟨1,1⟩ ⟨162,8⟩ ⟨0,0⟩ 6)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨200,-48⟩ ⟨4,-12⟩ 5))))
private theorem c_39 : checkTwoVarTree true (-212992) (966656) (16384) (16384) (-884736) (491520) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-884736) (491520) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY2 t_35 t_40
private theorem c_41 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-884736) (491520) (32768) (32768) t_41 = true := combine_splitY2 (by decide) c_35 c_40
private def t_42 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨150,-16⟩ ⟨5,-11⟩ 4) (.leaf ⟨1,0⟩ ⟨146,-16⟩ ⟨4,-11⟩ 5))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨156,-20⟩ ⟨4,-11⟩ 4)) .skip))))
private theorem c_42 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-901120) (475136) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨162,10⟩ ⟨6,-9⟩ 3)) .skip)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨170,-26⟩ ⟨5,-10⟩ 3) (.leaf ⟨1,0⟩ ⟨176,-16⟩ ⟨4,-8⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨122,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨218,34⟩ ⟨9,-10⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨160,-24⟩ ⟨4,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨152,-16⟩ ⟨3,-8⟩ 4)) (.leaf ⟨1,0⟩ ⟨154,-42⟩ ⟨3,-7⟩ 4))))
private theorem c_43 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-868352) (475136) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-884736) (475136) (32768) (16384) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨152,-16⟩ ⟨5,-11⟩ 6) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨186,-46⟩ ⟨2,-16⟩ 3) (.leaf ⟨1,0⟩ ⟨184,-32⟩ ⟨4,-9⟩ 4))) (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨168,-32⟩ ⟨4,-11⟩ 3) (.leaf ⟨1,0⟩ ⟨172,-48⟩ ⟨4,-9⟩ 3)) (.leaf ⟨1,0⟩ ⟨160,-32⟩ ⟨3,-9⟩ 4))))))
private theorem c_45 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-884736) (507904) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-884736) (491520) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX2 t_41 t_46
private theorem c_47 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-884736) (491520) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_41 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,22⟩ ⟨7,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨218,-12⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨172,-40⟩ ⟨4,-16⟩ 4) (.leaf ⟨1,0⟩ ⟨164,-32⟩ ⟨5,-15⟩ 5)) (.leaf ⟨1,0⟩ ⟨218,-16⟩ ⟨7,-10⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨218,-16⟩ ⟨6,-9⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_48 : checkTwoVarTree true (-245760) (933888) (16384) (16384) (-819200) (491520) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨170,-32⟩ ⟨1,-3⟩ 4) (.leaf ⟨1,0⟩ ⟨198,32⟩ ⟨7,-7⟩ 3)) (.leaf ⟨1,1⟩ ⟨178,0⟩ ⟨2,-2⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨164,-32⟩ ⟨4,-7⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨162,-12⟩ ⟨6,-9⟩ 3))) (.leaf ⟨1,0⟩ ⟨202,-72⟩ ⟨2,-10⟩ 4)))
private theorem c_49 : checkTwoVarTree true (-212992) (925696) (16384) (8192) (-819200) (491520) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨218,12⟩ ⟨7,-10⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨212,50⟩ ⟨9,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨170,-16⟩ ⟨0,0⟩ 4)))
private theorem c_50 : checkTwoVarTree true (-212992) (942080) (16384) (8192) (-819200) (491520) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-212992) (933888) (16384) (16384) (-819200) (491520) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_48 t_51
private theorem c_52 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-819200) (491520) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨218,-18⟩ ⟨6,-11⟩ 5) (.leaf ⟨1,1⟩ ⟨208,-46⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨174,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨218,0⟩ ⟨7,-10⟩ 3)) (.leaf ⟨1,1⟩ ⟨196,-24⟩ ⟨0,0⟩ 5)))
private theorem c_53 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-819200) (491520) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-819200) (491520) (32768) (32768) t_54 = true := combine_splitY2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨166,-4⟩ ⟨5,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨4,-8⟩ 4)) (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨1,-2⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨136,8⟩ ⟨3,-4⟩ 5) (.leaf ⟨1,0⟩ ⟨218,78⟩ ⟨12,-12⟩ 3))))
private theorem c_55 : checkTwoVarTree true (-180224) (925696) (16384) (8192) (-819200) (491520) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨204,-40⟩ ⟨4,-9⟩ 5) (.leaf ⟨1,1⟩ ⟨200,-20⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨182,-16⟩ ⟨5,-10⟩ 4) (.leaf ⟨1,0⟩ ⟨174,-16⟩ ⟨4,-10⟩ 4)) (.leaf ⟨1,1⟩ ⟨186,0⟩ ⟨4,-8⟩ 4)))
private theorem c_56 : checkTwoVarTree true (-180224) (942080) (16384) (8192) (-819200) (491520) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-180224) (933888) (16384) (16384) (-819200) (491520) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨4,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨158,-18⟩ ⟨4,-8⟩ 3)) (.leaf ⟨1,0⟩ ⟨144,-4⟩ ⟨3,-8⟩ 6)) (.leaf ⟨1,1⟩ ⟨124,0⟩ ⟨1,-2⟩ 7)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨208,38⟩ ⟨6,-5⟩ 3) (.leaf ⟨1,0⟩ ⟨190,64⟩ ⟨8,-5⟩ 3))))
private theorem c_58 : checkTwoVarTree true (-147456) (925696) (16384) (8192) (-819200) (491520) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨166,-32⟩ ⟨2,-4⟩ 8) (.leaf ⟨1,1⟩ ⟨194,-16⟩ ⟨1,-2⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨172,-16⟩ ⟨4,-10⟩ 6) (.leaf ⟨1,0⟩ ⟨150,-18⟩ ⟨2,-5⟩ 7)) (.leaf ⟨1,1⟩ ⟨168,0⟩ ⟨1,-3⟩ 6)))
private theorem c_59 : checkTwoVarTree true (-147456) (942080) (16384) (8192) (-819200) (491520) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-147456) (933888) (16384) (16384) (-819200) (491520) (32768) (32768) t_60 = true := combine_splitY2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-819200) (491520) (32768) (32768) t_61 = true := combine_splitX2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨180,-6⟩ ⟨2,-4⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨134,0⟩ ⟨3,-3⟩ 4) (.leaf ⟨1,0⟩ ⟨218,60⟩ ⟨11,-9⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,-34⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨218,12⟩ ⟨6,-7⟩ 3))
private theorem c_62 : checkTwoVarTree true (-180224) (966656) (16384) (16384) (-819200) (491520) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨218,-4⟩ ⟨4,-6⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨212,44⟩ ⟨8,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨192,-40⟩ ⟨2,-8⟩ 4))) (.leaf ⟨1,0⟩ ⟨218,2⟩ ⟨4,-4⟩ 3))
private theorem c_63 : checkTwoVarTree true (-147456) (966656) (16384) (16384) (-819200) (491520) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-819200) (491520) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitY2 t_61 t_64
private theorem c_65 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-819200) (491520) (32768) (32768) t_65 = true := combine_splitY2 (by decide) c_61 c_64
private def t_66 : TwoVarTree := .splitX2 t_54 t_65
private theorem c_66 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-819200) (491520) (32768) (32768) t_66 = true := combine_splitX2 (by decide) c_54 c_65
private def t_67 : TwoVarTree := .splitX3 t_47 t_66
private theorem c_67 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-851968) (491520) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_47 c_66
private def t_68 : TwoVarTree := .splitY3 t_34 t_67
private theorem c_68 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-851968) (458752) (65536) (65536) t_68 = true := combine_splitY3 (by decide) c_34 c_67
private def t_69 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨218,-58⟩ ⟨4,-8⟩ 3) (.leaf ⟨1,1⟩ ⟨192,-24⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨218,-18⟩ ⟨5,-7⟩ 7)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)))
private theorem c_69 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-851968) (425984) (65536) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-18⟩ ⟨9,-15⟩ 4)) (.leaf ⟨1,0⟩ ⟨218,-74⟩ ⟨5,-11⟩ 4))
private theorem c_70 : checkTwoVarTree true (-245760) (999424) (16384) (16384) (-884736) (491520) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨1,0⟩ ⟨210,-18⟩ ⟨9,-15⟩ 6) (.leaf ⟨1,1⟩ ⟨176,0⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨1,0⟩ ⟨218,-32⟩ ⟨6,-9⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,12⟩ ⟨12,-13⟩ 2) (.leaf ⟨1,1⟩ ⟨144,-32⟩ ⟨0,0⟩ 4))))
private theorem c_71 : checkTwoVarTree true (-212992) (999424) (16384) (16384) (-884736) (491520) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-884736) (491520) (32768) (32768) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitX2 (.leaf ⟨1,1⟩ ⟨204,-90⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨202,-84⟩ ⟨0,0⟩ 6))
private theorem c_73 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-819200) (491520) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-851968) (491520) (65536) (32768) t_74 = true := combine_splitX3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitY3 t_69 t_74
private theorem c_75 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-851968) (458752) (65536) (65536) t_75 = true := combine_splitY3 (by decide) c_69 c_74
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨214,-74⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨212,-70⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_76 : checkTwoVarTree true (-229376) (1032192) (32768) (16384) (-851968) (458752) (65536) (65536) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-229376) (1015808) (32768) (32768) (-851968) (458752) (65536) (65536) t_77 = true := combine_splitY2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨176,0⟩ ⟨0,-2⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨116,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨192,-56⟩ ⟨2,-10⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,-32⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,1⟩ ⟨136,-16⟩ ⟨0,0⟩ 8))
private theorem c_78 : checkTwoVarTree true (-180224) (999424) (16384) (16384) (-884736) (425984) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨218,14⟩ ⟨5,-5⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨192,-28⟩ ⟨4,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨162,-32⟩ ⟨0,-2⟩ 3))) (.leaf ⟨1,0⟩ ⟨218,14⟩ ⟨5,-6⟩ 3))
private theorem c_79 : checkTwoVarTree true (-147456) (999424) (16384) (16384) (-884736) (425984) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-884736) (425984) (32768) (32768) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitX2 (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,2⟩ ⟨176,-52⟩ ⟨0,0⟩ 6))
private theorem c_81 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-819200) (425984) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-851968) (425984) (65536) (32768) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,12⟩ ⟨9,-11⟩ 3) (.leaf ⟨1,0⟩ ⟨188,-32⟩ ⟨4,-8⟩ 4)) (.leaf ⟨1,1⟩ ⟨196,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨186,-16⟩ ⟨8,-11⟩ 4) (.leaf ⟨1,0⟩ ⟨170,-32⟩ ⟨4,-13⟩ 4)) (.leaf ⟨1,1⟩ ⟨142,0⟩ ⟨0,0⟩ 8)))
private theorem c_83 : checkTwoVarTree true (-180224) (991232) (16384) (8192) (-884736) (491520) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,14⟩ ⟨5,-6⟩ 3) (.leaf ⟨1,1⟩ ⟨218,-46⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-6⟩ ⟨9,-13⟩ 3) (.leaf ⟨1,1⟩ ⟨188,-16⟩ ⟨0,0⟩ 4)))
private theorem c_84 : checkTwoVarTree true (-180224) (1007616) (16384) (8192) (-884736) (491520) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-180224) (999424) (16384) (16384) (-884736) (491520) (32768) (32768) t_85 = true := combine_splitY2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨172,-32⟩ ⟨4,-10⟩ 4) (.leaf ⟨1,0⟩ ⟨160,-32⟩ ⟨3,-10⟩ 4)) (.leaf ⟨1,1⟩ ⟨170,-16⟩ ⟨1,-2⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨170,-32⟩ ⟨4,-13⟩ 5) .skip) (.leaf ⟨1,0⟩ ⟨218,-4⟩ ⟨7,-10⟩ 3)))
private theorem c_86 : checkTwoVarTree true (-147456) (991232) (16384) (8192) (-884736) (491520) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨208,-42⟩ ⟨3,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨184,-40⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨154,-48⟩ ⟨3,-11⟩ 4) (.leaf ⟨1,1⟩ ⟨186,-28⟩ ⟨2,-6⟩ 4)))
private theorem c_87 : checkTwoVarTree true (-147456) (1007616) (16384) (8192) (-884736) (491520) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-147456) (999424) (16384) (16384) (-884736) (491520) (32768) (32768) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX2 t_85 t_88
private theorem c_89 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-884736) (491520) (32768) (32768) t_89 = true := combine_splitX2 (by decide) c_85 c_88
private def t_90 : TwoVarTree := (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨218,-66⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨200,-90⟩ ⟨0,0⟩ 3)))
private theorem c_90 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-819200) (491520) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX3 t_89 t_90
private theorem c_91 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-851968) (491520) (65536) (32768) t_91 = true := combine_splitX3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitY3 t_82 t_91
private theorem c_92 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-851968) (458752) (65536) (65536) t_92 = true := combine_splitY3 (by decide) c_82 c_91
private def t_93 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨206,-52⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨204,-86⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨218,-90⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_93 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-851968) (425984) (65536) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-38⟩ ⟨5,-8⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨212,4⟩ ⟨0,0⟩ 3)))
private theorem c_94 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-851968) (491520) (65536) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-851968) (458752) (65536) (65536) t_95 = true := combine_splitY3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitY2 t_92 t_95
private theorem c_96 : checkTwoVarTree true (-163840) (1015808) (32768) (32768) (-851968) (458752) (65536) (65536) t_96 = true := combine_splitY2 (by decide) c_92 c_95
private def t_97 : TwoVarTree := .splitX2 t_77 t_96
private theorem c_97 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-851968) (458752) (65536) (65536) t_97 = true := combine_splitX2 (by decide) c_77 c_96
private def t_98 : TwoVarTree := .splitY2 t_68 t_97
private theorem c_98 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-851968) (458752) (65536) (65536) t_98 = true := combine_splitY2 (by decide) c_68 c_97

def s3_tree_80 : TwoVarTree := t_98
theorem s3_cert_80 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-851968) (458752) (65536) (65536) s3_tree_80 = true := c_98

end DualSmale
