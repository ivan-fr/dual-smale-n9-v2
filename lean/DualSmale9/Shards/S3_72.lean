import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,4⟩ ⟨27,-35⟩ 6) .skip) (.leaf ⟨0,0⟩ ⟨36,8⟩ ⟨5,-4⟩ 4))) (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨60,1⟩ ⟨8,-8⟩ 3) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-2⟩ ⟨10,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨134,14⟩ ⟨20,-15⟩ 3))))) (.splitY3 (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨218,2⟩ ⟨23,-21⟩ 3)) .skip)))))
private theorem c_0 : checkTwoVarTree true (-491520) (802816) (32768) (16384) (-884736) (425984) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-16⟩ ⟨23,-22⟩ 4) (.leaf ⟨0,0⟩ ⟨136,-40⟩ ⟨13,-41⟩ 6)) (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨10,-9⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨50,0⟩ ⟨8,-9⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨46,4⟩ ⟨5,-4⟩ 3)))
private theorem c_1 : checkTwoVarTree true (-507904) (827392) (16384) (8192) (-884736) (425984) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-14⟩ ⟨23,-21⟩ 4) (.leaf ⟨0,0⟩ ⟨146,8⟩ ⟨10,-9⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨122,16⟩ ⟨19,-16⟩ 3) (.leaf ⟨1,0⟩ ⟨202,-24⟩ ⟨22,-26⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,4⟩ ⟨10,-9⟩ 2)))
private theorem c_2 : checkTwoVarTree true (-507904) (843776) (16384) (8192) (-884736) (425984) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-507904) (835584) (16384) (16384) (-884736) (425984) (32768) (32768) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨150,0⟩ ⟨18,-24⟩ 6)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-52⟩ ⟨13,-17⟩ 3) (.leaf ⟨1,0⟩ ⟨212,-18⟩ ⟨11,-11⟩ 4))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-6⟩ ⟨23,-22⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨200,-8⟩ ⟨19,-25⟩ 3) (.leaf ⟨1,0⟩ ⟨210,-18⟩ ⟨15,-15⟩ 3)))))
private theorem c_4 : checkTwoVarTree true (-475136) (827392) (16384) (8192) (-884736) (425984) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨180,-4⟩ ⟨18,-17⟩ 6) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨142,0⟩ ⟨16,-18⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨162,0⟩ ⟨18,-18⟩ 3))) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨8,-9⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨204,-4⟩ ⟨24,-26⟩ 3)) .skip) (.leaf ⟨0,0⟩ ⟨70,6⟩ ⟨9,-9⟩ 6)))
private theorem c_5 : checkTwoVarTree true (-475136) (843776) (16384) (8192) (-884736) (425984) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-475136) (835584) (16384) (16384) (-884736) (425984) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (-491520) (835584) (32768) (16384) (-884736) (425984) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitY2 t_0 t_7
private theorem c_8 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-884736) (425984) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_0 c_7
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨182,0⟩ ⟨15,-14⟩ 6)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨32,2⟩ ⟨5,-6⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨170,-16⟩ ⟨13,-17⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨180,-16⟩ ⟨13,-15⟩ 4)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨168,0⟩ ⟨13,-13⟩ 3) .skip)) .skip))))))
private theorem c_9 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (-884736) (425984) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-884736) (425984) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_11 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-819200) (425984) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-851968) (425984) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨84,8⟩ ⟨9,-8⟩ 3) .skip))) .skip) .skip)
private theorem c_13 : checkTwoVarTree true (-491520) (802816) (32768) (16384) (-884736) (491520) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨102,0⟩ ⟨10,-11⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨152,16⟩ ⟨11,-7⟩ 3) .skip))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,-4⟩ ⟨17,-18⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨66,-2⟩ ⟨5,-6⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨122,16⟩ ⟨10,-7⟩ 4))))
private theorem c_14 : checkTwoVarTree true (-507904) (835584) (16384) (16384) (-884736) (491520) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨19,-23⟩ 4) .skip)) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨146,16⟩ ⟨19,-20⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-6⟩ ⟨23,-25⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨140,24⟩ ⟨20,-15⟩ 4) .skip))))
private theorem c_15 : checkTwoVarTree true (-475136) (835584) (16384) (16384) (-884736) (491520) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-491520) (835584) (32768) (16384) (-884736) (491520) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY2 t_13 t_16
private theorem c_17 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-884736) (491520) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨218,-26⟩ ⟨15,-16⟩ 5)) .skip)) .skip))) .skip)
private theorem c_18 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (-884736) (491520) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-884736) (491520) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨164,-32⟩ ⟨6,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨10,-7⟩ 6) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨8,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨204,-44⟩ ⟨4,-3⟩ 6)))
private theorem c_20 : checkTwoVarTree true (-507904) (802816) (16384) (16384) (-819200) (491520) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨114,-8⟩ ⟨10,-11⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨208,-56⟩ ⟨2,-3⟩ 8))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨132,-2⟩ ⟨10,-11⟩ 3) (.leaf ⟨0,0⟩ ⟨13,-3⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨10,-9⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨204,-24⟩ ⟨8,-5⟩ 3))))
private theorem c_21 : checkTwoVarTree true (-475136) (802816) (16384) (16384) (-819200) (491520) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-491520) (802816) (32768) (16384) (-819200) (491520) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨212,-24⟩ ⟨8,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨200,-36⟩ ⟨6,-5⟩ 3))
private theorem c_23 : checkTwoVarTree true (-507904) (835584) (16384) (16384) (-819200) (491520) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨5,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨168,16⟩ ⟨10,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨110,4⟩ ⟨10,-9⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨8,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-52⟩ ⟨4,-3⟩ 7)))
private theorem c_24 : checkTwoVarTree true (-475136) (835584) (16384) (16384) (-819200) (491520) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-491520) (835584) (32768) (16384) (-819200) (491520) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-819200) (491520) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) .skip))
private theorem c_27 : checkTwoVarTree true (-425984) (802816) (32768) (16384) (-819200) (491520) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨152,16⟩ ⟨18,-17⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨192,-60⟩ ⟨5,-10⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨95,-30⟩ ⟨2,-4⟩ 4)))
private theorem c_28 : checkTwoVarTree true (-442368) (827392) (16384) (8192) (-819200) (491520) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨94,10⟩ ⟨9,-8⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-64⟩ ⟨11,-24⟩ 5)) (.leaf ⟨0,0⟩ ⟨212,-32⟩ ⟨8,-9⟩ 3)))
private theorem c_29 : checkTwoVarTree true (-442368) (843776) (16384) (8192) (-819200) (491520) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-442368) (835584) (16384) (16384) (-819200) (491520) (32768) (32768) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨110,0⟩ ⟨8,-9⟩ 4) (.leaf ⟨1,0⟩ ⟨218,12⟩ ⟨11,-8⟩ 3)))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-26⟩ ⟨11,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨218,20⟩ ⟨17,-16⟩ 4)) (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨9,-9⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_31 : checkTwoVarTree true (-409600) (835584) (16384) (16384) (-819200) (491520) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-425984) (835584) (32768) (16384) (-819200) (491520) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY2 t_27 t_32
private theorem c_33 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (-819200) (491520) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_27 c_32
private def t_34 : TwoVarTree := .splitX2 t_26 t_33
private theorem c_34 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-819200) (491520) (32768) (32768) t_34 = true := combine_splitX2 (by decide) c_26 c_33
private def t_35 : TwoVarTree := .splitX3 t_19 t_34
private theorem c_35 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-851968) (491520) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_19 c_34
private def t_36 : TwoVarTree := .splitY3 t_12 t_35
private theorem c_36 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-851968) (458752) (65536) (65536) t_36 = true := combine_splitY3 (by decide) c_12 c_35
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨19,-17⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨144,6⟩ ⟨10,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨9,-9⟩ 4)))
private theorem c_37 : checkTwoVarTree true (-507904) (868352) (16384) (16384) (-884736) (425984) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-44⟩ ⟨15,-21⟩ 3) (.leaf ⟨1,0⟩ ⟨208,-12⟩ ⟨14,-15⟩ 5)) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨10,-9⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-22⟩ ⟨22,-26⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨202,8⟩ ⟨22,-18⟩ 4) (.leaf ⟨1,0⟩ ⟨218,-8⟩ ⟨22,-25⟩ 3))) (.leaf ⟨0,0⟩ ⟨106,0⟩ ⟨9,-9⟩ 3)))
private theorem c_38 : checkTwoVarTree true (-475136) (860160) (16384) (8192) (-884736) (425984) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-16⟩ ⟨22,-25⟩ 4) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨10,-11⟩ 2)))
private theorem c_39 : checkTwoVarTree true (-475136) (876544) (16384) (8192) (-884736) (425984) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-475136) (868352) (16384) (16384) (-884736) (425984) (32768) (32768) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX2 t_37 t_40
private theorem c_41 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-884736) (425984) (32768) (32768) t_41 = true := combine_splitX2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_42 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-819200) (425984) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-851968) (425984) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨72,7⟩ ⟨10,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨110,12⟩ ⟨19,-16⟩ 3)) (.leaf ⟨0,0⟩ ⟨112,-16⟩ ⟨5,-4⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨148,-2⟩ ⟨20,-23⟩ 7) (.leaf ⟨0,0⟩ ⟨80,-2⟩ ⟨5,-4⟩ 3)))
private theorem c_44 : checkTwoVarTree true (-507904) (860160) (16384) (8192) (-884736) (491520) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨9,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨44,0⟩ ⟨5,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_45 : checkTwoVarTree true (-507904) (876544) (16384) (8192) (-884736) (491520) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-507904) (868352) (16384) (16384) (-884736) (491520) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨154,14⟩ ⟨31,-29⟩ 6) .skip) (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨9,-9⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨19,-16⟩ 8))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨104,14⟩ ⟨17,-17⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-18⟩ ⟨22,-26⟩ 4)) (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨5,-4⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨23,3⟩ ⟨4,-4⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨110,12⟩ ⟨9,-9⟩ 3))))
private theorem c_47 : checkTwoVarTree true (-475136) (868352) (16384) (16384) (-884736) (491520) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-884736) (491520) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨200,4⟩ ⟨5,-3⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨208,-8⟩ ⟨8,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-44⟩ ⟨4,-3⟩ 3)))
private theorem c_49 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-819200) (491520) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-851968) (491520) (65536) (32768) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY3 t_43 t_50
private theorem c_51 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-851968) (458752) (65536) (65536) t_51 = true := combine_splitY3 (by decide) c_43 c_50
private def t_52 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨152,-60⟩ ⟨5,-13⟩ 3) (.leaf ⟨0,0⟩ ⟨90,-72⟩ ⟨2,-5⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨9,-10⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨136,2⟩ ⟨9,-10⟩ 8))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_52 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-851968) (425984) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨184,-8⟩ ⟨10,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨176,-24⟩ ⟨10,-9⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,-8⟩ ⟨11,-8⟩ 3))
private theorem c_53 : checkTwoVarTree true (-507904) (901120) (16384) (16384) (-884736) (491520) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨142,2⟩ ⟨17,-19⟩ 5) (.leaf ⟨0,0⟩ ⟨184,-8⟩ ⟨10,-9⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨124,8⟩ ⟨17,-18⟩ 5) (.leaf ⟨0,0⟩ ⟨164,16⟩ ⟨11,-8⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨10,-9⟩ 5) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨5,-4⟩ 7)))
private theorem c_54 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-884736) (491520) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-884736) (491520) (32768) (32768) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-36⟩ ⟨5,-5⟩ 2))
private theorem c_56 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-819200) (491520) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-851968) (491520) (65536) (32768) t_57 = true := combine_splitX3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitY3 t_52 t_57
private theorem c_58 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-851968) (458752) (65536) (65536) t_58 = true := combine_splitY3 (by decide) c_52 c_57
private def t_59 : TwoVarTree := .splitY2 t_51 t_58
private theorem c_59 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-851968) (458752) (65536) (65536) t_59 = true := combine_splitY2 (by decide) c_51 c_58
private def t_60 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨152,-2⟩ ⟨14,-15⟩ 7) (.leaf ⟨1,0⟩ ⟨164,-16⟩ ⟨12,-14⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨14,-15⟩ 7))) (.leaf ⟨1,0⟩ ⟨218,-50⟩ ⟨11,-15⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨210,8⟩ ⟨21,-23⟩ 6)) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_60 : checkTwoVarTree true (-442368) (860160) (16384) (8192) (-884736) (425984) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨174,-32⟩ ⟨11,-17⟩ 4) (.leaf ⟨1,0⟩ ⟨162,-16⟩ ⟨13,-17⟩ 5)) (.leaf ⟨0,0⟩ ⟨100,0⟩ ⟨9,-10⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨192,-6⟩ ⟨18,-23⟩ 3))) (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨9,-11⟩ 3)))
private theorem c_61 : checkTwoVarTree true (-442368) (876544) (16384) (8192) (-884736) (425984) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-442368) (868352) (16384) (16384) (-884736) (425984) (32768) (32768) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨212,4⟩ ⟨16,-17⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨156,0⟩ ⟨12,-11⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨172,0⟩ ⟨13,-13⟩ 3)))))
private theorem c_63 : checkTwoVarTree true (-409600) (860160) (16384) (8192) (-884736) (425984) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨12,-13⟩ 5) (.leaf ⟨1,0⟩ ⟨166,0⟩ ⟨14,-15⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨13,-16⟩ 4))) (.leaf ⟨1,0⟩ ⟨218,-32⟩ ⟨11,-14⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨160,0⟩ ⟨14,-15⟩ 3) .skip)) .skip) (.leaf ⟨1,0⟩ ⟨218,-8⟩ ⟨15,-17⟩ 7)))
private theorem c_64 : checkTwoVarTree true (-409600) (876544) (16384) (8192) (-884736) (425984) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-409600) (868352) (16384) (16384) (-884736) (425984) (32768) (32768) t_65 = true := combine_splitY2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX2 t_62 t_65
private theorem c_66 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-884736) (425984) (32768) (32768) t_66 = true := combine_splitX2 (by decide) c_62 c_65
private def t_67 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨136,-20⟩ ⟨4,-9⟩ 5) (.leaf ⟨0,0⟩ ⟨140,-44⟩ ⟨3,-3⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_67 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-819200) (425984) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-851968) (425984) (65536) (32768) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨214,-58⟩ ⟨13,-19⟩ 5) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) .skip) (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨218,-10⟩ ⟨22,-30⟩ 3)) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨144,12⟩ ⟨17,-18⟩ 3) (.leaf ⟨1,0⟩ ⟨218,0⟩ ⟨22,-18⟩ 3))))) (.splitY3 (.splitY2 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨206,-32⟩ ⟨13,-17⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))) .skip))
private theorem c_69 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-884736) (491520) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨40,-16⟩ ⟨1,-3⟩ 6) (.splitX3 (.leaf ⟨0,0⟩ ⟨70,-2⟩ ⟨5,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨184,-56⟩ ⟨4,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨162,-12⟩ ⟨5,-6⟩ 4)))
private theorem c_70 : checkTwoVarTree true (-442368) (868352) (16384) (16384) (-819200) (491520) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-48⟩ ⟨11,-17⟩ 6) (.leaf ⟨0,0⟩ ⟨156,-32⟩ ⟨4,-7⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨148,18⟩ ⟨19,-16⟩ 4) (.leaf ⟨1,0⟩ ⟨218,-12⟩ ⟨11,-10⟩ 5)) (.leaf ⟨0,0⟩ ⟨72,-17⟩ ⟨2,-6⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_71 : checkTwoVarTree true (-409600) (868352) (16384) (16384) (-819200) (491520) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-819200) (491520) (32768) (32768) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitX3 t_69 t_72
private theorem c_73 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-851968) (491520) (65536) (32768) t_73 = true := combine_splitX3 (by decide) c_69 c_72
private def t_74 : TwoVarTree := .splitY3 t_68 t_73
private theorem c_74 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-851968) (458752) (65536) (65536) t_74 = true := combine_splitY3 (by decide) c_68 c_73
private def t_75 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨9,-10⟩ 3))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_75 : checkTwoVarTree true (-442368) (901120) (16384) (16384) (-884736) (425984) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨210,-16⟩ ⟨14,-19⟩ 3) (.leaf ⟨1,0⟩ ⟨166,-16⟩ ⟨10,-18⟩ 5)) (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨7,-11⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨184,-16⟩ ⟨14,-25⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨202,32⟩ ⟨23,-23⟩ 4) (.leaf ⟨1,0⟩ ⟨174,-2⟩ ⟨12,-15⟩ 3))) (.leaf ⟨1,0⟩ ⟨218,-56⟩ ⟨9,-13⟩ 3)))
private theorem c_76 : checkTwoVarTree true (-409600) (892928) (16384) (8192) (-884736) (425984) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨218,-20⟩ ⟨11,-12⟩ 8) (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨54,0⟩ ⟨4,-5⟩ 3)))
private theorem c_77 : checkTwoVarTree true (-409600) (909312) (16384) (8192) (-884736) (425984) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-409600) (901120) (16384) (16384) (-884736) (425984) (32768) (32768) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-884736) (425984) (32768) (32768) t_79 = true := combine_splitX2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_80 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-819200) (425984) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-851968) (425984) (65536) (32768) t_81 = true := combine_splitX3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-8⟩ ⟨22,-23⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-6⟩ ⟨21,-27⟩ 4)) (.leaf ⟨0,0⟩ ⟨92,8⟩ ⟨9,-9⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨72,16⟩ ⟨9,-6⟩ 5)))
private theorem c_82 : checkTwoVarTree true (-442368) (892928) (16384) (8192) (-884736) (491520) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-8⟩ ⟨22,-25⟩ 3) (.leaf ⟨0,0⟩ ⟨134,0⟩ ⟨9,-9⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨140,6⟩ ⟨19,-25⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-28⟩ ⟨22,-26⟩ 3)) (.leaf ⟨0,0⟩ ⟨110,0⟩ ⟨9,-9⟩ 3)))
private theorem c_83 : checkTwoVarTree true (-442368) (909312) (16384) (8192) (-884736) (491520) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (-442368) (901120) (16384) (16384) (-884736) (491520) (32768) (32768) t_84 = true := combine_splitY2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨192,-8⟩ ⟨18,-25⟩ 3)) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-62⟩ ⟨11,-21⟩ 4) (.leaf ⟨1,0⟩ ⟨218,-10⟩ ⟨16,-17⟩ 4)))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨190,-40⟩ ⟨12,-27⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨44,0⟩ ⟨4,-5⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_85 : checkTwoVarTree true (-409600) (901120) (16384) (16384) (-884736) (491520) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-884736) (491520) (32768) (32768) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-40⟩ ⟨3,-2⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨148,-12⟩ ⟨5,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨162,-54⟩ ⟨3,-13⟩ 6)) (.leaf ⟨0,0⟩ ⟨172,-8⟩ ⟨5,-5⟩ 4)))
private theorem c_87 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-819200) (491520) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-851968) (491520) (65536) (32768) t_88 = true := combine_splitX3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitY3 t_81 t_88
private theorem c_89 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-851968) (458752) (65536) (65536) t_89 = true := combine_splitY3 (by decide) c_81 c_88
private def t_90 : TwoVarTree := .splitY2 t_74 t_89
private theorem c_90 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-851968) (458752) (65536) (65536) t_90 = true := combine_splitY2 (by decide) c_74 c_89
private def t_91 : TwoVarTree := .splitX2 t_59 t_90
private theorem c_91 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (-851968) (458752) (65536) (65536) t_91 = true := combine_splitX2 (by decide) c_59 c_90
private def t_92 : TwoVarTree := .splitY2 t_36 t_91
private theorem c_92 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-851968) (458752) (65536) (65536) t_92 = true := combine_splitY2 (by decide) c_36 c_91
private def t_93 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 3)) .skip) .skip)
private theorem c_93 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-884736) (425984) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨172,40⟩ ⟨19,-16⟩ 7)) .skip)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 4)))
private theorem c_94 : checkTwoVarTree true (-360448) (868352) (32768) (16384) (-884736) (409600) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨200,38⟩ ⟨19,-18⟩ 4) (.leaf ⟨1,0⟩ ⟨170,-12⟩ ⟨10,-14⟩ 3)) (.splitY2 (.leaf ⟨0,-1⟩ ⟨218,-60⟩ ⟨15,-38⟩ 3) (.leaf ⟨1,0⟩ ⟨156,0⟩ ⟨12,-14⟩ 4))) (.leaf ⟨1,0⟩ ⟨218,-26⟩ ⟨10,-14⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨218,-84⟩ ⟨0,0⟩ 3)))
private theorem c_95 : checkTwoVarTree true (-376832) (901120) (16384) (16384) (-884736) (409600) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨146,6⟩ ⟨11,-20⟩ 5)) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨162,0⟩ ⟨10,-14⟩ 5) (.leaf ⟨0,-1⟩ ⟨218,-14⟩ ⟨20,-29⟩ 4)) (.leaf ⟨1,0⟩ ⟨218,-48⟩ ⟨0,0⟩ 4)))
private theorem c_96 : checkTwoVarTree true (-344064) (901120) (16384) (16384) (-884736) (409600) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (-360448) (901120) (32768) (16384) (-884736) (409600) (32768) (16384) t_97 = true := combine_splitX2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitY2 t_94 t_97
private theorem c_98 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-884736) (409600) (32768) (16384) t_98 = true := combine_splitY2 (by decide) c_94 c_97
private def t_99 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨210,36⟩ ⟨20,-17⟩ 5)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨186,20⟩ ⟨17,-18⟩ 4) (.leaf ⟨1,0⟩ ⟨168,-16⟩ ⟨10,-18⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨172,8⟩ ⟨13,-20⟩ 3)) .skip))))
private theorem c_99 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-901120) (442368) (16384) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨11,-15⟩ 6)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨206,50⟩ ⟨20,-17⟩ 4) (.leaf ⟨1,0⟩ ⟨182,0⟩ ⟨10,-10⟩ 4)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨154,0⟩ ⟨10,-12⟩ 7)) .skip)))
private theorem c_100 : checkTwoVarTree true (-360448) (868352) (32768) (16384) (-868352) (442368) (16384) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-68⟩ ⟨8,-15⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨184,0⟩ ⟨10,-10⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨150,0⟩ ⟨10,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨190,16⟩ ⟨10,-10⟩ 3))) (.leaf ⟨1,0⟩ ⟨218,-14⟩ ⟨10,-12⟩ 7)))
private theorem c_101 : checkTwoVarTree true (-360448) (901120) (32768) (16384) (-868352) (442368) (16384) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-868352) (442368) (16384) (16384) t_102 = true := combine_splitY2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitX3 t_99 t_102
private theorem c_103 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-884736) (442368) (32768) (16384) t_103 = true := combine_splitX3 (by decide) c_99 c_102
private def t_104 : TwoVarTree := .splitY3 t_98 t_103
private theorem c_104 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-884736) (425984) (32768) (32768) t_104 = true := combine_splitY3 (by decide) c_98 c_103
private def t_105 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨144,4⟩ ⟨10,-13⟩ 4)) (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨150,2⟩ ⟨9,-13⟩ 4) .skip)))) .skip))
private theorem c_105 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-901120) (409600) (16384) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX2 (.splitY2 .skip (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 7)) .skip)
private theorem c_106 : checkTwoVarTree true (-294912) (868352) (32768) (16384) (-868352) (409600) (16384) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨1,-3⟩ 6) (.leaf ⟨1,0⟩ ⟨156,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨7,-9⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨4,-6⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨5,-9⟩ 4))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8)))
private theorem c_107 : checkTwoVarTree true (-294912) (901120) (32768) (16384) (-868352) (409600) (16384) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY2 t_106 t_107
private theorem c_108 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-868352) (409600) (16384) (16384) t_108 = true := combine_splitY2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitX3 t_105 t_108
private theorem c_109 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-884736) (409600) (32768) (16384) t_109 = true := combine_splitX3 (by decide) c_105 c_108
private def t_110 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨160,8⟩ ⟨10,-10⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨9,-15⟩ 4))) (.splitX2 (.leaf ⟨1,0⟩ ⟨210,-8⟩ ⟨10,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨150,0⟩ ⟨8,-12⟩ 3)))))))
private theorem c_110 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-884736) (442368) (32768) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY3 t_109 t_110
private theorem c_111 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-884736) (425984) (32768) (32768) t_111 = true := combine_splitY3 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitX2 t_104 t_111
private theorem c_112 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-884736) (425984) (32768) (32768) t_112 = true := combine_splitX2 (by decide) c_104 c_111
private def t_113 : TwoVarTree := .splitY2 t_93 t_112
private theorem c_113 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-884736) (425984) (32768) (32768) t_113 = true := combine_splitY2 (by decide) c_93 c_112
private def t_114 : TwoVarTree := (.leaf ⟨62,0⟩ ⟨0,0⟩ ⟨0,1⟩ 5)
private theorem c_114 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-819200) (425984) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) (.splitY2 (.leaf ⟨62,0⟩ ⟨0,0⟩ ⟨0,1⟩ 5) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_115 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-819200) (425984) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitY2 t_114 t_115
private theorem c_116 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-819200) (425984) (32768) (32768) t_116 = true := combine_splitY2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := .splitX3 t_113 t_116
private theorem c_117 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-851968) (425984) (65536) (32768) t_117 = true := combine_splitX3 (by decide) c_113 c_116
private def t_118 : TwoVarTree := .skip
private theorem c_118 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-884736) (491520) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨182,-12⟩ ⟨14,-17⟩ 4)) .skip)) .skip)) (.splitY2 (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨186,-16⟩ ⟨12,-27⟩ 4)) .skip)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-18⟩ ⟨14,-19⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨218,-44⟩ ⟨11,-19⟩ 5)) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨184,0⟩ ⟨12,-13⟩ 4)) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))))
private theorem c_119 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-884736) (475136) (32768) (16384) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-48⟩ ⟨11,-17⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip)))))
private theorem c_120 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-884736) (507904) (32768) (16384) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitY3 t_119 t_120
private theorem c_121 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-884736) (491520) (32768) (32768) t_121 = true := combine_splitY3 (by decide) c_119 c_120
private def t_122 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨182,0⟩ ⟨11,-17⟩ 4)))) .skip))) .skip)
private theorem c_122 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-884736) (491520) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitX2 t_121 t_122
private theorem c_123 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-884736) (491520) (32768) (32768) t_123 = true := combine_splitX2 (by decide) c_121 c_122
private def t_124 : TwoVarTree := .splitY2 t_118 t_123
private theorem c_124 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-884736) (491520) (32768) (32768) t_124 = true := combine_splitY2 (by decide) c_118 c_123
private def t_125 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 .skip (.leaf ⟨64,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) .skip))
private theorem c_125 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-819200) (491520) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,2⟩ ⟨15,-18⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨62,0⟩ ⟨4,-5⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_126 : checkTwoVarTree true (-376832) (860160) (16384) (8192) (-819200) (491520) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-20⟩ ⟨11,-13⟩ 4) (.leaf ⟨0,0⟩ ⟨160,-60⟩ ⟨4,-13⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-28⟩ ⟨11,-13⟩ 3) (.leaf ⟨1,0⟩ ⟨218,0⟩ ⟨11,-11⟩ 5)) (.leaf ⟨0,0⟩ ⟨26,-6⟩ ⟨1,-2⟩ 4)))
private theorem c_127 : checkTwoVarTree true (-376832) (876544) (16384) (8192) (-819200) (491520) (32768) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitY2 t_126 t_127
private theorem c_128 : checkTwoVarTree true (-376832) (868352) (16384) (16384) (-819200) (491520) (32768) (32768) t_128 = true := combine_splitY2 (by decide) c_126 c_127
private def t_129 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨192,12⟩ ⟨10,-9⟩ 5)) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-6⟩ ⟨12,-18⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨218,-90⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨212,16⟩ ⟨11,-9⟩ 3)) .skip) (.leaf ⟨1,0⟩ ⟨218,8⟩ ⟨11,-9⟩ 3))))
private theorem c_129 : checkTwoVarTree true (-344064) (868352) (16384) (16384) (-819200) (491520) (32768) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitX2 t_128 t_129
private theorem c_130 : checkTwoVarTree true (-360448) (868352) (32768) (16384) (-819200) (491520) (32768) (32768) t_130 = true := combine_splitX2 (by decide) c_128 c_129
private def t_131 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-40⟩ ⟨11,-17⟩ 3) (.leaf ⟨0,0⟩ ⟨186,-52⟩ ⟨4,-13⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨152,-52⟩ ⟨3,-13⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨124,-4⟩ ⟨9,-13⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_131 : checkTwoVarTree true (-376832) (901120) (16384) (16384) (-819200) (491520) (32768) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-4⟩ ⟨11,-11⟩ 3) (.leaf ⟨1,0⟩ ⟨218,10⟩ ⟨10,-9⟩ 4)) (.leaf ⟨0,0⟩ ⟨114,16⟩ ⟨9,-11⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-16⟩ ⟨11,-12⟩ 2) (.leaf ⟨0,0⟩ ⟨156,-20⟩ ⟨4,-7⟩ 2)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_132 : checkTwoVarTree true (-344064) (901120) (16384) (16384) (-819200) (491520) (32768) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitX2 t_131 t_132
private theorem c_133 : checkTwoVarTree true (-360448) (901120) (32768) (16384) (-819200) (491520) (32768) (32768) t_133 = true := combine_splitX2 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitY2 t_130 t_133
private theorem c_134 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-819200) (491520) (32768) (32768) t_134 = true := combine_splitY2 (by decide) c_130 c_133
private def t_135 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨204,32⟩ ⟨12,-10⟩ 3)) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 .skip (.leaf ⟨64,-1⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2))))
private theorem c_135 : checkTwoVarTree true (-294912) (868352) (32768) (16384) (-819200) (475136) (32768) (16384) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨218,38⟩ ⟨15,-18⟩ 7)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨186,0⟩ ⟨8,-16⟩ 3))))))
private theorem c_136 : checkTwoVarTree true (-294912) (868352) (32768) (16384) (-819200) (507904) (32768) (16384) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := .splitY3 t_135 t_136
private theorem c_137 : checkTwoVarTree true (-294912) (868352) (32768) (16384) (-819200) (491520) (32768) (32768) t_137 = true := combine_splitY3 (by decide) c_135 c_136
private def t_138 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,4⟩ ⟨10,-10⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨218,-90⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,6⟩ ⟨13,-19⟩ 6) (.leaf ⟨0,0⟩ ⟨32,1⟩ ⟨2,-3⟩ 4))))
private theorem c_138 : checkTwoVarTree true (-311296) (901120) (16384) (16384) (-819200) (491520) (32768) (32768) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨6,-13⟩ 3))) (.leaf ⟨1,0⟩ ⟨202,-56⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,24⟩ ⟨12,-16⟩ 5)))
private theorem c_139 : checkTwoVarTree true (-278528) (892928) (16384) (8192) (-819200) (491520) (32768) (32768) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,1⟩ ⟨148,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨216,18⟩ ⟨10,-10⟩ 7) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨216,-80⟩ ⟨0,0⟩ 5)))
private theorem c_140 : checkTwoVarTree true (-278528) (909312) (16384) (8192) (-819200) (491520) (32768) (32768) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitY2 t_139 t_140
private theorem c_141 : checkTwoVarTree true (-278528) (901120) (16384) (16384) (-819200) (491520) (32768) (32768) t_141 = true := combine_splitY2 (by decide) c_139 c_140
private def t_142 : TwoVarTree := .splitX2 t_138 t_141
private theorem c_142 : checkTwoVarTree true (-294912) (901120) (32768) (16384) (-819200) (491520) (32768) (32768) t_142 = true := combine_splitX2 (by decide) c_138 c_141
private def t_143 : TwoVarTree := .splitY2 t_137 t_142
private theorem c_143 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-819200) (491520) (32768) (32768) t_143 = true := combine_splitY2 (by decide) c_137 c_142
private def t_144 : TwoVarTree := .splitX2 t_134 t_143
private theorem c_144 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-819200) (491520) (32768) (32768) t_144 = true := combine_splitX2 (by decide) c_134 c_143
private def t_145 : TwoVarTree := .splitY2 t_125 t_144
private theorem c_145 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-819200) (491520) (32768) (32768) t_145 = true := combine_splitY2 (by decide) c_125 c_144
private def t_146 : TwoVarTree := .splitX3 t_124 t_145
private theorem c_146 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-851968) (491520) (65536) (32768) t_146 = true := combine_splitX3 (by decide) c_124 c_145
private def t_147 : TwoVarTree := .splitY3 t_117 t_146
private theorem c_147 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-851968) (458752) (65536) (65536) t_147 = true := combine_splitY3 (by decide) c_117 c_146
private def t_148 : TwoVarTree := .splitX2 t_92 t_147
private theorem c_148 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-851968) (458752) (65536) (65536) t_148 = true := combine_splitX2 (by decide) c_92 c_147

def s3_tree_72 : TwoVarTree := t_148
theorem s3_cert_72 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-851968) (458752) (65536) (65536) s3_tree_72 = true := c_148

end DualSmale
