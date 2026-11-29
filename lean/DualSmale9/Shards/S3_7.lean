import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨71,133⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨96,-8⟩ ⟨107,149⟩ 3) (.leaf ⟨0,0⟩ ⟨96,4⟩ ⟨69,150⟩ 3)))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨83,125⟩ 3) (.leaf ⟨0,0⟩ ⟨96,2⟩ ⟨91,141⟩ 4)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_0 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-491520) (819200) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨15,-19⟩ ⟨120,0⟩ 4) (.leaf ⟨0,0⟩ ⟨21,-51⟩ ⟨128,-16⟩ 3)) (.leafQ3 2)) (.splitX2 (.leafQ3 4) (.leafQ3 2)))) (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)))
private theorem c_1 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-491520) (819200) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-491520) (819200) (32768) (32768) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨76,-99⟩ ⟨128,4⟩ 7) (.leaf ⟨0,0⟩ ⟨41,-47⟩ ⟨64,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨41,-84⟩ ⟨128,0⟩ 5)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨56,-61⟩ ⟨128,10⟩ 5))) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨72,105⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨29,-42⟩ ⟨64,-5⟩ 4)))))
private theorem c_3 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-491520) (819200) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨29,-46⟩ ⟨112,-4⟩ 3) (.leafQ3 2)) (.leafQ3 4)) (.leafQ3 5)) (.leaf ⟨62,2⟩ ⟨-1,1⟩ ⟨0,-1⟩ 3)))
private theorem c_4 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-491520) (819200) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-491520) (819200) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-491520) (819200) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)
private theorem c_7 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-425984) (819200) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-458752) (819200) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 5)) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_9 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-458752) (819200) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-458752) (819200) (65536) (32768) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (-491520) (819200) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-4⟩ ⟨113,112⟩ 4) (.leafQ3 2)) (.leafQ3 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_12 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-491520) (802816) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX3 (.leafQ3 5) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-8⟩ ⟨113,117⟩ 7) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-6⟩ ⟨117,110⟩ 4) (.leafQ3 2))))
private theorem c_13 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-491520) (835584) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-491520) (819200) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-491520) (819200) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨25,-19⟩ ⟨56,0⟩ 4) (.leaf ⟨0,0⟩ ⟨87,-94⟩ ⟨128,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leafQ3 3) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨35,-45⟩ ⟨132,-12⟩ 4)) (.leaf ⟨0,0⟩ ⟨52,-41⟩ ⟨128,0⟩ 6)))))
private theorem c_16 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (-491520) (819200) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-491520) (819200) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_18 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-425984) (819200) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-458752) (819200) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX2 (.leafQ3 5) (.leafQ3 2)) (.leafQ3 7))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_20 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-458752) (819200) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-458752) (819200) (65536) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_10 t_21
private theorem c_22 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-458752) (819200) (65536) (32768) t_22 = true := combine_splitY2 (by decide) c_10 c_21
private def t_23 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨85,149⟩ 3) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨64,143⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨17,-20⟩ ⟨120,0⟩ 4) (.leaf ⟨1,0⟩ ⟨15,-21⟩ ⟨114,0⟩ 4)))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨20,2⟩ ⟨17,35⟩ 5) (.splitX3 (.leaf ⟨1,0⟩ ⟨21,-27⟩ ⟨144,0⟩ 3) (.leaf ⟨1,0⟩ ⟨23,-24⟩ ⟨140,4⟩ 3)))))
private theorem c_23 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-507904) (868352) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨96,-12⟩ ⟨91,152⟩ 3) (.leaf ⟨0,0⟩ ⟨96,-4⟩ ⟨63,154⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨17,-23⟩ ⟨136,8⟩ 4) (.leaf ⟨1,0⟩ ⟨15,-22⟩ ⟨124,2⟩ 5)))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨96,-16⟩ ⟨100,129⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨25,-58⟩ ⟨128,-6⟩ 2) (.leaf ⟨0,0⟩ ⟨48,6⟩ ⟨29,89⟩ 2)))))
private theorem c_24 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-475136) (868352) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-491520) (868352) (32768) (16384) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 2)) (.leafQ3 4)) (.leafQ3 5))
private theorem c_26 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-507904) (868352) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨15,-20⟩ ⟨144,8⟩ 4) (.leaf ⟨1,0⟩ ⟨11,-17⟩ ⟨122,0⟩ 6)) (.leafQ3 3)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨20,-21⟩ ⟨156,8⟩ 3) (.leaf ⟨1,0⟩ ⟨18,-22⟩ ⟨146,2⟩ 4)) (.leafQ3 2)))
private theorem c_27 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-475136) (860160) (16384) (8192) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨11,-15⟩ ⟨148,0⟩ 4) (.leaf ⟨1,0⟩ ⟨13,-14⟩ ⟨136,0⟩ 5)) (.leafQ3 2)) (.splitX2 (.leafQ3 5) (.leafQ3 2)))
private theorem c_28 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-475136) (876544) (16384) (8192) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-475136) (868352) (16384) (16384) t_29 = true := combine_splitY3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX3 t_26 t_29
private theorem c_30 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-491520) (868352) (32768) (16384) t_30 = true := combine_splitX3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitX2 t_25 t_30
private theorem c_31 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-491520) (868352) (32768) (16384) t_31 = true := combine_splitX2 (by decide) c_25 c_30
private def t_32 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨86,18⟩ ⟨53,154⟩ 3) (.leaf ⟨0,0⟩ ⟨23,-55⟩ ⟨128,-24⟩ 4))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨43,-54⟩ ⟨128,8⟩ 3) (.leaf ⟨1,0⟩ ⟨37,-40⟩ ⟨182,-4⟩ 4)))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨96,-12⟩ ⟨97,121⟩ 3) (.leaf ⟨0,0⟩ ⟨96,18⟩ ⟨55,170⟩ 4))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨52,-79⟩ ⟨128,0⟩ 4))))
private theorem c_32 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-491520) (868352) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX3 (.leafQ3 5) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨20,-57⟩ ⟨132,-20⟩ 6) (.leafQ3 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨39,-55⟩ ⟨146,0⟩ 3) (.leafQ3 2))) (.splitY2 (.leafQ3 6) (.leafQ3 4))))
private theorem c_33 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-491520) (868352) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-491520) (868352) (32768) (16384) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_31 t_34
private theorem c_35 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-491520) (868352) (32768) (16384) t_35 = true := combine_splitY2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨15,-21⟩ ⟨136,0⟩ 4) (.leaf ⟨1,0⟩ ⟨17,-20⟩ ⟨142,4⟩ 3))) (.splitX2 .skip (.leafQ3 5))) (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.splitX2 .skip (.leafQ3 3))))
private theorem c_36 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-507904) (901120) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨17,-23⟩ ⟨158,8⟩ 4) (.leaf ⟨1,0⟩ ⟨23,-21⟩ ⟨168,32⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨20,-24⟩ ⟨154,0⟩ 4) (.leaf ⟨1,0⟩ ⟨23,-24⟩ ⟨164,12⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨15,-15⟩ ⟨150,0⟩ 5) (.leaf ⟨1,0⟩ ⟨13,-16⟩ ⟨138,0⟩ 4))) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨19,-19⟩ ⟨168,0⟩ 4) (.leaf ⟨1,0⟩ ⟨22,-25⟩ ⟨184,20⟩ 3)))))
private theorem c_37 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-475136) (901120) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-491520) (901120) (32768) (16384) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX3 (.leafQ3 4) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leafQ3 4)) (.leafQ3 4)))
private theorem c_39 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-491520) (901120) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-491520) (901120) (32768) (16384) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leafQ3 5)) (.splitX2 .skip (.leafQ3 3))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨32,-59⟩ ⟨144,8⟩ 7) (.splitX3 (.leaf ⟨1,0⟩ ⟨23,-29⟩ ⟨192,-4⟩ 3) (.leaf ⟨1,0⟩ ⟨19,-26⟩ ⟨164,-8⟩ 3)))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨32,-57⟩ ⟨136,0⟩ 3) (.leaf ⟨0,0⟩ ⟨15,-30⟩ ⟨80,-4⟩ 5)))))
private theorem c_41 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-491520) (901120) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_42 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-491520) (901120) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-491520) (901120) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitY2 t_40 t_43
private theorem c_44 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-491520) (901120) (32768) (16384) t_44 = true := combine_splitY2 (by decide) c_40 c_43
private def t_45 : TwoVarTree := .splitY3 t_35 t_44
private theorem c_45 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-491520) (884736) (32768) (32768) t_45 = true := combine_splitY3 (by decide) c_35 c_44
private def t_46 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨21,-90⟩ ⟨128,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨96,-12⟩ ⟨98,155⟩ 3) (.leaf ⟨0,0⟩ ⟨96,6⟩ ⟨45,157⟩ 3)))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨96,2⟩ ⟨60,133⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨35,-60⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨48,4⟩ ⟨29,75⟩ 3))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_46 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-425984) (868352) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨16,-15⟩ ⟨146,16⟩ 3) (.leaf ⟨1,0⟩ ⟨18,-20⟩ ⟨162,32⟩ 3)) (.leafQ3 3)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨15,-20⟩ ⟨142,0⟩ 3) (.leaf ⟨1,0⟩ ⟨13,-21⟩ ⟨134,0⟩ 3)) (.leafQ3 3)))) (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3))
private theorem c_47 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-425984) (868352) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-425984) (868352) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨15,-42⟩ ⟨64,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨96,6⟩ ⟨73,141⟩ 4))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨51,117⟩ 6))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨71,107⟩ 3))))
private theorem c_49 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-425984) (868352) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨27,-28⟩ ⟨168,10⟩ 3) (.leaf ⟨0,0⟩ ⟨38,-57⟩ ⟨132,6⟩ 2)) (.leafQ3 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-12⟩ ⟨111,146⟩ 4) (.leafQ3 3)))
private theorem c_50 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-442368) (860160) (16384) (8192) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨25,-29⟩ ⟨188,16⟩ 3) (.leaf ⟨1,0⟩ ⟨20,-24⟩ ⟨150,2⟩ 3)) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨29,-60⟩ ⟨144,-18⟩ 5) (.leafQ3 2)))
private theorem c_51 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-442368) (876544) (16384) (8192) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-442368) (868352) (16384) (16384) t_52 = true := combine_splitY3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨20,-24⟩ ⟨150,8⟩ 3) (.leaf ⟨0,0⟩ ⟨28,-73⟩ ⟨144,-8⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨14,-16⟩ ⟨158,-2⟩ 3) (.leaf ⟨1,0⟩ ⟨14,-17⟩ ⟨158,-2⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-8⟩ ⟨85,150⟩ 4) (.leafQ3 6))))
private theorem c_53 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-409600) (868352) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-425984) (868352) (32768) (16384) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitX2 t_49 t_54
private theorem c_55 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-425984) (868352) (32768) (16384) t_55 = true := combine_splitX2 (by decide) c_49 c_54
private def t_56 : TwoVarTree := .splitY2 t_48 t_55
private theorem c_56 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-425984) (868352) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_48 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨16,-19⟩ ⟨134,8⟩ 4) (.leaf ⟨1,0⟩ ⟨12,-19⟩ ⟨118,2⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨12,-22⟩ ⟨140,0⟩ 3) (.leaf ⟨1,0⟩ ⟨10,-22⟩ ⟨136,0⟩ 4)))) (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨18,-20⟩ ⟨132,0⟩ 4) (.leaf ⟨1,0⟩ ⟨20,-24⟩ ⟨144,12⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨20,-19⟩ ⟨164,16⟩ 3) (.leaf ⟨1,0⟩ ⟨16,-22⟩ ⟨146,4⟩ 3)))))
private theorem c_57 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-442368) (901120) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨12,-22⟩ ⟨124,4⟩ 4) (.leaf ⟨1,0⟩ ⟨12,-27⟩ ⟨132,0⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨10,-25⟩ ⟨146,0⟩ 4) (.leaf ⟨1,0⟩ ⟨5,-13⟩ ⟨130,0⟩ 5)))) (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨96,-8⟩ ⟨80,151⟩ 3) (.leaf ⟨0,0⟩ ⟨3,-9⟩ ⟨16,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨13,-26⟩ ⟨146,0⟩ 3) (.leaf ⟨1,0⟩ ⟨13,-23⟩ ⟨146,0⟩ 3)))))
private theorem c_58 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-409600) (901120) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-425984) (901120) (32768) (16384) t_59 = true := combine_splitX3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨10,-15⟩ ⟨138,0⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-15⟩ ⟨132,0⟩ 3)) (.leafQ3 3)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨14,-17⟩ ⟨150,0⟩ 3) (.leaf ⟨1,0⟩ ⟨21,-20⟩ ⟨188,32⟩ 3)) (.leafQ3 3)))
private theorem c_60 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-442368) (892928) (16384) (8192) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨10,-15⟩ ⟨154,0⟩ 3) (.leaf ⟨1,0⟩ ⟨10,-13⟩ ⟨148,0⟩ 3)) .skip) (.splitX2 (.leafQ3 4) (.leafQ3 2)))
private theorem c_61 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-442368) (909312) (16384) (8192) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-442368) (901120) (16384) (16384) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨6,-13⟩ ⟨130,0⟩ 4) (.leaf ⟨1,0⟩ ⟨7,-12⟩ ⟨132,0⟩ 4)) (.leafQ3 5)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨17,-16⟩ ⟨180,28⟩ 3) (.leaf ⟨1,0⟩ ⟨12,-19⟩ ⟨148,0⟩ 3)) (.leafQ3 4)))
private theorem c_63 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-409600) (892928) (16384) (8192) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨8,-11⟩ ⟨152,0⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-12⟩ ⟨150,0⟩ 3)) (.leafQ3 3)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨10,-19⟩ ⟨180,0⟩ 3) (.leaf ⟨1,0⟩ ⟨13,-15⟩ ⟨166,4⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_64 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-409600) (909312) (16384) (8192) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-409600) (901120) (16384) (16384) t_65 = true := combine_splitY3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX3 t_62 t_65
private theorem c_66 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-425984) (901120) (32768) (16384) t_66 = true := combine_splitX3 (by decide) c_62 c_65
private def t_67 : TwoVarTree := .splitX2 t_59 t_66
private theorem c_67 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-425984) (901120) (32768) (16384) t_67 = true := combine_splitX2 (by decide) c_59 c_66
private def t_68 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨18,-29⟩ ⟨64,2⟩ 8) (.splitX3 (.leaf ⟨1,0⟩ ⟨21,-30⟩ ⟨168,0⟩ 3) (.leaf ⟨1,0⟩ ⟨21,-25⟩ ⟨152,0⟩ 3)))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨41,75⟩ 3) (.leaf ⟨1,0⟩ ⟨27,-33⟩ ⟨176,4⟩ 5))))
private theorem c_68 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-442368) (901120) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨43,-68⟩ ⟨128,12⟩ 4) (.leaf ⟨0,0⟩ ⟨23,-69⟩ ⟨132,-10⟩ 7))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨96,14⟩ ⟨48,137⟩ 3) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨65,153⟩ 3))))
private theorem c_69 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-409600) (901120) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-425984) (901120) (32768) (16384) t_70 = true := combine_splitX3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨18,-22⟩ ⟨172,0⟩ 3) (.leaf ⟨1,0⟩ ⟨23,-21⟩ ⟨182,16⟩ 3)) (.leafQ3 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨25,-28⟩ ⟨188,4⟩ 7) (.leaf ⟨1,0⟩ ⟨16,-22⟩ ⟨188,-16⟩ 6))) (.splitY2 (.leafQ3 6) (.leafQ3 4)))
private theorem c_71 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-442368) (901120) (16384) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨16,-26⟩ ⟨164,0⟩ 3) (.leaf ⟨1,0⟩ ⟨18,-22⟩ ⟨170,8⟩ 3)) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨16,-28⟩ ⟨65,11⟩ 6) (.leafQ3 3)))
private theorem c_72 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-409600) (892928) (16384) (8192) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨14,-19⟩ ⟨182,0⟩ 3) (.leaf ⟨1,0⟩ ⟨15,-19⟩ ⟨176,-2⟩ 3)) (.leafQ3 3)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨22,-27⟩ ⟨204,0⟩ 3) (.leaf ⟨1,0⟩ ⟨20,-27⟩ ⟨196,-4⟩ 3)) (.leafQ3 2)))
private theorem c_73 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-409600) (909312) (16384) (8192) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-409600) (901120) (16384) (16384) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX3 t_71 t_74
private theorem c_75 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-425984) (901120) (32768) (16384) t_75 = true := combine_splitX3 (by decide) c_71 c_74
private def t_76 : TwoVarTree := .splitX2 t_70 t_75
private theorem c_76 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-425984) (901120) (32768) (16384) t_76 = true := combine_splitX2 (by decide) c_70 c_75
private def t_77 : TwoVarTree := .splitY2 t_67 t_76
private theorem c_77 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-425984) (901120) (32768) (16384) t_77 = true := combine_splitY2 (by decide) c_67 c_76
private def t_78 : TwoVarTree := .splitY3 t_56 t_77
private theorem c_78 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-425984) (884736) (32768) (32768) t_78 = true := combine_splitY3 (by decide) c_56 c_77
private def t_79 : TwoVarTree := .splitX3 t_45 t_78
private theorem c_79 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-458752) (884736) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_45 c_78
private def t_80 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 3)) .skip) (.splitX2 (.leafQ3 4) .skip)) (.splitY2 .skip (.leafQ3 6)))
private theorem c_80 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-491520) (884736) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) (.leaf ⟨65,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 5) (.leafQ3 3))) (.leafQ3 3)))
private theorem c_81 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-425984) (868352) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 4)) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) .skip))
private theorem c_82 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-425984) (901120) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-425984) (884736) (32768) (32768) t_83 = true := combine_splitY3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX3 t_80 t_83
private theorem c_84 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-458752) (884736) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_80 c_83
private def t_85 : TwoVarTree := .splitX2 t_79 t_84
private theorem c_85 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-458752) (884736) (65536) (32768) t_85 = true := combine_splitX2 (by decide) c_79 c_84
private def t_86 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 7) (.leafQ3 4)))) (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 4))))
private theorem c_86 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-491520) (868352) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 4))) (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 3))))
private theorem c_87 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-491520) (901120) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-491520) (884736) (32768) (32768) t_88 = true := combine_splitY3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .skip
private theorem c_89 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (-425984) (884736) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨48,-2⟩ ⟨52,69⟩ 3) (.leafQ3 3)) (.leaf ⟨0,0⟩ ⟨35,-53⟩ ⟨128,-10⟩ 8)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨29,-57⟩ ⟨132,-22⟩ 3) (.leaf ⟨1,0⟩ ⟨21,-29⟩ ⟨186,-26⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨15,-27⟩ ⟨60,-10⟩ 2) (.leaf ⟨1,0⟩ ⟨21,-38⟩ ⟨182,-48⟩ 4))))
private theorem c_90 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-442368) (868352) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨48,-8⟩ ⟨49,55⟩ 3) (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨43,71⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨28,-32⟩ ⟨172,-4⟩ 5) (.leaf ⟨1,0⟩ ⟨19,-28⟩ ⟨166,-16⟩ 7))) (.splitX2 (.leaf ⟨0,0⟩ ⟨38,-83⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨43,-49⟩ ⟨126,14⟩ 3) (.leaf ⟨1,0⟩ ⟨21,-35⟩ ⟨160,-32⟩ 4))))
private theorem c_91 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-409600) (868352) (16384) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-425984) (868352) (32768) (16384) t_92 = true := combine_splitX3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 7) (.leafQ3 4)) (.leafQ3 4))
private theorem c_93 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-442368) (901120) (16384) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨20,-36⟩ ⟨156,-16⟩ 5) (.leaf ⟨1,0⟩ ⟨21,-28⟩ ⟨208,-14⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨96,6⟩ ⟨95,150⟩ 3) (.leaf ⟨1,0⟩ ⟨25,-33⟩ ⟨208,-28⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨22,-32⟩ ⟨180,-16⟩ 5) (.leafQ3 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨20,-37⟩ ⟨162,-32⟩ 4) (.leaf ⟨1,0⟩ ⟨19,-30⟩ ⟨218,-42⟩ 5))))
private theorem c_94 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-409600) (901120) (16384) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-425984) (901120) (32768) (16384) t_95 = true := combine_splitX3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitY3 t_92 t_95
private theorem c_96 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-425984) (884736) (32768) (32768) t_96 = true := combine_splitY3 (by decide) c_92 c_95
private def t_97 : TwoVarTree := .splitX2 t_89 t_96
private theorem c_97 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-425984) (884736) (32768) (32768) t_97 = true := combine_splitX2 (by decide) c_89 c_96
private def t_98 : TwoVarTree := .skip
private theorem c_98 : checkTwoVarTree true (-1015808) (491520) (32768) (32768) (-425984) (884736) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨80,-8⟩ ⟨143,126⟩ 4))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨48,-2⟩ ⟨60,69⟩ 2) (.leaf ⟨0,0⟩ ⟨48,2⟩ ⟨60,85⟩ 3))) (.leaf ⟨0,0⟩ ⟨51,-77⟩ ⟨128,0⟩ 5)))
private theorem c_99 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-425984) (868352) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.leafQ3 3))))
private theorem c_100 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-425984) (901120) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-425984) (884736) (32768) (32768) t_101 = true := combine_splitY3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitX2 t_98 t_101
private theorem c_102 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (-425984) (884736) (32768) (32768) t_102 = true := combine_splitX2 (by decide) c_98 c_101
private def t_103 : TwoVarTree := .splitY2 t_97 t_102
private theorem c_103 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-425984) (884736) (32768) (32768) t_103 = true := combine_splitY2 (by decide) c_97 c_102
private def t_104 : TwoVarTree := .splitX3 t_88 t_103
private theorem c_104 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-458752) (884736) (65536) (32768) t_104 = true := combine_splitX3 (by decide) c_88 c_103
private def t_105 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4)) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_105 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-491520) (884736) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 5)) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2)))
private theorem c_106 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-425984) (868352) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) .skip) (.splitX2 (.leafQ3 5) (.leafQ3 2)))
private theorem c_107 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-425984) (901120) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY3 t_106 t_107
private theorem c_108 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-425984) (884736) (32768) (32768) t_108 = true := combine_splitY3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitX3 t_105 t_108
private theorem c_109 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-458752) (884736) (65536) (32768) t_109 = true := combine_splitX3 (by decide) c_105 c_108
private def t_110 : TwoVarTree := .splitX2 t_104 t_109
private theorem c_110 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-458752) (884736) (65536) (32768) t_110 = true := combine_splitX2 (by decide) c_104 c_109
private def t_111 : TwoVarTree := .splitY2 t_85 t_110
private theorem c_111 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-458752) (884736) (65536) (32768) t_111 = true := combine_splitY2 (by decide) c_85 c_110
private def t_112 : TwoVarTree := .splitY3 t_22 t_111
private theorem c_112 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-458752) (851968) (65536) (65536) t_112 = true := combine_splitY3 (by decide) c_22 c_111

def s3_tree_7 : TwoVarTree := t_112
theorem s3_cert_7 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-458752) (851968) (65536) (65536) s3_tree_7 = true := c_112

end DualSmale
