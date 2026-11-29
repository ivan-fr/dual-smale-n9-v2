import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_0 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-327680) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)
private theorem c_1 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-360448) (868352) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨13,-16⟩ ⟨140,12⟩ 3) (.leaf ⟨0,-1⟩ ⟨25,-56⟩ ⟨218,-18⟩ 2)))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨20,-89⟩ ⟨128,0⟩ 5) (.splitX3 (.leaf ⟨1,0⟩ ⟨17,-19⟩ ⟨152,16⟩ 3) (.leaf ⟨1,0⟩ ⟨13,-18⟩ ⟨130,2⟩ 3)))))
private theorem c_2 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-376832) (901120) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨9,-23⟩ ⟨132,2⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-23⟩ ⟨132,0⟩ 3)))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨112,-16⟩ ⟨64,141⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨12,-22⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨96,-8⟩ ⟨53,142⟩ 3)))))
private theorem c_3 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-344064) (901120) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-360448) (901120) (32768) (16384) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-360448) (884736) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)
private theorem c_6 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-360448) (868352) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨13,-14⟩ ⟨138,0⟩ 4) (.leaf ⟨1,0⟩ ⟨10,-15⟩ ⟨130,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨10,-13⟩ ⟨154,-2⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-11⟩ ⟨144,0⟩ 3))))
private theorem c_7 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-376832) (892928) (16384) (8192) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨11,-12⟩ ⟨156,16⟩ 3) (.leaf ⟨1,0⟩ ⟨7,-11⟩ ⟨132,0⟩ 3)) (.leafQ3 8)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨10,-19⟩ ⟨156,0⟩ 3) (.leaf ⟨1,0⟩ ⟨13,-17⟩ ⟨162,16⟩ 3)) (.leafQ3 5)))
private theorem c_8 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-376832) (909312) (16384) (8192) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-376832) (901120) (16384) (16384) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)
private theorem c_10 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-344064) (892928) (16384) (8192) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨11,-21⟩ ⟨184,32⟩ 3) (.leaf ⟨1,0⟩ ⟨4,-9⟩ ⟨132,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨144,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨152,0⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨9,-16⟩ ⟨140,0⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-16⟩ ⟨142,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨150,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨158,0⟩ 3))))
private theorem c_11 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-344064) (909312) (16384) (8192) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-344064) (901120) (16384) (16384) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX3 t_9 t_12
private theorem c_13 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-360448) (901120) (32768) (16384) t_13 = true := combine_splitX3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitY3 t_6 t_13
private theorem c_14 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-360448) (884736) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_6 c_13
private def t_15 : TwoVarTree := .splitX2 t_5 t_14
private theorem c_15 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-360448) (884736) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_5 c_14
private def t_16 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨37,-117⟩ ⟨128,-24⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_16 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-360448) (868352) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨120,-14⟩ ⟨84,157⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨19,-27⟩ ⟨156,4⟩ 3) (.leaf ⟨1,0⟩ ⟨16,-23⟩ ⟨138,0⟩ 3)))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨47,-83⟩ ⟨128,2⟩ 3) (.leaf ⟨0,0⟩ ⟨96,14⟩ ⟨41,148⟩ 3))))
private theorem c_17 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-376832) (901120) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,-1⟩ ⟨39,-81⟩ ⟨218,-26⟩ 3) (.leaf ⟨0,0⟩ ⟨17,-84⟩ ⟨128,-22⟩ 4))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨64,4⟩ ⟨33,73⟩ 3) (.leaf ⟨0,0⟩ ⟨41,-81⟩ ⟨128,0⟩ 3))))
private theorem c_18 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-344064) (901120) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-360448) (901120) (32768) (16384) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY3 t_16 t_19
private theorem c_20 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-360448) (884736) (32768) (32768) t_20 = true := combine_splitY3 (by decide) c_16 c_19
private def t_21 : TwoVarTree := (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)
private theorem c_21 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-360448) (868352) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨17,-19⟩ ⟨154,2⟩ 3) (.leaf ⟨1,0⟩ ⟨15,-21⟩ ⟨144,2⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨10,-15⟩ ⟨148,-16⟩ 3) (.leaf ⟨1,0⟩ ⟨11,-15⟩ ⟨156,-2⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨19,-29⟩ ⟨64,14⟩ 6) (.splitX3 (.leaf ⟨1,0⟩ ⟨14,-22⟩ ⟨174,-14⟩ 3) (.leaf ⟨1,0⟩ ⟨13,-18⟩ ⟨156,-12⟩ 3))))
private theorem c_22 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-376832) (892928) (16384) (8192) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨15,-19⟩ ⟨164,0⟩ 3) (.leaf ⟨1,0⟩ ⟨20,-23⟩ ⟨188,32⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨19,-26⟩ ⟨182,0⟩ 3) (.leaf ⟨1,0⟩ ⟨19,-24⟩ ⟨170,4⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_23 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-376832) (909312) (16384) (8192) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-376832) (901120) (16384) (16384) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨13,-17⟩ ⟨144,0⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-16⟩ ⟨144,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨11,-15⟩ ⟨172,0⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-13⟩ ⟨170,-2⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨20,-30⟩ ⟨184,16⟩ 3) (.leaf ⟨1,0⟩ ⟨13,-21⟩ ⟨138,-8⟩ 3)) (.leaf ⟨1,0⟩ ⟨19,-16⟩ ⟨204,32⟩ 6))))
private theorem c_25 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-344064) (901120) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-360448) (901120) (32768) (16384) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY3 t_21 t_26
private theorem c_27 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-360448) (884736) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitX2 t_20 t_27
private theorem c_28 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-360448) (884736) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_20 c_27
private def t_29 : TwoVarTree := .splitY2 t_15 t_28
private theorem c_29 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-360448) (884736) (32768) (32768) t_29 = true := combine_splitY2 (by decide) c_15 c_28
private def t_30 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨41,-121⟩ ⟨128,0⟩ 7))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨45,120⟩ 4))))) (.splitY2 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))))
private theorem c_30 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-294912) (884736) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-327680) (884736) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_32 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-360448) (868352) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leaf ⟨62,0⟩ ⟨0,1⟩ ⟨-1,-1⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leaf ⟨62,-2⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.leafQ3 4))) .skip))
private theorem c_33 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-360448) (901120) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-360448) (884736) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨62,-2⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.splitX3 (.leafQ3 3) (.leafQ3 3)))))
private theorem c_35 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-294912) (884736) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-327680) (884736) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX2 t_31 t_36
private theorem c_37 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-327680) (884736) (65536) (32768) t_37 = true := combine_splitX2 (by decide) c_31 c_36
private def t_38 : TwoVarTree := .skip
private theorem c_38 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (-360448) (884736) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_39 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-360448) (868352) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨46,-69⟩ ⟨144,24⟩ 3) (.leaf ⟨1,0⟩ ⟨20,-29⟩ ⟨192,-8⟩ 7)) (.splitX2 (.leaf ⟨0,0⟩ ⟨43,-66⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨20,-36⟩ ⟨192,-28⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨21,-59⟩ ⟨128,-16⟩ 5) (.leafQ3 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨80,8⟩ ⟨63,138⟩ 3) (.leaf ⟨1,0⟩ ⟨20,-32⟩ ⟨210,-24⟩ 4))))
private theorem c_40 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-376832) (901120) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-4⟩ ⟨73,133⟩ 3) (.leaf ⟨1,0⟩ ⟨19,-23⟩ ⟨164,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-20⟩ ⟨114,127⟩ 2) (.leaf ⟨1,0⟩ ⟨19,-30⟩ ⟨162,-16⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨18,-29⟩ ⟨154,-6⟩ 5) (.leaf ⟨1,0⟩ ⟨13,-22⟩ ⟨162,-16⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨31,-64⟩ ⟨120,-8⟩ 3) (.leaf ⟨1,0⟩ ⟨19,-25⟩ ⟨176,-16⟩ 4))))
private theorem c_41 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-344064) (901120) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-360448) (901120) (32768) (16384) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY3 t_39 t_42
private theorem c_43 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-360448) (884736) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .splitX2 t_38 t_43
private theorem c_44 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-360448) (884736) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_38 c_43
private def t_45 : TwoVarTree := .skip
private theorem c_45 : checkTwoVarTree true (-1015808) (491520) (32768) (32768) (-360448) (884736) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨96,-4⟩ ⟨89,126⟩ 8)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨73,105⟩ 7)) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨49,-78⟩ ⟨128,-8⟩ 6)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨83,97⟩ 4)))
private theorem c_46 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-360448) (868352) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨80,-2⟩ ⟨91,142⟩ 3) (.leaf ⟨1,0⟩ ⟨20,-39⟩ ⟨204,-48⟩ 4))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨36,-51⟩ ⟨124,0⟩ 2) (.leaf ⟨0,0⟩ ⟨80,-8⟩ ⟨125,137⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨48,-4⟩ ⟨51,73⟩ 3) (.leaf ⟨1,0⟩ ⟨20,-36⟩ ⟨180,-32⟩ 4))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨43,-83⟩ ⟨128,0⟩ 3))))
private theorem c_47 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-360448) (901120) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-360448) (884736) (32768) (32768) t_48 = true := combine_splitY3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX2 t_45 t_48
private theorem c_49 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (-360448) (884736) (32768) (32768) t_49 = true := combine_splitX2 (by decide) c_45 c_48
private def t_50 : TwoVarTree := .splitY2 t_44 t_49
private theorem c_50 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-360448) (884736) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_44 c_49
private def t_51 : TwoVarTree := .skip
private theorem c_51 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (-294912) (884736) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)
private theorem c_52 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-294912) (868352) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨43,-90⟩ ⟨128,0⟩ 2) (.leaf ⟨1,0⟩ ⟨26,-37⟩ ⟨200,12⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨18,-26⟩ ⟨150,-2⟩ 6) (.splitX3 (.leaf ⟨1,0⟩ ⟨9,-19⟩ ⟨148,-24⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-19⟩ ⟨152,-24⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨27,-82⟩ ⟨128,-18⟩ 3) (.leaf ⟨1,0⟩ ⟨19,-29⟩ ⟨194,-8⟩ 6))))
private theorem c_53 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-311296) (901120) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨6,-89⟩ ⟨132,-38⟩ 3) (.leaf ⟨1,0⟩ ⟨12,-19⟩ ⟨154,-4⟩ 5))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨51,117⟩ 4) (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨18,-22⟩ ⟨164,0⟩ 4))))
private theorem c_54 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-278528) (901120) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-294912) (901120) (32768) (16384) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY3 t_52 t_55
private theorem c_56 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-294912) (884736) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .splitX2 t_51 t_56
private theorem c_57 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-294912) (884736) (32768) (32768) t_57 = true := combine_splitX2 (by decide) c_51 c_56
private def t_58 : TwoVarTree := .skip
private theorem c_58 : checkTwoVarTree true (-1015808) (491520) (32768) (32768) (-294912) (884736) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨71,-89⟩ ⟨144,12⟩ 6)) (.leaf ⟨0,0⟩ ⟨22,-59⟩ ⟨64,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_59 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-294912) (868352) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨49,-65⟩ ⟨128,16⟩ 3) (.leaf ⟨1,0⟩ ⟨19,-36⟩ ⟨180,-24⟩ 4))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨52,-75⟩ ⟨128,0⟩ 4))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨77,128⟩ 3) (.leaf ⟨0,0⟩ ⟨32,-71⟩ ⟨134,0⟩ 3))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨112,-12⟩ ⟨85,131⟩ 7))))
private theorem c_60 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-294912) (901120) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-294912) (884736) (32768) (32768) t_61 = true := combine_splitY3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitX2 t_58 t_61
private theorem c_62 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (-294912) (884736) (32768) (32768) t_62 = true := combine_splitX2 (by decide) c_58 c_61
private def t_63 : TwoVarTree := .splitY2 t_57 t_62
private theorem c_63 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-294912) (884736) (32768) (32768) t_63 = true := combine_splitY2 (by decide) c_57 c_62
private def t_64 : TwoVarTree := .splitX3 t_50 t_63
private theorem c_64 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-327680) (884736) (65536) (32768) t_64 = true := combine_splitX3 (by decide) c_50 c_63
private def t_65 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨62,0⟩ ⟨-1,1⟩ ⟨0,0⟩ 2) (.leafQ3 4)) (.leaf ⟨62,0⟩ ⟨-1,1⟩ ⟨0,0⟩ 2)) (.splitX3 (.leafQ3 2) (.leafQ3 3))))
private theorem c_65 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-360448) (868352) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.splitY3 (.splitY2 (.leafQ3 6) (.leafQ3 5)) (.leafQ3 4))) (.leafQ3 4))
private theorem c_66 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (-360448) (901120) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 4)) (.leafQ3 4))) (.leafQ3 3))
private theorem c_67 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (-360448) (901120) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-360448) (901120) (32768) (16384) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY3 t_65 t_68
private theorem c_69 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-360448) (884736) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_65 c_68
private def t_70 : TwoVarTree := (.leaf ⟨63,-2⟩ ⟨0,1⟩ ⟨0,0⟩ 3)
private theorem c_70 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-294912) (868352) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨62,-2⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨62,-2⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_71 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (-294912) (901120) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨19,-30⟩ ⟨188,-26⟩ 4) (.leafQ3 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨62,0⟩ ⟨-1,1⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitX3 (.leafQ3 2) (.leafQ3 4)))
private theorem c_72 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (-294912) (901120) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-294912) (901120) (32768) (16384) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY3 t_70 t_73
private theorem c_74 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-294912) (884736) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_70 c_73
private def t_75 : TwoVarTree := .splitX3 t_69 t_74
private theorem c_75 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-327680) (884736) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_69 c_74
private def t_76 : TwoVarTree := .splitX2 t_64 t_75
private theorem c_76 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-327680) (884736) (65536) (32768) t_76 = true := combine_splitX2 (by decide) c_64 c_75
private def t_77 : TwoVarTree := .splitY2 t_37 t_76
private theorem c_77 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-327680) (884736) (65536) (32768) t_77 = true := combine_splitY2 (by decide) c_37 c_76
private def t_78 : TwoVarTree := .splitY3 t_0 t_77
private theorem c_78 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-327680) (851968) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_0 c_77

def s3_tree_8 : TwoVarTree := t_78
theorem s3_cert_8 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-327680) (851968) (65536) (65536) s3_tree_8 = true := c_78

end DualSmale
