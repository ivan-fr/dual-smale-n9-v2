import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨114,-2⟩ ⟨15,-22⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨16,-21⟩ 3)))) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨17,-19⟩ 5) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨18,-19⟩ 3))) (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨110,0⟩ ⟨11,-9⟩ 4) .skip)))) .skip)
private theorem c_0 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (-983040) (327680) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨194,8⟩ ⟨26,-28⟩ 3) (.leaf ⟨1,0⟩ ⟨186,32⟩ ⟨30,-24⟩ 4)) (.leaf ⟨0,0⟩ ⟨24,0⟩ ⟨4,-5⟩ 4))) (.splitX3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨120,10⟩ ⟨23,-36⟩ 4) (.leaf ⟨1,0⟩ ⟨202,-16⟩ ⟨25,-28⟩ 4))))
private theorem c_1 : checkTwoVarTree true (-573440) (868352) (16384) (16384) (-1015808) (294912) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨96,-8⟩ ⟨15,-37⟩ 5) (.leaf ⟨0,0⟩ ⟨160,-10⟩ ⟨27,-61⟩ 4)) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨130,16⟩ ⟨19,-22⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨146,32⟩ ⟨26,-18⟩ 4)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨120,16⟩ ⟨25,-35⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨132,16⟩ ⟨21,-20⟩ 4) (.leaf ⟨1,0⟩ ⟨118,0⟩ ⟨15,-21⟩ 4)))))
private theorem c_2 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1015808) (278528) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨48,-2⟩ ⟨9,-18⟩ 4) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨166,2⟩ ⟨24,-25⟩ 3) (.leaf ⟨1,0⟩ ⟨158,16⟩ ⟨25,-25⟩ 4))))
private theorem c_3 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1015808) (311296) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1015808) (294912) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-1015808) (294912) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨18,-19⟩ 3) (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨9,-10⟩ 2))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_6 : checkTwoVarTree true (-573440) (868352) (16384) (16384) (-950272) (294912) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨172,2⟩ ⟨18,-18⟩ 3) (.leaf ⟨1,0⟩ ⟨164,16⟩ ⟨18,-19⟩ 4)) (.leaf ⟨0,0⟩ ⟨82,0⟩ ⟨8,-11⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨174,0⟩ ⟨20,-21⟩ 3) (.leaf ⟨0,0⟩ ⟨132,8⟩ ⟨27,-33⟩ 5)) (.leaf ⟨0,0⟩ ⟨36,2⟩ ⟨4,-5⟩ 2)))
private theorem c_7 : checkTwoVarTree true (-540672) (860160) (16384) (8192) (-950272) (294912) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX3 (.leaf ⟨1,0⟩ ⟨166,-16⟩ ⟨15,-20⟩ 7) (.leaf ⟨0,0⟩ ⟨100,0⟩ ⟨8,-11⟩ 2)))
private theorem c_8 : checkTwoVarTree true (-540672) (876544) (16384) (8192) (-950272) (294912) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-950272) (294912) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_6 t_9
private theorem c_10 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-950272) (294912) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .splitX3 t_5 t_10
private theorem c_11 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-983040) (294912) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_5 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨25,-36⟩ 6)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨27,-3⟩ ⟨5,-7⟩ 4))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨158,-16⟩ ⟨25,-28⟩ 3) (.leaf ⟨1,0⟩ ⟨158,0⟩ ⟨26,-33⟩ 4)))) .skip))
private theorem c_12 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-1015808) (360448) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨112,-8⟩ ⟨15,-21⟩ 3) (.leaf ⟨0,0⟩ ⟨54,0⟩ ⟨5,-5⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨55,-2⟩ ⟨8,-10⟩ 3) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨10,-9⟩ 2))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_13 : checkTwoVarTree true (-573440) (868352) (16384) (16384) (-950272) (360448) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨180,0⟩ ⟨23,-22⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨152,8⟩ ⟨23,-28⟩ 6) (.leaf ⟨1,0⟩ ⟨154,2⟩ ⟨21,-23⟩ 4))) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨9,-10⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,-6⟩ ⟨25,-35⟩ 3) (.leaf ⟨1,0⟩ ⟨202,16⟩ ⟨33,-32⟩ 4)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨9,-9⟩ 3)))
private theorem c_14 : checkTwoVarTree true (-540672) (860160) (16384) (8192) (-950272) (360448) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨206,-16⟩ ⟨21,-24⟩ 3) (.leaf ⟨1,0⟩ ⟨194,0⟩ ⟨21,-28⟩ 3)) (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨9,-10⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨92,4⟩ ⟨17,-18⟩ 4) (.leaf ⟨0,0⟩ ⟨78,2⟩ ⟨9,-9⟩ 2)))
private theorem c_15 : checkTwoVarTree true (-540672) (876544) (16384) (8192) (-950272) (360448) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-950272) (360448) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX2 t_13 t_16
private theorem c_17 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-950272) (360448) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .splitX3 t_12 t_17
private theorem c_18 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-983040) (360448) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_12 c_17
private def t_19 : TwoVarTree := .splitY3 t_11 t_18
private theorem c_19 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-983040) (327680) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_11 c_18
private def t_20 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨84,8⟩ ⟨15,-20⟩ 4) .skip) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨124,2⟩ ⟨17,-21⟩ 3))) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨176,0⟩ ⟨20,-18⟩ 2) (.leaf ⟨1,0⟩ ⟨148,2⟩ ⟨17,-18⟩ 3))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨202,0⟩ ⟨24,-29⟩ 4))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-12⟩ ⟨10,-11⟩ 3)) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨24,-37⟩ 5))))
private theorem c_20 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-1015808) (294912) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨9,-11⟩ 5) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_21 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-950272) (294912) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-983040) (294912) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨100,0⟩ ⟨17,-20⟩ 4) (.leaf ⟨0,0⟩ ⟨96,8⟩ ⟨18,-19⟩ 3)) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨152,2⟩ ⟨27,-36⟩ 5)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨57,-12⟩ ⟨8,-16⟩ 3)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,4⟩ ⟨9,-10⟩ 6) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_23 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-983040) (360448) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-983040) (327680) (65536) (65536) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY2 t_19 t_24
private theorem c_25 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (-983040) (327680) (65536) (65536) t_25 = true := combine_splitY2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .splitX2 t_0 t_25
private theorem c_26 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-983040) (327680) (65536) (65536) t_26 = true := combine_splitX2 (by decide) c_0 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-8⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_27 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (-851968) (327680) (65536) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨192,-56⟩ ⟨5,-6⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_28 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (-851968) (327680) (65536) (65536) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-851968) (327680) (65536) (65536) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX3 t_26 t_29
private theorem c_30 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-917504) (327680) (131072) (65536) t_30 = true := combine_splitX3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-8⟩ 3))) .skip) (.splitX3 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨28,-15⟩ 3)) .skip)))
private theorem c_31 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (-983040) (458752) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .skip
private theorem c_32 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (-1015808) (425984) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨140,-8⟩ ⟨18,-19⟩ 4) (.leaf ⟨0,0⟩ ⟨148,-6⟩ ⟨19,-18⟩ 3)) (.leaf ⟨0,0⟩ ⟨44,0⟩ ⟨5,-4⟩ 4))
private theorem c_33 : checkTwoVarTree true (-573440) (868352) (16384) (16384) (-950272) (425984) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨26,-33⟩ 7) (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨18,-17⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨134,0⟩ ⟨19,-23⟩ 4) (.leaf ⟨0,0⟩ ⟨70,4⟩ ⟨9,-9⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨28,-33⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨62,6⟩ ⟨10,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨142,16⟩ ⟨20,-17⟩ 3))))
private theorem c_34 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-950272) (425984) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-950272) (425984) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-8⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨18,-19⟩ 4) (.leaf ⟨0,0⟩ ⟨146,0⟩ ⟨19,-20⟩ 3)) (.leaf ⟨0,0⟩ ⟨88,4⟩ ⟨9,-9⟩ 3)))
private theorem c_36 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-950272) (425984) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (-950272) (425984) (32768) (32768) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX3 t_32 t_37
private theorem c_38 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (-983040) (425984) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_32 c_37
private def t_39 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨27,-15⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨31,-31⟩ 5) .skip) (.leaf ⟨0,0⟩ ⟨124,8⟩ ⟨21,-15⟩ 6))) (.splitX2 (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨7,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨138,-12⟩ ⟨21,-17⟩ 4))))
private theorem c_39 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (-983040) (491520) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (-983040) (458752) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX2 t_31 t_40
private theorem c_41 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-983040) (458752) (65536) (65536) t_41 = true := combine_splitX2 (by decide) c_31 c_40
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨8,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 2))) .skip)
private theorem c_42 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (-851968) (458752) (65536) (65536) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨9,-6⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨148,12⟩ ⟨10,-9⟩ 5) (.leaf ⟨0,0⟩ ⟨192,-40⟩ ⟨3,-2⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_43 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-851968) (425984) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨12,-7⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨176,16⟩ ⟨14,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-8⟩ 3))) (.leaf ⟨0,0⟩ ⟨204,4⟩ ⟨2,-1⟩ 3))
private theorem c_44 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-851968) (491520) (65536) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-851968) (458752) (65536) (65536) t_45 = true := combine_splitY3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-40⟩ ⟨1,-2⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-8⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨13,-8⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 4)))
private theorem c_46 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-851968) (458752) (65536) (65536) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (-851968) (458752) (65536) (65536) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_42 t_47
private theorem c_48 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-851968) (458752) (65536) (65536) t_48 = true := combine_splitX2 (by decide) c_42 c_47
private def t_49 : TwoVarTree := .splitX3 t_41 t_48
private theorem c_49 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-917504) (458752) (131072) (65536) t_49 = true := combine_splitX3 (by decide) c_41 c_48
private def t_50 : TwoVarTree := .splitY3 t_30 t_49
private theorem c_50 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-917504) (393216) (131072) (131072) t_50 = true := combine_splitY3 (by decide) c_30 c_49

def s3_tree_55 : TwoVarTree := t_50
theorem s3_cert_55 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-917504) (393216) (131072) (131072) s3_tree_55 = true := c_50

end DualSmale
