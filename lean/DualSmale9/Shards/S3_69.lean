import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-1015808) (294912) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨116,8⟩ ⟨15,-14⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨102,2⟩ ⟨21,-34⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨72,8⟩ ⟨14,-29⟩ 4)) .skip)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨162,34⟩ ⟨30,-31⟩ 5) .skip)))) .skip)
private theorem c_1 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-1015808) (294912) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨122,0⟩ ⟨13,-21⟩ 8) (.splitY3 (.leaf ⟨1,0⟩ ⟨136,20⟩ ⟨18,-19⟩ 5) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨17,-36⟩ 7)))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨18,-26⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,-12⟩ ⟨18,-51⟩ 4) (.leaf ⟨1,0⟩ ⟨120,0⟩ ⟨16,-24⟩ 5)))))
private theorem c_2 : checkTwoVarTree true (-507904) (892928) (16384) (8192) (-1015808) (294912) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨190,0⟩ ⟨11,-13⟩ 3) (.leaf ⟨1,0⟩ ⟨186,14⟩ ⟨18,-21⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨216,-2⟩ ⟨12,-14⟩ 3) (.leaf ⟨1,0⟩ ⟨178,0⟩ ⟨17,-20⟩ 3))))
private theorem c_3 : checkTwoVarTree true (-507904) (909312) (16384) (8192) (-1015808) (294912) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-507904) (901120) (16384) (16384) (-1015808) (294912) (32768) (32768) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨126,4⟩ ⟨12,-21⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨112,2⟩ ⟨13,-20⟩ 5))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨142,24⟩ ⟨16,-16⟩ 3))) .skip)) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨138,4⟩ ⟨12,-19⟩ 4) (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨13,-15⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨136,18⟩ ⟨16,-17⟩ 6) (.leaf ⟨1,0⟩ ⟨168,38⟩ ⟨20,-19⟩ 3)))))
private theorem c_5 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-1015808) (278528) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨114,10⟩ ⟨17,-17⟩ 4)) .skip) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨170,8⟩ ⟨18,-23⟩ 4) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨15,-20⟩ 4)))))
private theorem c_6 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-1015808) (311296) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-1015808) (294912) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-1015808) (294912) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitY2 t_1 t_8
private theorem c_9 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-1015808) (294912) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨154,40⟩ ⟨18,-19⟩ 3)) .skip) (.leaf ⟨1,0⟩ ⟨130,16⟩ ⟨14,-18⟩ 3)) (.leaf ⟨0,-1⟩ ⟨218,-20⟩ ⟨24,-47⟩ 4))) .skip))) .skip)
private theorem c_10 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-1015808) (294912) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (-1015808) (294912) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_0 t_11
private theorem c_12 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-1015808) (294912) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_0 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨63,-1⟩ ⟨12,-24⟩ 4)) .skip) .skip) (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨126,8⟩ ⟨15,-19⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨118,4⟩ ⟨15,-18⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨48,4⟩ ⟨10,-17⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,-10⟩ ⟨21,-49⟩ 4))))) .skip)) (.leaf ⟨62,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 3))
private theorem c_13 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-950272) (278528) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨116,2⟩ ⟨16,-18⟩ 5)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨56,0⟩ ⟨13,-16⟩ 4))) .skip)) .skip))
private theorem c_14 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-966656) (311296) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.leaf ⟨62,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 5)
private theorem c_15 : checkTwoVarTree true (-491520) (802816) (32768) (16384) (-933888) (311296) (16384) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨138,16⟩ ⟨19,-19⟩ 5) (.leaf ⟨1,0⟩ ⟨152,16⟩ ⟨19,-18⟩ 3)) (.leaf ⟨62,-1⟩ ⟨-1,-1⟩ ⟨0,1⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨150,0⟩ ⟨14,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨138,8⟩ ⟨15,-17⟩ 5)))
private theorem c_16 : checkTwoVarTree true (-507904) (835584) (16384) (16384) (-933888) (311296) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.leaf ⟨62,-2⟩ ⟨-1,-1⟩ ⟨0,1⟩ 4) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨108,2⟩ ⟨21,-34⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨14,-20⟩ 2))) (.leaf ⟨1,0⟩ ⟨130,8⟩ ⟨13,-20⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨62,-2⟩ ⟨-1,-1⟩ ⟨0,1⟩ 3) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨104,4⟩ ⟨10,-17⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨156,0⟩ ⟨12,-22⟩ 3))))))
private theorem c_17 : checkTwoVarTree true (-475136) (835584) (16384) (16384) (-933888) (311296) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-491520) (835584) (32768) (16384) (-933888) (311296) (16384) (16384) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-933888) (311296) (16384) (16384) t_19 = true := combine_splitY2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := .splitX3 t_14 t_19
private theorem c_20 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-950272) (311296) (32768) (16384) t_20 = true := combine_splitX3 (by decide) c_14 c_19
private def t_21 : TwoVarTree := .splitY3 t_13 t_20
private theorem c_21 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-950272) (294912) (32768) (32768) t_21 = true := combine_splitY3 (by decide) c_13 c_20
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨-1,0⟩ 5)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip)) .skip) .skip))))
private theorem c_22 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (-950272) (294912) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-950272) (294912) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨142,20⟩ ⟨18,-19⟩ 5) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨144,16⟩ ⟨16,-17⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨122,8⟩ ⟨15,-14⟩ 2))) (.leaf ⟨1,0⟩ ⟨128,18⟩ ⟨16,-18⟩ 4))) (.leaf ⟨1,0⟩ ⟨200,-16⟩ ⟨10,-11⟩ 4))
private theorem c_24 : checkTwoVarTree true (-507904) (860160) (16384) (8192) (-950272) (278528) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨24,-33⟩ 4) (.leaf ⟨1,0⟩ ⟨156,32⟩ ⟨25,-24⟩ 3)) (.leaf ⟨0,0⟩ ⟨60,0⟩ ⟨12,-17⟩ 5)) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨122,0⟩ ⟨14,-20⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨14,-23⟩ 3)))) (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨14,-21⟩ 8))
private theorem c_25 : checkTwoVarTree true (-507904) (860160) (16384) (8192) (-950272) (311296) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-507904) (860160) (16384) (8192) (-950272) (294912) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨142,0⟩ ⟨11,-12⟩ 3) (.leaf ⟨1,0⟩ ⟨142,10⟩ ⟨14,-14⟩ 4)) (.leaf ⟨1,0⟩ ⟨204,-44⟩ ⟨6,-11⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨148,0⟩ ⟨15,-20⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨110,0⟩ ⟨13,-20⟩ 7) (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨13,-21⟩ 3))) (.leaf ⟨1,0⟩ ⟨180,-48⟩ ⟨6,-10⟩ 4)))
private theorem c_27 : checkTwoVarTree true (-507904) (876544) (16384) (8192) (-950272) (294912) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-507904) (868352) (16384) (16384) (-950272) (294912) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨120,16⟩ ⟨14,-13⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨94,0⟩ ⟨9,-19⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨146,8⟩ ⟨12,-20⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨134,4⟩ ⟨11,-22⟩ 3)))) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨130,8⟩ ⟨11,-19⟩ 3)) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_29 : checkTwoVarTree true (-475136) (860160) (16384) (8192) (-950272) (278528) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨162,32⟩ ⟨17,-16⟩ 3) (.leaf ⟨1,0⟩ ⟨106,4⟩ ⟨12,-17⟩ 4)) (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨9,-23⟩ 4)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨7,-10⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨134,2⟩ ⟨12,-17⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨136,16⟩ ⟨13,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨126,2⟩ ⟨9,-21⟩ 8)))) (.leaf ⟨1,0⟩ ⟨194,0⟩ ⟨11,-11⟩ 3))
private theorem c_30 : checkTwoVarTree true (-475136) (876544) (16384) (8192) (-950272) (278528) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-475136) (868352) (16384) (16384) (-950272) (278528) (32768) (16384) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨144,24⟩ ⟨19,-20⟩ 3)) .skip) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨142,24⟩ ⟨18,-20⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨14,-23⟩ 3))) (.leaf ⟨1,0⟩ ⟨112,0⟩ ⟨11,-21⟩ 6)) (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨142,6⟩ ⟨13,-20⟩ 3)) (.leaf ⟨1,0⟩ ⟨120,6⟩ ⟨12,-20⟩ 6)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨146,4⟩ ⟨14,-22⟩ 4)))))
private theorem c_32 : checkTwoVarTree true (-475136) (868352) (16384) (16384) (-966656) (311296) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨11,-14⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,10⟩ ⟨14,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨158,8⟩ ⟨14,-15⟩ 3))) (.leaf ⟨1,0⟩ ⟨206,8⟩ ⟨15,-16⟩ 5))
private theorem c_33 : checkTwoVarTree true (-475136) (868352) (16384) (16384) (-933888) (311296) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-475136) (868352) (16384) (16384) (-950272) (311296) (32768) (16384) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY3 t_31 t_34
private theorem c_35 : checkTwoVarTree true (-475136) (868352) (16384) (16384) (-950272) (294912) (32768) (32768) t_35 = true := combine_splitY3 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .splitX2 t_28 t_35
private theorem c_36 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-950272) (294912) (32768) (32768) t_36 = true := combine_splitX2 (by decide) c_28 c_35
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨214,-10⟩ ⟨10,-12⟩ 3) (.leaf ⟨1,0⟩ ⟨196,0⟩ ⟨16,-18⟩ 3)) (.leaf ⟨0,0⟩ ⟨84,16⟩ ⟨9,-10⟩ 2))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_37 : checkTwoVarTree true (-507904) (901120) (16384) (16384) (-950272) (294912) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨156,0⟩ ⟨11,-11⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨11,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨162,16⟩ ⟨13,-14⟩ 3))) (.leaf ⟨1,0⟩ ⟨206,-36⟩ ⟨7,-11⟩ 3))
private theorem c_38 : checkTwoVarTree true (-475136) (892928) (16384) (8192) (-950272) (278528) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨168,2⟩ ⟨14,-21⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨152,16⟩ ⟨15,-18⟩ 3) (.leaf ⟨1,0⟩ ⟨142,4⟩ ⟨13,-22⟩ 4)) (.leaf ⟨1,0⟩ ⟨142,0⟩ ⟨13,-17⟩ 4))) (.leaf ⟨1,0⟩ ⟨206,-28⟩ ⟨7,-10⟩ 3))
private theorem c_39 : checkTwoVarTree true (-475136) (892928) (16384) (8192) (-950272) (311296) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-475136) (892928) (16384) (8192) (-950272) (294912) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨204,-4⟩ ⟨15,-20⟩ 3) (.leaf ⟨1,0⟩ ⟨176,0⟩ ⟨13,-20⟩ 3)) (.leaf ⟨1,0⟩ ⟨218,-54⟩ ⟨7,-11⟩ 2)))
private theorem c_41 : checkTwoVarTree true (-475136) (909312) (16384) (8192) (-950272) (294912) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-950272) (294912) (32768) (32768) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_37 t_42
private theorem c_43 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-950272) (294912) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_37 c_42
private def t_44 : TwoVarTree := .splitY2 t_36 t_43
private theorem c_44 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-950272) (294912) (32768) (32768) t_44 = true := combine_splitY2 (by decide) c_36 c_43
private def t_45 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨134,24⟩ ⟨15,-12⟩ 3)) (.leaf ⟨1,0⟩ ⟨138,36⟩ ⟨17,-15⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨154,36⟩ ⟨18,-18⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨154,54⟩ ⟨18,-19⟩ 3)) .skip))) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7))
private theorem c_45 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-950272) (278528) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨146,28⟩ ⟨15,-13⟩ 6) (.splitY2 (.leaf ⟨1,0⟩ ⟨144,48⟩ ⟨17,-18⟩ 4) (.leaf ⟨1,0⟩ ⟨156,42⟩ ⟨16,-17⟩ 3))) (.leaf ⟨1,0⟩ ⟨208,-4⟩ ⟨11,-14⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨10,-11⟩ 3) (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨9,-11⟩ 4)) (.leaf ⟨1,0⟩ ⟨180,-48⟩ ⟨0,0⟩ 3)))
private theorem c_46 : checkTwoVarTree true (-442368) (901120) (16384) (16384) (-950272) (278528) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨120,8⟩ ⟨8,-15⟩ 3)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨120,0⟩ ⟨8,-11⟩ 3)) (.leaf ⟨1,0⟩ ⟨112,16⟩ ⟨12,-11⟩ 4))) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨122,0⟩ ⟨5,-14⟩ 3)) .skip))) (.splitX2 (.leaf ⟨1,0⟩ ⟨176,8⟩ ⟨5,-6⟩ 3) (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨0,0⟩ 6)))
private theorem c_47 : checkTwoVarTree true (-409600) (892928) (16384) (8192) (-950272) (278528) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨178,42⟩ ⟨15,-15⟩ 6) (.leaf ⟨0,-1⟩ ⟨218,-72⟩ ⟨9,-37⟩ 3)) (.leaf ⟨1,0⟩ ⟨168,-16⟩ ⟨0,0⟩ 4))
private theorem c_48 : checkTwoVarTree true (-409600) (909312) (16384) (8192) (-950272) (278528) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-409600) (901120) (16384) (16384) (-950272) (278528) (32768) (16384) t_49 = true := combine_splitY2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitX2 t_46 t_49
private theorem c_50 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-950272) (278528) (32768) (16384) t_50 = true := combine_splitX2 (by decide) c_46 c_49
private def t_51 : TwoVarTree := .splitY2 t_45 t_50
private theorem c_51 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-950272) (278528) (32768) (16384) t_51 = true := combine_splitY2 (by decide) c_45 c_50
private def t_52 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨136,16⟩ ⟨14,-19⟩ 4) .skip))) .skip) .skip)
private theorem c_52 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-966656) (311296) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨134,16⟩ ⟨14,-19⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨13,-16⟩ 3))) (.leaf ⟨1,0⟩ ⟨144,16⟩ ⟨14,-20⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨172,48⟩ ⟨19,-19⟩ 2)) .skip) (.leaf ⟨1,0⟩ ⟨152,48⟩ ⟨20,-17⟩ 4))) (.splitX2 (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨12,-17⟩ 4) (.leaf ⟨1,0⟩ ⟨184,48⟩ ⟨20,-19⟩ 4)))
private theorem c_53 : checkTwoVarTree true (-442368) (901120) (16384) (16384) (-966656) (311296) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨170,34⟩ ⟨16,-20⟩ 2))) .skip) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨154,32⟩ ⟨14,-19⟩ 3) (.leaf ⟨1,0⟩ ⟨114,8⟩ ⟨12,-15⟩ 4)) (.leaf ⟨1,0⟩ ⟨174,34⟩ ⟨15,-20⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨4,-11⟩ 3)) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨148,16⟩ ⟨11,-17⟩ 3) (.leaf ⟨1,0⟩ ⟨122,4⟩ ⟨9,-19⟩ 4)))))
private theorem c_54 : checkTwoVarTree true (-409600) (901120) (16384) (16384) (-966656) (311296) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-966656) (311296) (16384) (16384) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY2 t_52 t_55
private theorem c_56 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-966656) (311296) (16384) (16384) t_56 = true := combine_splitY2 (by decide) c_52 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨150,36⟩ ⟨17,-15⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨12,-17⟩ 3))) (.leaf ⟨1,0⟩ ⟨132,10⟩ ⟨12,-11⟩ 7)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨64,2⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) .skip) (.leaf ⟨1,0⟩ ⟨132,22⟩ ⟨13,-19⟩ 5))) (.splitX2 (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨10,-14⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨150,34⟩ ⟨15,-12⟩ 3) (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨10,-14⟩ 3))))
private theorem c_57 : checkTwoVarTree true (-442368) (868352) (16384) (16384) (-933888) (311296) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨152,34⟩ ⟨15,-14⟩ 2))) .skip) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨110,8⟩ ⟨10,-11⟩ 3) (.leaf ⟨1,0⟩ ⟨152,48⟩ ⟨19,-17⟩ 3)) (.leaf ⟨1,0⟩ ⟨178,52⟩ ⟨18,-19⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨110,0⟩ ⟨8,-11⟩ 3)) .skip) (.leaf ⟨1,0⟩ ⟨156,40⟩ ⟨14,-19⟩ 4))))
private theorem c_58 : checkTwoVarTree true (-409600) (868352) (16384) (16384) (-933888) (311296) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-933888) (311296) (16384) (16384) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨172,-8⟩ ⟨10,-15⟩ 6) (.leaf ⟨1,0⟩ ⟨218,-38⟩ ⟨6,-9⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨150,4⟩ ⟨10,-11⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨124,2⟩ ⟨8,-15⟩ 4) (.leaf ⟨1,0⟩ ⟨160,16⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨210,16⟩ ⟨9,-9⟩ 4)))
private theorem c_60 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-933888) (311296) (16384) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-933888) (311296) (16384) (16384) t_61 = true := combine_splitY2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitX3 t_56 t_61
private theorem c_62 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-950272) (311296) (32768) (16384) t_62 = true := combine_splitX3 (by decide) c_56 c_61
private def t_63 : TwoVarTree := .splitY3 t_51 t_62
private theorem c_63 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-950272) (294912) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_51 c_62
private def t_64 : TwoVarTree := .splitX2 t_44 t_63
private theorem c_64 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (-950272) (294912) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_44 c_63
private def t_65 : TwoVarTree := .splitY2 t_23 t_64
private theorem c_65 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-950272) (294912) (32768) (32768) t_65 = true := combine_splitY2 (by decide) c_23 c_64
private def t_66 : TwoVarTree := .splitX3 t_12 t_65
private theorem c_66 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-983040) (294912) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_12 c_65
private def t_67 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨164,0⟩ ⟨26,-27⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨210,-14⟩ ⟨24,-29⟩ 5))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨204,-32⟩ ⟨24,-36⟩ 4)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨186,4⟩ ⟨23,-29⟩ 4) .skip))) .skip))) .skip))
private theorem c_67 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-1015808) (360448) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .skip
private theorem c_68 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-966656) (344064) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .skip
private theorem c_69 : checkTwoVarTree true (-491520) (802816) (32768) (16384) (-933888) (344064) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨136,8⟩ ⟨19,-23⟩ 5) .skip) (.leaf ⟨0,0⟩ ⟨60,-3⟩ ⟨10,-18⟩ 4)) (.splitY3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨130,16⟩ ⟨20,-17⟩ 5)) .skip)) (.splitX2 (.leaf ⟨1,0⟩ ⟨154,0⟩ ⟨18,-18⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨146,16⟩ ⟨20,-18⟩ 3) (.leaf ⟨1,0⟩ ⟨124,4⟩ ⟨17,-17⟩ 5)) (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨16,-18⟩ 4))))
private theorem c_70 : checkTwoVarTree true (-507904) (835584) (16384) (16384) (-933888) (344064) (16384) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨15,-19⟩ 2)) (.leaf ⟨1,0⟩ ⟨112,2⟩ ⟨14,-17⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨110,0⟩ ⟨14,-22⟩ 5))) (.splitY3 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨14,-21⟩ 3))) .skip)))
private theorem c_71 : checkTwoVarTree true (-475136) (835584) (16384) (16384) (-933888) (344064) (16384) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-491520) (835584) (32768) (16384) (-933888) (344064) (16384) (16384) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY2 t_69 t_72
private theorem c_73 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-933888) (344064) (16384) (16384) t_73 = true := combine_splitY2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := .splitX3 t_68 t_73
private theorem c_74 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-950272) (344064) (32768) (16384) t_74 = true := combine_splitX3 (by decide) c_68 c_73
private def t_75 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨21,-34⟩ 3) .skip)) .skip) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨156,0⟩ ⟨21,-28⟩ 5) (.leaf ⟨1,0⟩ ⟨188,8⟩ ⟨24,-23⟩ 3)) (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨17,-25⟩ 3) (.leaf ⟨1,0⟩ ⟨148,4⟩ ⟨22,-24⟩ 4))))) .skip)))
private theorem c_75 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-950272) (376832) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-950272) (360448) (32768) (32768) t_76 = true := combine_splitY3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .skip
private theorem c_77 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (-950272) (360448) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-950272) (360448) (32768) (32768) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨148,24⟩ ⟨25,-25⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨158,24⟩ ⟨25,-23⟩ 4)) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨118,0⟩ ⟨17,-20⟩ 4)) .skip)) (.splitX2 (.leaf ⟨1,0⟩ ⟨174,-18⟩ ⟨16,-18⟩ 3) (.leaf ⟨1,0⟩ ⟨164,0⟩ ⟨16,-16⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨210,-10⟩ ⟨22,-27⟩ 3) (.leaf ⟨1,0⟩ ⟨162,-2⟩ ⟨20,-23⟩ 5))))
private theorem c_79 : checkTwoVarTree true (-507904) (860160) (16384) (8192) (-950272) (360448) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨17,-22⟩ 4) (.leaf ⟨1,0⟩ ⟨156,0⟩ ⟨19,-21⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨110,0⟩ ⟨16,-18⟩ 6) (.leaf ⟨1,0⟩ ⟨114,0⟩ ⟨17,-24⟩ 6)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨16,-23⟩ 4))) (.leaf ⟨1,0⟩ ⟨218,-44⟩ ⟨12,-16⟩ 4))
private theorem c_80 : checkTwoVarTree true (-507904) (876544) (16384) (8192) (-950272) (344064) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨174,0⟩ ⟨25,-27⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨148,8⟩ ⟨23,-26⟩ 6) .skip)) (.leaf ⟨1,0⟩ ⟨218,-40⟩ ⟨16,-28⟩ 6))
private theorem c_81 : checkTwoVarTree true (-507904) (876544) (16384) (8192) (-950272) (376832) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-507904) (876544) (16384) (8192) (-950272) (360448) (32768) (32768) t_82 = true := combine_splitY3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitY2 t_79 t_82
private theorem c_83 : checkTwoVarTree true (-507904) (868352) (16384) (16384) (-950272) (360448) (32768) (32768) t_83 = true := combine_splitY2 (by decide) c_79 c_82
private def t_84 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨144,2⟩ ⟨17,-19⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨17,-24⟩ 3))) .skip))
private theorem c_84 : checkTwoVarTree true (-475136) (868352) (16384) (16384) (-966656) (344064) (16384) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨14,-20⟩ 4) (.leaf ⟨1,0⟩ ⟨166,0⟩ ⟨16,-21⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨114,0⟩ ⟨11,-21⟩ 3) (.leaf ⟨1,0⟩ ⟨110,2⟩ ⟨14,-20⟩ 4)) (.leaf ⟨1,0⟩ ⟨138,2⟩ ⟨14,-21⟩ 4))) (.splitX2 (.leaf ⟨1,0⟩ ⟨186,-16⟩ ⟨14,-16⟩ 3) (.leaf ⟨1,0⟩ ⟨170,0⟩ ⟨14,-14⟩ 5)))
private theorem c_85 : checkTwoVarTree true (-475136) (868352) (16384) (16384) (-933888) (344064) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (-475136) (868352) (16384) (16384) (-950272) (344064) (32768) (16384) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨17,-18⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨17,-19⟩ 4)) (.splitY3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨15,-22⟩ 3)) .skip)) (.splitX2 (.leaf ⟨1,0⟩ ⟨204,0⟩ ⟨12,-12⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨162,2⟩ ⟨17,-24⟩ 4) (.leaf ⟨1,0⟩ ⟨182,0⟩ ⟨16,-18⟩ 3)))))
private theorem c_87 : checkTwoVarTree true (-475136) (868352) (16384) (16384) (-950272) (376832) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-475136) (868352) (16384) (16384) (-950272) (360448) (32768) (32768) t_88 = true := combine_splitY3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX2 t_83 t_88
private theorem c_89 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-950272) (360448) (32768) (32768) t_89 = true := combine_splitX2 (by decide) c_83 c_88
private def t_90 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨202,-12⟩ ⟨18,-26⟩ 3) (.leaf ⟨1,0⟩ ⟨170,-2⟩ ⟨18,-22⟩ 4)) (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨9,-10⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨196,-24⟩ ⟨21,-28⟩ 3) (.leaf ⟨1,0⟩ ⟨208,0⟩ ⟨25,-26⟩ 3)) (.leaf ⟨0,0⟩ ⟨144,10⟩ ⟨16,-21⟩ 3))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_90 : checkTwoVarTree true (-507904) (901120) (16384) (16384) (-950272) (360448) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨134,4⟩ ⟨16,-20⟩ 4) (.leaf ⟨1,0⟩ ⟨174,0⟩ ⟨16,-22⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨120,0⟩ ⟨13,-22⟩ 5) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨160,0⟩ ⟨16,-18⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨150,0⟩ ⟨14,-21⟩ 4) (.leaf ⟨1,0⟩ ⟨160,8⟩ ⟨18,-22⟩ 4)))) (.leaf ⟨1,0⟩ ⟨192,-32⟩ ⟨12,-18⟩ 3))
private theorem c_91 : checkTwoVarTree true (-475136) (892928) (16384) (8192) (-950272) (344064) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨182,4⟩ ⟨22,-28⟩ 7) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨168,4⟩ ⟨20,-25⟩ 4))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_92 : checkTwoVarTree true (-475136) (892928) (16384) (8192) (-950272) (376832) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (-475136) (892928) (16384) (8192) (-950272) (360448) (32768) (32768) t_93 = true := combine_splitY3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨174,-16⟩ ⟨14,-18⟩ 4) (.leaf ⟨1,0⟩ ⟨166,0⟩ ⟨15,-18⟩ 4)) (.leaf ⟨1,0⟩ ⟨218,-60⟩ ⟨6,-11⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨208,-16⟩ ⟨20,-25⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨9,-19⟩ 7)) (.leaf ⟨1,0⟩ ⟨214,-56⟩ ⟨10,-18⟩ 3)))
private theorem c_94 : checkTwoVarTree true (-475136) (909312) (16384) (8192) (-950272) (360448) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-950272) (360448) (32768) (32768) t_95 = true := combine_splitY2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitX2 t_90 t_95
private theorem c_96 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-950272) (360448) (32768) (32768) t_96 = true := combine_splitX2 (by decide) c_90 c_95
private def t_97 : TwoVarTree := .splitY2 t_89 t_96
private theorem c_97 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-950272) (360448) (32768) (32768) t_97 = true := combine_splitY2 (by decide) c_89 c_96
private def t_98 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨136,8⟩ ⟨15,-19⟩ 4) (.leaf ⟨1,0⟩ ⟨146,16⟩ ⟨18,-22⟩ 5))) .skip) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨158,16⟩ ⟨17,-23⟩ 3) (.leaf ⟨1,0⟩ ⟨154,0⟩ ⟨13,-21⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨156,40⟩ ⟨20,-17⟩ 4) (.leaf ⟨1,0⟩ ⟨140,8⟩ ⟨13,-17⟩ 4)))) (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨124,4⟩ ⟨12,-17⟩ 4)) .skip)) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨118,2⟩ ⟨11,-19⟩ 4)) .skip)))))
private theorem c_98 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-966656) (344064) (16384) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨142,4⟩ ⟨14,-15⟩ 3)) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨128,2⟩ ⟨13,-18⟩ 6) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨150,0⟩ ⟨14,-14⟩ 3)))) (.splitY3 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨11,-13⟩ 3))) .skip))
private theorem c_99 : checkTwoVarTree true (-442368) (860160) (16384) (8192) (-933888) (344064) (16384) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨12,-13⟩ 4) (.leaf ⟨1,0⟩ ⟨142,0⟩ ⟨14,-19⟩ 4)) (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨12,-12⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨134,16⟩ ⟨15,-19⟩ 7) (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨11,-14⟩ 5)))
private theorem c_100 : checkTwoVarTree true (-442368) (876544) (16384) (8192) (-933888) (344064) (16384) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (-442368) (868352) (16384) (16384) (-933888) (344064) (16384) (16384) t_101 = true := combine_splitY2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨154,16⟩ ⟨13,-21⟩ 2)) .skip) (.leaf ⟨1,0⟩ ⟨162,52⟩ ⟨20,-17⟩ 4)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨186,36⟩ ⟨17,-20⟩ 2)) .skip))))
private theorem c_102 : checkTwoVarTree true (-409600) (868352) (16384) (16384) (-933888) (344064) (16384) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-933888) (344064) (16384) (16384) t_103 = true := combine_splitX2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨152,-16⟩ ⟨10,-14⟩ 3) (.leaf ⟨1,0⟩ ⟨162,8⟩ ⟨10,-10⟩ 4)) (.leaf ⟨1,0⟩ ⟨216,-28⟩ ⟨10,-18⟩ 4))
private theorem c_104 : checkTwoVarTree true (-442368) (901120) (16384) (16384) (-933888) (344064) (16384) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨184,50⟩ ⟨19,-18⟩ 3) (.leaf ⟨1,0⟩ ⟨178,16⟩ ⟨14,-18⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨140,16⟩ ⟨12,-21⟩ 4) (.leaf ⟨1,0⟩ ⟨184,32⟩ ⟨16,-20⟩ 3))) (.splitX2 (.leaf ⟨1,0⟩ ⟨194,-8⟩ ⟨11,-13⟩ 3) (.leaf ⟨1,0⟩ ⟨174,0⟩ ⟨10,-11⟩ 4)))
private theorem c_105 : checkTwoVarTree true (-409600) (901120) (16384) (16384) (-933888) (344064) (16384) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX2 t_104 t_105
private theorem c_106 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-933888) (344064) (16384) (16384) t_106 = true := combine_splitX2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitY2 t_103 t_106
private theorem c_107 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-933888) (344064) (16384) (16384) t_107 = true := combine_splitY2 (by decide) c_103 c_106
private def t_108 : TwoVarTree := .splitX3 t_98 t_107
private theorem c_108 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-950272) (344064) (32768) (16384) t_108 = true := combine_splitX3 (by decide) c_98 c_107
private def t_109 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨146,-2⟩ ⟨17,-22⟩ 5) (.leaf ⟨1,0⟩ ⟨166,-2⟩ ⟨17,-24⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨170,20⟩ ⟨21,-25⟩ 3)))) .skip))
private theorem c_109 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-966656) (376832) (16384) (16384) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨142,0⟩ ⟨14,-20⟩ 6) .skip) (.leaf ⟨1,0⟩ ⟨172,16⟩ ⟨19,-20⟩ 4)) (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨150,16⟩ ⟨16,-19⟩ 3) .skip)))) .skip)
private theorem c_110 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-933888) (376832) (16384) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨180,0⟩ ⟨15,-19⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨14,-17⟩ 4) (.leaf ⟨1,0⟩ ⟨160,0⟩ ⟨14,-18⟩ 3))) (.leaf ⟨1,0⟩ ⟨198,-16⟩ ⟨14,-18⟩ 8))
private theorem c_111 : checkTwoVarTree true (-442368) (901120) (16384) (16384) (-933888) (376832) (16384) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨172,52⟩ ⟨23,-18⟩ 4) (.leaf ⟨1,0⟩ ⟨184,40⟩ ⟨21,-17⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨158,32⟩ ⟨18,-17⟩ 4))) (.splitX2 (.leaf ⟨1,0⟩ ⟨172,0⟩ ⟨14,-16⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨182,24⟩ ⟨17,-19⟩ 3) (.leaf ⟨1,0⟩ ⟨180,0⟩ ⟨10,-14⟩ 3))))
private theorem c_112 : checkTwoVarTree true (-409600) (901120) (16384) (16384) (-933888) (376832) (16384) (16384) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-933888) (376832) (16384) (16384) t_113 = true := combine_splitX2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .splitY2 t_110 t_113
private theorem c_114 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-933888) (376832) (16384) (16384) t_114 = true := combine_splitY2 (by decide) c_110 c_113
private def t_115 : TwoVarTree := .splitX3 t_109 t_114
private theorem c_115 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-950272) (376832) (32768) (16384) t_115 = true := combine_splitX3 (by decide) c_109 c_114
private def t_116 : TwoVarTree := .splitY3 t_108 t_115
private theorem c_116 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-950272) (360448) (32768) (32768) t_116 = true := combine_splitY3 (by decide) c_108 c_115
private def t_117 : TwoVarTree := .splitX2 t_97 t_116
private theorem c_117 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (-950272) (360448) (32768) (32768) t_117 = true := combine_splitX2 (by decide) c_97 c_116
private def t_118 : TwoVarTree := .splitY2 t_78 t_117
private theorem c_118 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-950272) (360448) (32768) (32768) t_118 = true := combine_splitY2 (by decide) c_78 c_117
private def t_119 : TwoVarTree := .splitX3 t_67 t_118
private theorem c_119 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-983040) (360448) (65536) (32768) t_119 = true := combine_splitX3 (by decide) c_67 c_118
private def t_120 : TwoVarTree := .splitY3 t_66 t_119
private theorem c_120 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-983040) (327680) (65536) (65536) t_120 = true := combine_splitY3 (by decide) c_66 c_119
private def t_121 : TwoVarTree := .skip
private theorem c_121 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-1015808) (294912) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .skip
private theorem c_122 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-950272) (294912) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,24⟩ ⟨11,-13⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨122,0⟩ ⟨8,-11⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨128,8⟩ ⟨7,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨166,6⟩ ⟨6,-37⟩ 6))) (.splitY2 .skip (.splitY3 (.leaf ⟨0,-1⟩ ⟨208,-16⟩ ⟨15,-35⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨120,0⟩ ⟨7,-11⟩ 3)))))) (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨216,-24⟩ ⟨12,-36⟩ 2))) .skip)) .skip)))
private theorem c_123 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-966656) (278528) (16384) (16384) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.leaf ⟨50,-44⟩ ⟨-1,-1⟩ ⟨1,1⟩ 3)
private theorem c_124 : checkTwoVarTree true (-360448) (868352) (32768) (16384) (-933888) (278528) (16384) (16384) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨122,0⟩ ⟨6,-11⟩ 4) (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨6,-11⟩ 3)) (.leaf ⟨0,-1⟩ ⟨214,-10⟩ ⟨17,-28⟩ 4)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_125 : checkTwoVarTree true (-376832) (901120) (16384) (16384) (-933888) (278528) (16384) (16384) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨124,32⟩ ⟨10,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨108,0⟩ ⟨4,-11⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨92,0⟩ ⟨4,-6⟩ 6))) (.splitX2 (.leaf ⟨1,0⟩ ⟨150,8⟩ ⟨6,-12⟩ 3) (.leaf ⟨1,0⟩ ⟨136,4⟩ ⟨5,-10⟩ 5)))
private theorem c_126 : checkTwoVarTree true (-344064) (901120) (16384) (16384) (-933888) (278528) (16384) (16384) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitX2 t_125 t_126
private theorem c_127 : checkTwoVarTree true (-360448) (901120) (32768) (16384) (-933888) (278528) (16384) (16384) t_127 = true := combine_splitX2 (by decide) c_125 c_126
private def t_128 : TwoVarTree := .splitY2 t_124 t_127
private theorem c_128 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-933888) (278528) (16384) (16384) t_128 = true := combine_splitY2 (by decide) c_124 c_127
private def t_129 : TwoVarTree := .splitX3 t_123 t_128
private theorem c_129 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-950272) (278528) (32768) (16384) t_129 = true := combine_splitX3 (by decide) c_123 c_128
private def t_130 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨130,4⟩ ⟨10,-11⟩ 4) .skip))) .skip) .skip))
private theorem c_130 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-966656) (311296) (16384) (16384) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨63,2⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)) .skip) .skip)
private theorem c_131 : checkTwoVarTree true (-360448) (868352) (32768) (16384) (-933888) (311296) (16384) (16384) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-62⟩ ⟨10,-35⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨152,50⟩ ⟨12,-21⟩ 3) (.leaf ⟨1,0⟩ ⟨138,34⟩ ⟨12,-18⟩ 4)) (.leaf ⟨1,0⟩ ⟨126,8⟩ ⟨7,-14⟩ 4))) (.splitX2 (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨6,-11⟩ 4)))
private theorem c_132 : checkTwoVarTree true (-376832) (901120) (16384) (16384) (-933888) (311296) (16384) (16384) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨120,16⟩ ⟨9,-10⟩ 3) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitY3 (.leaf ⟨52,-32⟩ ⟨-1,-1⟩ ⟨1,1⟩ 3) .skip))) (.splitX2 (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨5,-11⟩ 7) (.leaf ⟨0,-1⟩ ⟨202,-36⟩ ⟨12,-27⟩ 6)))
private theorem c_133 : checkTwoVarTree true (-344064) (901120) (16384) (16384) (-933888) (311296) (16384) (16384) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := .splitX2 t_132 t_133
private theorem c_134 : checkTwoVarTree true (-360448) (901120) (32768) (16384) (-933888) (311296) (16384) (16384) t_134 = true := combine_splitX2 (by decide) c_132 c_133
private def t_135 : TwoVarTree := .splitY2 t_131 t_134
private theorem c_135 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-933888) (311296) (16384) (16384) t_135 = true := combine_splitY2 (by decide) c_131 c_134
private def t_136 : TwoVarTree := .splitX3 t_130 t_135
private theorem c_136 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-950272) (311296) (32768) (16384) t_136 = true := combine_splitX3 (by decide) c_130 c_135
private def t_137 : TwoVarTree := .splitY3 t_129 t_136
private theorem c_137 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-950272) (294912) (32768) (32768) t_137 = true := combine_splitY3 (by decide) c_129 c_136
private def t_138 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨64,1⟩ ⟨0,0⟩ ⟨0,1⟩ 5))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨4,-14⟩ 4)) (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨120,0⟩ ⟨5,-11⟩ 4) (.leaf ⟨1,0⟩ ⟨116,0⟩ ⟨5,-11⟩ 7))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) .skip))))))
private theorem c_138 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-950272) (294912) (32768) (32768) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitX2 t_137 t_138
private theorem c_139 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-950272) (294912) (32768) (32768) t_139 = true := combine_splitX2 (by decide) c_137 c_138
private def t_140 : TwoVarTree := .splitY2 t_122 t_139
private theorem c_140 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-950272) (294912) (32768) (32768) t_140 = true := combine_splitY2 (by decide) c_122 c_139
private def t_141 : TwoVarTree := .splitX3 t_121 t_140
private theorem c_141 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-983040) (294912) (65536) (32768) t_141 = true := combine_splitX3 (by decide) c_121 c_140
private def t_142 : TwoVarTree := .skip
private theorem c_142 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-1015808) (360448) (32768) (32768) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := .skip
private theorem c_143 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-950272) (360448) (32768) (32768) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := .skip
private theorem c_144 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-966656) (344064) (16384) (16384) t_144 = true := by decide +kernel
private def t_145 : TwoVarTree := .skip
private theorem c_145 : checkTwoVarTree true (-360448) (868352) (32768) (16384) (-933888) (344064) (16384) (16384) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨146,24⟩ ⟨13,-18⟩ 5) .skip) (.leaf ⟨0,-1⟩ ⟨218,-76⟩ ⟨12,-35⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨144,32⟩ ⟨13,-20⟩ 6))) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨10,-13⟩ 4) (.leaf ⟨1,0⟩ ⟨166,8⟩ ⟨10,-11⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨144,22⟩ ⟨12,-13⟩ 4) (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨9,-13⟩ 3))))
private theorem c_146 : checkTwoVarTree true (-376832) (901120) (16384) (16384) (-933888) (344064) (16384) (16384) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨146,32⟩ ⟨11,-21⟩ 4) (.leaf ⟨1,0⟩ ⟨126,4⟩ ⟨9,-11⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨154,24⟩ ⟨8,-23⟩ 4))))
private theorem c_147 : checkTwoVarTree true (-344064) (901120) (16384) (16384) (-933888) (344064) (16384) (16384) t_147 = true := by decide +kernel
private def t_148 : TwoVarTree := .splitX2 t_146 t_147
private theorem c_148 : checkTwoVarTree true (-360448) (901120) (32768) (16384) (-933888) (344064) (16384) (16384) t_148 = true := combine_splitX2 (by decide) c_146 c_147
private def t_149 : TwoVarTree := .splitY2 t_145 t_148
private theorem c_149 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-933888) (344064) (16384) (16384) t_149 = true := combine_splitY2 (by decide) c_145 c_148
private def t_150 : TwoVarTree := .splitX3 t_144 t_149
private theorem c_150 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-950272) (344064) (32768) (16384) t_150 = true := combine_splitX3 (by decide) c_144 c_149
private def t_151 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨9,-16⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨154,0⟩ ⟨12,-14⟩ 4)) (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨146,8⟩ ⟨12,-13⟩ 3) (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨11,-14⟩ 5))))) (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨126,4⟩ ⟨10,-14⟩ 4)) .skip)) .skip))))
private theorem c_151 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-950272) (376832) (32768) (16384) t_151 = true := by decide +kernel
private def t_152 : TwoVarTree := .splitY3 t_150 t_151
private theorem c_152 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-950272) (360448) (32768) (32768) t_152 = true := combine_splitY3 (by decide) c_150 c_151
private def t_153 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨112,0⟩ ⟨5,-13⟩ 4) .skip)) .skip)) .skip))) .skip)
private theorem c_153 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-950272) (360448) (32768) (32768) t_153 = true := by decide +kernel
private def t_154 : TwoVarTree := .splitX2 t_152 t_153
private theorem c_154 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-950272) (360448) (32768) (32768) t_154 = true := combine_splitX2 (by decide) c_152 c_153
private def t_155 : TwoVarTree := .splitY2 t_143 t_154
private theorem c_155 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-950272) (360448) (32768) (32768) t_155 = true := combine_splitY2 (by decide) c_143 c_154
private def t_156 : TwoVarTree := .splitX3 t_142 t_155
private theorem c_156 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-983040) (360448) (65536) (32768) t_156 = true := combine_splitX3 (by decide) c_142 c_155
private def t_157 : TwoVarTree := .splitY3 t_141 t_156
private theorem c_157 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-983040) (327680) (65536) (65536) t_157 = true := combine_splitY3 (by decide) c_141 c_156
private def t_158 : TwoVarTree := .splitX2 t_120 t_157
private theorem c_158 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-983040) (327680) (65536) (65536) t_158 = true := combine_splitX2 (by decide) c_120 c_157

def s3_tree_69 : TwoVarTree := t_158
theorem s3_cert_69 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-983040) (327680) (65536) (65536) s3_tree_69 = true := c_158

end DualSmale
