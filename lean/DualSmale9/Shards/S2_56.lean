import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨96,-6⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨96,-40⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨104,6⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))) (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))))
private theorem c_0 : checkTwoVarTree false (-458752) (819200) (65536) (32768) (-983040) (-65536) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨96,-16⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨124,0⟩ ⟨-2,0⟩ ⟨-1,1⟩ 5) (.splitY3 (.leaf ⟨104,-4⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) (.leaf ⟨120,0⟩ ⟨-2,0⟩ ⟨-1,1⟩ 4))) (.leaf ⟨104,0⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))
private theorem c_1 : checkTwoVarTree false (-491520) (884736) (32768) (32768) (-983040) (-98304) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨112,20⟩ ⟨0,0⟩ ⟨-1,1⟩ 5) (.leaf ⟨112,2⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2)) (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨108,4⟩ ⟨0,0⟩ ⟨-1,1⟩ 5) (.splitX3 .skip (.leaf ⟨112,-16⟩ ⟨0,0⟩ ⟨-1,1⟩ 2))) .skip) (.leaf ⟨104,0⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 1))
private theorem c_2 : checkTwoVarTree false (-491520) (868352) (32768) (16384) (-983040) (-32768) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨112,18⟩ ⟨0,0⟩ ⟨-1,1⟩ 3) (.leaf ⟨110,2⟩ ⟨0,0⟩ ⟨-1,1⟩ 4)) (.leaf ⟨112,2⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2))
private theorem c_3 : checkTwoVarTree false (-507904) (892928) (16384) (8192) (-1015808) (-49152) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨104,4⟩ ⟨0,0⟩ ⟨-1,1⟩ 5) (.leaf ⟨112,-22⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,-1⟩ ⟨186,-48⟩ ⟨1,-7⟩ 3) .skip) (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)) (.leaf ⟨1,-1⟩ ⟨190,-56⟩ ⟨-1,-5⟩ 3)))
private theorem c_4 : checkTwoVarTree false (-516096) (892928) (8192) (8192) (-1032192) (-16384) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨110,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)) (.splitX3 .skip (.leaf ⟨108,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))) (.leaf ⟨118,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)) (.splitX3 (.splitY2 .skip (.leaf ⟨1,-1⟩ ⟨180,-48⟩ ⟨0,-13⟩ 3)) (.leaf ⟨114,4⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)))
private theorem c_5 : checkTwoVarTree false (-499712) (892928) (8192) (8192) (-1032192) (-16384) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree false (-507904) (892928) (16384) (8192) (-1032192) (-16384) (16384) (16384) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.leaf ⟨104,-2⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2)
private theorem c_7 : checkTwoVarTree false (-507904) (892928) (16384) (8192) (-999424) (-16384) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree false (-507904) (892928) (16384) (8192) (-1015808) (-16384) (32768) (16384) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY3 t_3 t_8
private theorem c_9 : checkTwoVarTree false (-507904) (892928) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_3 c_8
private def t_10 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,-1⟩ ⟨192,-64⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨112,18⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨1,-1⟩ ⟨182,-56⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨126,16⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,-1⟩ ⟨218,-40⟩ ⟨8,-32⟩ 3) (.leaf ⟨1,0⟩ ⟨136,16⟩ ⟨0,0⟩ 3)))
private theorem c_10 : checkTwoVarTree false (-507904) (909312) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-507904) (901120) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX3 (.leaf ⟨112,22⟩ ⟨0,0⟩ ⟨-1,1⟩ 6) (.leaf ⟨112,-4⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2))
private theorem c_12 : checkTwoVarTree false (-475136) (892928) (16384) (8192) (-1015808) (-49152) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨118,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)) (.splitX3 .skip (.leaf ⟨112,-20⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))) (.splitY3 (.leaf ⟨1,-1⟩ ⟨178,-32⟩ ⟨2,-10⟩ 5) (.splitX3 .skip (.leaf ⟨112,-18⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)))) (.splitY3 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨120,4⟩ ⟨0,0⟩ ⟨-1,1⟩ 2))) (.splitX3 .skip (.leaf ⟨1,-1⟩ ⟨202,-24⟩ ⟨2,-9⟩ 5)))) (.leaf ⟨104,-6⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2))
private theorem c_13 : checkTwoVarTree false (-475136) (892928) (16384) (8192) (-1015808) (-16384) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-475136) (892928) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨112,24⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨110,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 6) (.leaf ⟨1,-1⟩ ⟨192,-48⟩ ⟨0,0⟩ 3)) (.leaf ⟨120,-4⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)) (.splitY2 (.leaf ⟨1,-1⟩ ⟨180,-32⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨-1,-61⟩ 6) .skip) (.leaf ⟨118,-10⟩ ⟨-2,0⟩ ⟨-1,1⟩ 2))))) (.leaf ⟨1,0⟩ ⟨134,30⟩ ⟨0,-1⟩ 5))
private theorem c_15 : checkTwoVarTree false (-475136) (909312) (16384) (8192) (-1015808) (-49152) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,-1⟩ ⟨200,-36⟩ ⟨2,-9⟩ 4) (.leaf ⟨1,-1⟩ ⟨202,-56⟩ ⟨-1,-6⟩ 3)) (.splitY2 (.leaf ⟨1,-1⟩ ⟨192,-32⟩ ⟨2,-10⟩ 6) (.leaf ⟨1,-1⟩ ⟨188,-56⟩ ⟨-2,-6⟩ 4))) (.leaf ⟨108,8⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2))
private theorem c_16 : checkTwoVarTree false (-475136) (909312) (16384) (8192) (-1015808) (-16384) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree false (-475136) (909312) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitY2 t_14 t_17
private theorem c_18 : checkTwoVarTree false (-475136) (901120) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_18 = true := combine_splitY2 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitX2 t_11 t_18
private theorem c_19 : checkTwoVarTree false (-491520) (901120) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_11 c_18
private def t_20 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2)
private theorem c_20 : checkTwoVarTree false (-491520) (901120) (32768) (16384) (-950272) (-32768) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree false (-491520) (901120) (32768) (16384) (-983040) (-32768) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_2 t_21
private theorem c_22 : checkTwoVarTree false (-491520) (884736) (32768) (32768) (-983040) (-32768) (65536) (32768) t_22 = true := combine_splitY2 (by decide) c_2 c_21
private def t_23 : TwoVarTree := .splitY3 t_1 t_22
private theorem c_23 : checkTwoVarTree false (-491520) (884736) (32768) (32768) (-983040) (-65536) (65536) (65536) t_23 = true := combine_splitY3 (by decide) c_1 c_22
private def t_24 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨104,-12⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 5) (.splitX2 (.leaf ⟨108,4⟩ ⟨-2,-1⟩ ⟨-1,1⟩ 6) (.splitY3 (.leaf ⟨124,-4⟩ ⟨-2,-1⟩ ⟨-1,1⟩ 3) (.leaf ⟨108,8⟩ ⟨-2,-1⟩ ⟨-1,1⟩ 5)))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))
private theorem c_24 : checkTwoVarTree false (-425984) (884736) (32768) (32768) (-983040) (-98304) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨118,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 5) (.splitX3 .skip (.leaf ⟨1,-1⟩ ⟨184,-48⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)) (.splitX3 .skip (.leaf ⟨124,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)))) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,-1⟩ ⟨174,-48⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨124,-4⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)))))) .skip)) (.leaf ⟨92,-40⟩ ⟨-2,0⟩ ⟨0,1⟩ 2))
private theorem c_25 : checkTwoVarTree false (-425984) (884736) (32768) (32768) (-1015808) (-49152) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨120,2⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)) (.splitX3 .skip (.leaf ⟨116,2⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨120,4⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)) (.splitX3 .skip (.leaf ⟨116,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)))) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨120,-4⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)) (.splitX3 .skip (.leaf ⟨118,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)))))) .skip)) (.leaf ⟨110,2⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2))
private theorem c_26 : checkTwoVarTree false (-425984) (884736) (32768) (32768) (-1015808) (-16384) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree false (-425984) (884736) (32768) (32768) (-1015808) (-32768) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.leaf ⟨108,-36⟩ ⟨-2,-1⟩ ⟨0,1⟩ 2)
private theorem c_28 : checkTwoVarTree false (-425984) (884736) (32768) (32768) (-950272) (-32768) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree false (-425984) (884736) (32768) (32768) (-983040) (-32768) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY3 t_24 t_29
private theorem c_30 : checkTwoVarTree false (-425984) (884736) (32768) (32768) (-983040) (-65536) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_24 c_29
private def t_31 : TwoVarTree := .splitX2 t_23 t_30
private theorem c_31 : checkTwoVarTree false (-458752) (884736) (65536) (32768) (-983040) (-65536) (65536) (65536) t_31 = true := combine_splitX2 (by decide) c_23 c_30
private def t_32 : TwoVarTree := .splitY2 t_0 t_31
private theorem c_32 : checkTwoVarTree false (-458752) (851968) (65536) (65536) (-983040) (-65536) (65536) (65536) t_32 = true := combine_splitY2 (by decide) c_0 c_31
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨118,-8⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) (.splitX3 .skip (.leaf ⟨100,40⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))) (.splitY3 .skip (.splitX3 .skip (.leaf ⟨104,36⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))))) .skip)) (.leaf ⟨108,28⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 2)) (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitX3 (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨96,40⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))) (.splitX3 .skip (.leaf ⟨116,-4⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2))) .skip) (.leaf ⟨126,58⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))))
private theorem c_33 : checkTwoVarTree false (-327680) (851968) (65536) (65536) (-983040) (-65536) (65536) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (-983040) (-65536) (65536) (65536) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_35 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (-851968) (-65536) (65536) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (-917504) (-65536) (131072) (65536) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨124,48⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨112,24⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨138,4⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_37 : checkTwoVarTree false (-507904) (933888) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨108,0⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) (.splitX3 (.leaf ⟨116,-2⟩ ⟨-2,0⟩ ⟨-1,1⟩ 5) (.leaf ⟨1,0⟩ ⟨140,16⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 5) (.splitX3 (.leaf ⟨1,0⟩ ⟨142,32⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨0,0⟩ 3))))
private theorem c_38 : checkTwoVarTree false (-475136) (933888) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree false (-491520) (933888) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)
private theorem c_40 : checkTwoVarTree false (-491520) (933888) (32768) (16384) (-950272) (-98304) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX3 t_39 t_40
private theorem c_41 : checkTwoVarTree false (-491520) (933888) (32768) (16384) (-983040) (-98304) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨100,16⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨88,8⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨84,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨178,4⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_42 : checkTwoVarTree false (-507904) (933888) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,-1⟩ ⟨218,-42⟩ ⟨8,-24⟩ 2) (.splitY3 (.leaf ⟨0,0⟩ ⟨102,0⟩ ⟨-1,-41⟩ 5) (.leaf ⟨1,0⟩ ⟨82,6⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,-1⟩ ⟨198,-72⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨136,4⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,-1⟩ ⟨218,-88⟩ ⟨3,-24⟩ 5) (.leaf ⟨1,0⟩ ⟨152,8⟩ ⟨0,0⟩ 3)))
private theorem c_43 : checkTwoVarTree false (-475136) (925696) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨166,20⟩ ⟨0,-11⟩ 3) (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨-1,-13⟩ 5)) (.leaf ⟨1,0⟩ ⟨168,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨148,24⟩ ⟨0,-1⟩ 7) (.leaf ⟨1,0⟩ ⟨150,-16⟩ ⟨0,0⟩ 2)))
private theorem c_44 : checkTwoVarTree false (-475136) (942080) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree false (-475136) (933888) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX2 t_42 t_45
private theorem c_46 : checkTwoVarTree false (-491520) (933888) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_46 = true := combine_splitX2 (by decide) c_42 c_45
private def t_47 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)
private theorem c_47 : checkTwoVarTree false (-491520) (933888) (32768) (16384) (-950272) (-32768) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX3 t_46 t_47
private theorem c_48 : checkTwoVarTree false (-491520) (933888) (32768) (16384) (-983040) (-32768) (65536) (32768) t_48 = true := combine_splitX3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY3 t_41 t_48
private theorem c_49 : checkTwoVarTree false (-491520) (933888) (32768) (16384) (-983040) (-65536) (65536) (65536) t_49 = true := combine_splitY3 (by decide) c_41 c_48
private def t_50 : TwoVarTree := .skip
private theorem c_50 : checkTwoVarTree false (-491520) (966656) (32768) (16384) (-983040) (-65536) (65536) (65536) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree false (-491520) (950272) (32768) (32768) (-983040) (-65536) (65536) (65536) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY3 (.leaf ⟨110,-4⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,-1⟩ ⟨184,-56⟩ ⟨0,0⟩ 4) (.leaf ⟨1,-1⟩ ⟨174,-48⟩ ⟨0,0⟩ 7)) (.leaf ⟨1,0⟩ ⟨148,38⟩ ⟨-1,-6⟩ 3)))
private theorem c_52 : checkTwoVarTree false (-442368) (925696) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨124,-8⟩ ⟨-2,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨110,16⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨100,20⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨86,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨0,0⟩ 3)))
private theorem c_53 : checkTwoVarTree false (-442368) (942080) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY2 t_52 t_53
private theorem c_54 : checkTwoVarTree false (-442368) (933888) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_54 = true := combine_splitY2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY3 (.leaf ⟨108,10⟩ ⟨-2,-1⟩ ⟨-1,1⟩ 3) (.leaf ⟨100,8⟩ ⟨-2,-1⟩ ⟨-1,1⟩ 3))
private theorem c_55 : checkTwoVarTree false (-409600) (925696) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.leaf ⟨112,-8⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨98,20⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨112,-4⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨72,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 5)))) (.leaf ⟨1,0⟩ ⟨106,0⟩ ⟨0,0⟩ 4)))
private theorem c_56 : checkTwoVarTree false (-409600) (942080) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree false (-409600) (933888) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX2 t_54 t_57
private theorem c_58 : checkTwoVarTree false (-425984) (933888) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_54 c_57
private def t_59 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)
private theorem c_59 : checkTwoVarTree false (-425984) (933888) (32768) (16384) (-950272) (-98304) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree false (-425984) (933888) (32768) (16384) (-983040) (-98304) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,-1⟩ ⟨194,-56⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,-1⟩ ⟨170,-48⟩ ⟨0,0⟩ 4) (.leaf ⟨1,-1⟩ ⟨182,-56⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨152,48⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,-1⟩ ⟨204,-64⟩ ⟨-2,-6⟩ 5) (.splitY2 (.leaf ⟨1,-1⟩ ⟨178,-48⟩ ⟨0,0⟩ 4) (.leaf ⟨1,-1⟩ ⟨190,-56⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨110,0⟩ ⟨0,0⟩ 5)))
private theorem c_61 : checkTwoVarTree false (-442368) (925696) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨154,46⟩ ⟨2,-10⟩ 3) (.leaf ⟨1,0⟩ ⟨106,18⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨142,24⟩ ⟨3,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨116,24⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨0,0⟩ 3)))
private theorem c_62 : checkTwoVarTree false (-442368) (942080) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree false (-442368) (933888) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,-1⟩ ⟨174,-32⟩ ⟨0,0⟩ 4) (.leaf ⟨1,-1⟩ ⟨176,-48⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨1,-1⟩ ⟨190,-32⟩ ⟨0,0⟩ 4))) (.leaf ⟨120,-2⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,-1⟩ ⟨180,-32⟩ ⟨0,0⟩ 4) (.leaf ⟨1,-1⟩ ⟨182,-48⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨1,-1⟩ ⟨180,-40⟩ ⟨0,0⟩ 4))) (.leaf ⟨124,8⟩ ⟨-2,-2⟩ ⟨-1,1⟩ 2)))
private theorem c_64 : checkTwoVarTree false (-409600) (925696) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨100,24⟩ ⟨0,0⟩ 3) (.leaf ⟨0,-1⟩ ⟨214,-16⟩ ⟨8,-23⟩ 2)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨76,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨78,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨96,16⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨116,0⟩ ⟨0,0⟩ 3))
private theorem c_65 : checkTwoVarTree false (-409600) (942080) (16384) (8192) (-1015808) (-49152) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-20⟩ ⟨3,-31⟩ 3) (.leaf ⟨1,0⟩ ⟨118,44⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨0,0⟩ 3))
private theorem c_66 : checkTwoVarTree false (-409600) (942080) (16384) (8192) (-1015808) (-16384) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree false (-409600) (942080) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY2 t_64 t_67
private theorem c_68 : checkTwoVarTree false (-409600) (933888) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_68 = true := combine_splitY2 (by decide) c_64 c_67
private def t_69 : TwoVarTree := .splitX2 t_63 t_68
private theorem c_69 : checkTwoVarTree false (-425984) (933888) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_69 = true := combine_splitX2 (by decide) c_63 c_68
private def t_70 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2)
private theorem c_70 : checkTwoVarTree false (-425984) (933888) (32768) (16384) (-950272) (-32768) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX3 t_69 t_70
private theorem c_71 : checkTwoVarTree false (-425984) (933888) (32768) (16384) (-983040) (-32768) (65536) (32768) t_71 = true := combine_splitX3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY3 t_60 t_71
private theorem c_72 : checkTwoVarTree false (-425984) (933888) (32768) (16384) (-983040) (-65536) (65536) (65536) t_72 = true := combine_splitY3 (by decide) c_60 c_71
private def t_73 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨130,16⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨128,16⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨142,-16⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_73 : checkTwoVarTree false (-442368) (966656) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨108,-4⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) (.leaf ⟨1,0⟩ ⟨150,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨130,24⟩ ⟨-1,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨126,16⟩ ⟨-2,-4⟩ 3)) (.leaf ⟨1,0⟩ ⟨152,-8⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨148,0⟩ ⟨0,0⟩ 4))
private theorem c_74 : checkTwoVarTree false (-409600) (966656) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree false (-425984) (966656) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)
private theorem c_76 : checkTwoVarTree false (-425984) (966656) (32768) (16384) (-950272) (-98304) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX3 t_75 t_76
private theorem c_77 : checkTwoVarTree false (-425984) (966656) (32768) (16384) (-983040) (-98304) (65536) (32768) t_77 = true := combine_splitX3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨110,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨168,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨144,16⟩ ⟨0,0⟩ 4)) .skip)
private theorem c_78 : checkTwoVarTree false (-442368) (966656) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨122,14⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨128,4⟩ ⟨-1,-10⟩ 4)) (.leaf ⟨1,0⟩ ⟨152,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨134,2⟩ ⟨-2,-11⟩ 4) (.leaf ⟨1,0⟩ ⟨146,32⟩ ⟨1,-3⟩ 3)) (.leaf ⟨1,0⟩ ⟨164,-16⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨158,0⟩ ⟨0,0⟩ 5))
private theorem c_79 : checkTwoVarTree false (-409600) (966656) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree false (-425984) (966656) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)
private theorem c_81 : checkTwoVarTree false (-425984) (966656) (32768) (16384) (-950272) (-32768) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree false (-425984) (966656) (32768) (16384) (-983040) (-32768) (65536) (32768) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitY3 t_77 t_82
private theorem c_83 : checkTwoVarTree false (-425984) (966656) (32768) (16384) (-983040) (-65536) (65536) (65536) t_83 = true := combine_splitY3 (by decide) c_77 c_82
private def t_84 : TwoVarTree := .splitY2 t_72 t_83
private theorem c_84 : checkTwoVarTree false (-425984) (950272) (32768) (32768) (-983040) (-65536) (65536) (65536) t_84 = true := combine_splitY2 (by decide) c_72 c_83
private def t_85 : TwoVarTree := .splitX2 t_51 t_84
private theorem c_85 : checkTwoVarTree false (-458752) (950272) (65536) (32768) (-983040) (-65536) (65536) (65536) t_85 = true := combine_splitX2 (by decide) c_51 c_84
private def t_86 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_86 : checkTwoVarTree false (-458752) (950272) (65536) (32768) (-851968) (-65536) (65536) (65536) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX3 t_85 t_86
private theorem c_87 : checkTwoVarTree false (-458752) (950272) (65536) (32768) (-917504) (-65536) (131072) (65536) t_87 = true := combine_splitX3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .skip
private theorem c_88 : checkTwoVarTree false (-458752) (1015808) (65536) (32768) (-917504) (-65536) (131072) (65536) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY2 t_87 t_88
private theorem c_89 : checkTwoVarTree false (-458752) (983040) (65536) (65536) (-917504) (-65536) (131072) (65536) t_89 = true := combine_splitY2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitY3 (.leaf ⟨120,-2⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 4) (.splitX3 .skip (.leaf ⟨92,46⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2)))
private theorem c_90 : checkTwoVarTree false (-376832) (925696) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY3 (.leaf ⟨120,2⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 6) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨112,-12⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2)) (.splitX3 .skip (.leaf ⟨112,-2⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨74,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨78,0⟩ ⟨0,0⟩ 3)))) (.splitY2 .skip (.splitY3 (.leaf ⟨110,10⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨76,0⟩ ⟨0,0⟩ 3))))) (.leaf ⟨92,40⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2)))
private theorem c_91 : checkTwoVarTree false (-376832) (942080) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree false (-376832) (933888) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨124,6⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 5) (.splitX3 .skip (.leaf ⟨96,40⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2))) (.splitY3 (.splitX3 .skip (.leaf ⟨100,42⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2)) (.splitX3 .skip (.leaf ⟨88,54⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2))))
private theorem c_93 : checkTwoVarTree false (-344064) (933888) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree false (-360448) (933888) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.leaf ⟨110,40⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 2)
private theorem c_95 : checkTwoVarTree false (-360448) (933888) (32768) (16384) (-950272) (-98304) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX3 t_94 t_95
private theorem c_96 : checkTwoVarTree false (-360448) (933888) (32768) (16384) (-983040) (-98304) (65536) (32768) t_96 = true := combine_splitX3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨112,-8⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2)))
private theorem c_97 : checkTwoVarTree false (-376832) (925696) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨108,-2⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨72,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨80,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨132,24⟩ ⟨0,-2⟩ 3)))) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨78,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨80,0⟩ ⟨0,0⟩ 3))))) (.leaf ⟨1,0⟩ ⟨116,0⟩ ⟨0,0⟩ 6))
private theorem c_98 : checkTwoVarTree false (-376832) (942080) (16384) (8192) (-1015808) (-49152) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨102,18⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨76,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨122,6⟩ ⟨0,-8⟩ 3)) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 7))) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨144,24⟩ ⟨2,-12⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨152,40⟩ ⟨2,-12⟩ 2))))) (.leaf ⟨1,0⟩ ⟨122,0⟩ ⟨0,0⟩ 5))
private theorem c_99 : checkTwoVarTree false (-376832) (942080) (16384) (8192) (-1015808) (-16384) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY3 t_98 t_99
private theorem c_100 : checkTwoVarTree false (-376832) (942080) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_100 = true := combine_splitY3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitY2 t_97 t_100
private theorem c_101 : checkTwoVarTree false (-376832) (933888) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_101 = true := combine_splitY2 (by decide) c_97 c_100
private def t_102 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨90,44⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2)) (.splitX3 .skip (.leaf ⟨120,0⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2))) (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,-1⟩ ⟨174,-56⟩ ⟨0,-4⟩ 3)) .skip) (.leaf ⟨88,50⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,-1⟩ ⟨184,-56⟩ ⟨0,-8⟩ 4)) .skip) (.leaf ⟨1,0⟩ ⟨118,16⟩ ⟨0,0⟩ 4))))
private theorem c_102 : checkTwoVarTree false (-344064) (933888) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX2 t_101 t_102
private theorem c_103 : checkTwoVarTree false (-360448) (933888) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_103 = true := combine_splitX2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.leaf ⟨110,-40⟩ ⟨-2,0⟩ ⟨0,1⟩ 2)
private theorem c_104 : checkTwoVarTree false (-360448) (933888) (32768) (16384) (-950272) (-32768) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX3 t_103 t_104
private theorem c_105 : checkTwoVarTree false (-360448) (933888) (32768) (16384) (-983040) (-32768) (65536) (32768) t_105 = true := combine_splitX3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitY3 t_96 t_105
private theorem c_106 : checkTwoVarTree false (-360448) (933888) (32768) (16384) (-983040) (-65536) (65536) (65536) t_106 = true := combine_splitY3 (by decide) c_96 c_105
private def t_107 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨114,0⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 4) (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨74,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨134,28⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨82,0⟩ ⟨0,0⟩ 8)) (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨154,32⟩ ⟨0,0⟩ 4))
private theorem c_107 : checkTwoVarTree false (-376832) (966656) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨118,0⟩ ⟨0,-2⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨120,0⟩ ⟨0,0⟩ 3)))
private theorem c_108 : checkTwoVarTree false (-344064) (958464) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨128,16⟩ ⟨0,-2⟩ 4) (.leaf ⟨1,0⟩ ⟨186,16⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨128,16⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨0,0⟩ 3)))
private theorem c_109 : checkTwoVarTree false (-344064) (974848) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY2 t_108 t_109
private theorem c_110 : checkTwoVarTree false (-344064) (966656) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_110 = true := combine_splitY2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitX2 t_107 t_110
private theorem c_111 : checkTwoVarTree false (-360448) (966656) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_111 = true := combine_splitX2 (by decide) c_107 c_110
private def t_112 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)
private theorem c_112 : checkTwoVarTree false (-360448) (966656) (32768) (16384) (-950272) (-98304) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX3 t_111 t_112
private theorem c_113 : checkTwoVarTree false (-360448) (966656) (32768) (16384) (-983040) (-98304) (65536) (32768) t_113 = true := combine_splitX3 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨130,16⟩ ⟨-1,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨82,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-42⟩ ⟨3,-21⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨76,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨136,36⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨0,0⟩ 3)))
private theorem c_114 : checkTwoVarTree false (-376832) (958464) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨158,18⟩ ⟨0,-2⟩ 5))
private theorem c_115 : checkTwoVarTree false (-376832) (974848) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitY2 t_114 t_115
private theorem c_116 : checkTwoVarTree false (-376832) (966656) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_116 = true := combine_splitY2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨120,32⟩ ⟨0,-2⟩ 4) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,-1⟩ ⟨188,-28⟩ ⟨3,-23⟩ 3) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨0,0⟩ 3)))
private theorem c_117 : checkTwoVarTree false (-344064) (958464) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨108,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨156,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨166,-16⟩ ⟨0,0⟩ 3)))
private theorem c_118 : checkTwoVarTree false (-344064) (974848) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitY2 t_117 t_118
private theorem c_119 : checkTwoVarTree false (-344064) (966656) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_119 = true := combine_splitY2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitX2 t_116 t_119
private theorem c_120 : checkTwoVarTree false (-360448) (966656) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_120 = true := combine_splitX2 (by decide) c_116 c_119
private def t_121 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2)
private theorem c_121 : checkTwoVarTree false (-360448) (966656) (32768) (16384) (-950272) (-32768) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitX3 t_120 t_121
private theorem c_122 : checkTwoVarTree false (-360448) (966656) (32768) (16384) (-983040) (-32768) (65536) (32768) t_122 = true := combine_splitX3 (by decide) c_120 c_121
private def t_123 : TwoVarTree := .splitY3 t_113 t_122
private theorem c_123 : checkTwoVarTree false (-360448) (966656) (32768) (16384) (-983040) (-65536) (65536) (65536) t_123 = true := combine_splitY3 (by decide) c_113 c_122
private def t_124 : TwoVarTree := .splitY2 t_106 t_123
private theorem c_124 : checkTwoVarTree false (-360448) (950272) (32768) (32768) (-983040) (-65536) (65536) (65536) t_124 = true := combine_splitY2 (by decide) c_106 c_123
private def t_125 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨104,48⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitX3 .skip (.leaf ⟨94,54⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2))) (.splitY3 (.splitX3 .skip (.leaf ⟨96,64⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2)) (.splitX3 .skip (.leaf ⟨100,-48⟩ ⟨-2,0⟩ ⟨0,1⟩ 2)))) (.leaf ⟨112,28⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 2)) (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨90,-52⟩ ⟨-2,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨92,-40⟩ ⟨-2,0⟩ ⟨0,1⟩ 2))) (.leaf ⟨118,58⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2)))
private theorem c_125 : checkTwoVarTree false (-294912) (933888) (32768) (16384) (-983040) (-65536) (65536) (65536) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨112,12⟩ ⟨-2,-1⟩ ⟨-1,1⟩ 5) (.leaf ⟨1,0⟩ ⟨116,0⟩ ⟨0,-1⟩ 5)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨88,2⟩ ⟨0,-2⟩ 3)) .skip) (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨0,-1⟩ 5)))
private theorem c_126 : checkTwoVarTree false (-311296) (958464) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨112,0⟩ ⟨0,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨122,8⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨148,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨148,16⟩ ⟨0,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨126,14⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨140,-16⟩ ⟨0,-1⟩ 3)))
private theorem c_127 : checkTwoVarTree false (-311296) (974848) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitY2 t_126 t_127
private theorem c_128 : checkTwoVarTree false (-311296) (966656) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_128 = true := combine_splitY2 (by decide) c_126 c_127
private def t_129 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨92,68⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨112,0⟩ ⟨0,-1⟩ 5))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨120,14⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,0⟩ ⟨116,16⟩ ⟨1,-2⟩ 4)) (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨120,16⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨100,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨0,-1⟩ 3))))
private theorem c_129 : checkTwoVarTree false (-278528) (966656) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitX2 t_128 t_129
private theorem c_130 : checkTwoVarTree false (-294912) (966656) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_130 = true := combine_splitX2 (by decide) c_128 c_129
private def t_131 : TwoVarTree := (.leaf ⟨120,4⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 2)
private theorem c_131 : checkTwoVarTree false (-294912) (966656) (32768) (16384) (-950272) (-98304) (32768) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := .splitX3 t_130 t_131
private theorem c_132 : checkTwoVarTree false (-294912) (966656) (32768) (16384) (-983040) (-98304) (65536) (32768) t_132 = true := combine_splitX3 (by decide) c_130 c_131
private def t_133 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨102,8⟩ ⟨0,-4⟩ 4)) .skip) (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨0,-1⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨88,0⟩ ⟨0,0⟩ 4)) .skip) (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨0,-1⟩ 4)))
private theorem c_133 : checkTwoVarTree false (-311296) (958464) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨136,16⟩ ⟨0,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨126,12⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨152,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨130,16⟩ ⟨0,-2⟩ 4) (.leaf ⟨1,0⟩ ⟨116,0⟩ ⟨0,-4⟩ 4)) (.leaf ⟨1,0⟩ ⟨154,-16⟩ ⟨0,0⟩ 3)))
private theorem c_134 : checkTwoVarTree false (-311296) (974848) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := .splitY2 t_133 t_134
private theorem c_135 : checkTwoVarTree false (-311296) (966656) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_135 = true := combine_splitY2 (by decide) c_133 c_134
private def t_136 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨116,0⟩ ⟨0,-1⟩ 5)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨120,0⟩ ⟨0,-1⟩ 5))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨120,4⟩ ⟨0,-4⟩ 5) (.leaf ⟨1,0⟩ ⟨110,8⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨164,16⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨144,76⟩ ⟨2,-5⟩ 3) (.leaf ⟨1,0⟩ ⟨114,4⟩ ⟨1,-3⟩ 5)) (.leaf ⟨1,0⟩ ⟨154,0⟩ ⟨0,-1⟩ 3))))
private theorem c_136 : checkTwoVarTree false (-278528) (966656) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := .splitX2 t_135 t_136
private theorem c_137 : checkTwoVarTree false (-294912) (966656) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_137 = true := combine_splitX2 (by decide) c_135 c_136
private def t_138 : TwoVarTree := (.leaf ⟨132,-48⟩ ⟨0,0⟩ ⟨0,1⟩ 2)
private theorem c_138 : checkTwoVarTree false (-294912) (966656) (32768) (16384) (-950272) (-32768) (32768) (32768) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitX3 t_137 t_138
private theorem c_139 : checkTwoVarTree false (-294912) (966656) (32768) (16384) (-983040) (-32768) (65536) (32768) t_139 = true := combine_splitX3 (by decide) c_137 c_138
private def t_140 : TwoVarTree := .splitY3 t_132 t_139
private theorem c_140 : checkTwoVarTree false (-294912) (966656) (32768) (16384) (-983040) (-65536) (65536) (65536) t_140 = true := combine_splitY3 (by decide) c_132 c_139
private def t_141 : TwoVarTree := .splitY2 t_125 t_140
private theorem c_141 : checkTwoVarTree false (-294912) (950272) (32768) (32768) (-983040) (-65536) (65536) (65536) t_141 = true := combine_splitY2 (by decide) c_125 c_140
private def t_142 : TwoVarTree := .splitX2 t_124 t_141
private theorem c_142 : checkTwoVarTree false (-327680) (950272) (65536) (32768) (-983040) (-65536) (65536) (65536) t_142 = true := combine_splitX2 (by decide) c_124 c_141
private def t_143 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_143 : checkTwoVarTree false (-327680) (950272) (65536) (32768) (-851968) (-65536) (65536) (65536) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := .splitX3 t_142 t_143
private theorem c_144 : checkTwoVarTree false (-327680) (950272) (65536) (32768) (-917504) (-65536) (131072) (65536) t_144 = true := combine_splitX3 (by decide) c_142 c_143
private def t_145 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨162,-16⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨174,-16⟩ ⟨0,0⟩ 7) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2))) .skip)
private theorem c_145 : checkTwoVarTree false (-360448) (1015808) (32768) (32768) (-983040) (-65536) (65536) (65536) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,0⟩ ⟨212,30⟩ ⟨0,-2⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨0,-1⟩ 7) (.leaf ⟨1,0⟩ ⟨156,-16⟩ ⟨0,-1⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))
private theorem c_146 : checkTwoVarTree false (-294912) (999424) (32768) (16384) (-983040) (-98304) (65536) (32768) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨172,-16⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨0,-1⟩ 6)) (.leaf ⟨1,0⟩ ⟨160,-16⟩ ⟨0,-1⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2))
private theorem c_147 : checkTwoVarTree false (-294912) (999424) (32768) (16384) (-983040) (-32768) (65536) (32768) t_147 = true := by decide +kernel
private def t_148 : TwoVarTree := .splitY3 t_146 t_147
private theorem c_148 : checkTwoVarTree false (-294912) (999424) (32768) (16384) (-983040) (-65536) (65536) (65536) t_148 = true := combine_splitY3 (by decide) c_146 c_147
private def t_149 : TwoVarTree := .skip
private theorem c_149 : checkTwoVarTree false (-294912) (1032192) (32768) (16384) (-983040) (-65536) (65536) (65536) t_149 = true := by decide +kernel
private def t_150 : TwoVarTree := .splitY2 t_148 t_149
private theorem c_150 : checkTwoVarTree false (-294912) (1015808) (32768) (32768) (-983040) (-65536) (65536) (65536) t_150 = true := combine_splitY2 (by decide) c_148 c_149
private def t_151 : TwoVarTree := .splitX2 t_145 t_150
private theorem c_151 : checkTwoVarTree false (-327680) (1015808) (65536) (32768) (-983040) (-65536) (65536) (65536) t_151 = true := combine_splitX2 (by decide) c_145 c_150
private def t_152 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_152 : checkTwoVarTree false (-327680) (1015808) (65536) (32768) (-851968) (-65536) (65536) (65536) t_152 = true := by decide +kernel
private def t_153 : TwoVarTree := .splitX3 t_151 t_152
private theorem c_153 : checkTwoVarTree false (-327680) (1015808) (65536) (32768) (-917504) (-65536) (131072) (65536) t_153 = true := combine_splitX3 (by decide) c_151 c_152
private def t_154 : TwoVarTree := .splitY2 t_144 t_153
private theorem c_154 : checkTwoVarTree false (-327680) (983040) (65536) (65536) (-917504) (-65536) (131072) (65536) t_154 = true := combine_splitY2 (by decide) c_144 c_153
private def t_155 : TwoVarTree := .splitX2 t_89 t_154
private theorem c_155 : checkTwoVarTree false (-393216) (983040) (131072) (65536) (-917504) (-65536) (131072) (65536) t_155 = true := combine_splitX2 (by decide) c_89 c_154
private def t_156 : TwoVarTree := .splitY2 t_36 t_155
private theorem c_156 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-917504) (-65536) (131072) (65536) t_156 = true := combine_splitY2 (by decide) c_36 c_155

def s2_tree_56 : TwoVarTree := t_156
theorem s2_cert_56 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-917504) (-65536) (131072) (65536) s2_tree_56 = true := c_156

end DualSmale
