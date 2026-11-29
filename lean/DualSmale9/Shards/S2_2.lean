import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,1⟩ ⟨188,48⟩ 7)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,1⟩ ⟨182,56⟩ 5) (.leafQ3 5)) .skip))
private theorem c_0 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-229376) (-1032192) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,1⟩ ⟨166,16⟩ 5) (.leaf ⟨1,0⟩ ⟨0,1⟩ ⟨154,8⟩ 6)) (.splitY3 (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨170,0⟩ 4) (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨146,12⟩ 5))) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,1⟩ ⟨160,16⟩ 5) (.leaf ⟨1,0⟩ ⟨0,1⟩ ⟨144,16⟩ 6)) (.splitY3 (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨170,0⟩ 4) (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨142,16⟩ 5))) .skip))
private theorem c_1 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-229376) (-999424) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-229376) (-1015808) (32768) (32768) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 4)) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) .skip))
private theorem c_3 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-163840) (-1032192) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨178,-8⟩ 5)) (.splitY3 (.leafQ3 4) (.leafQ3 5))) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨166,14⟩ 5)) (.leafQ3 5)) (.splitX3 .skip (.leafQ3 3))))
private theorem c_4 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-163840) (-999424) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-163840) (-1015808) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX3 t_2 t_5
private theorem c_6 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-196608) (-1015808) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .skip
private theorem c_7 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (-196608) (-1015808) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (-196608) (-1015808) (65536) (32768) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,2⟩ ⟨186,62⟩ 6) (.leafQ3 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨1,1⟩ ⟨208,44⟩ 5) (.leafQ3 3)) .skip))
private theorem c_9 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-229376) (-1032192) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨168,0⟩ 4) (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨144,16⟩ 8)) (.splitY3 (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨166,8⟩ 4) (.leaf ⟨1,0⟩ ⟨1,1⟩ ⟨150,12⟩ 5))) (.splitX3 .skip (.leafQ3 3)))
private theorem c_10 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (-229376) (-999424) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨1,1⟩ ⟨168,2⟩ 4) (.leaf ⟨1,0⟩ ⟨1,1⟩ ⟨146,12⟩ 5)) (.leafQ3 5)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_11 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (-229376) (-999424) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-229376) (-999424) (32768) (16384) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY3 t_9 t_12
private theorem c_13 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-229376) (-1015808) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip))
private theorem c_14 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-163840) (-1032192) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_15 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-163840) (-999424) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-163840) (-1015808) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX3 t_13 t_16
private theorem c_17 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-196608) (-1015808) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (-196608) (-1015808) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (-196608) (-1015808) (65536) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY2 t_8 t_19
private theorem c_20 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-196608) (-1015808) (65536) (32768) t_20 = true := combine_splitY2 (by decide) c_8 c_19
private def t_21 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨124,-22⟩ ⟨-1,-1⟩ ⟨-2,1⟩ 3) (.splitX3 (.leaf ⟨118,40⟩ ⟨0,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨114,52⟩ ⟨0,-1⟩ ⟨-2,0⟩ 3))) (.splitX2 (.leaf ⟨90,-64⟩ ⟨-1,0⟩ ⟨0,2⟩ 3) (.leaf ⟨126,56⟩ ⟨0,-1⟩ ⟨0,0⟩ 3))) (.leaf ⟨124,-46⟩ ⟨-1,0⟩ ⟨0,2⟩ 2)) (.splitY2 (.leaf ⟨112,60⟩ ⟨0,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨114,-76⟩ ⟨-1,0⟩ ⟨0,2⟩ 3)))
private theorem c_21 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-196608) (-950272) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX3 .skip (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_22 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (-196608) (-950272) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (-196608) (-950272) (65536) (32768) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨124,-60⟩ ⟨-1,0⟩ ⟨0,2⟩ 4) (.leaf ⟨112,0⟩ ⟨-1,0⟩ ⟨-1,1⟩ 3)) (.leaf ⟨128,-26⟩ ⟨-1,0⟩ ⟨-1,2⟩ 3)) (.splitX3 (.splitY3 .skip (.leaf ⟨190,10⟩ ⟨-1,0⟩ ⟨-1,3⟩ 2)) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_24 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (-196608) (-950272) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-196608) (-950272) (65536) (32768) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY3 t_20 t_25
private theorem c_26 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-196608) (-983040) (65536) (65536) t_26 = true := combine_splitY3 (by decide) c_20 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip))
private theorem c_27 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-98304) (-1032192) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 4)) (.splitX3 .skip (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 5)))
private theorem c_28 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-98304) (-999424) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY3 t_27 t_28
private theorem c_29 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-98304) (-1015808) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) .skip))
private theorem c_30 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-32768) (-1032192) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 4))))
private theorem c_31 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-32768) (-999424) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY3 t_30 t_31
private theorem c_32 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-32768) (-1015808) (32768) (32768) t_32 = true := combine_splitY3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX3 t_29 t_32
private theorem c_33 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-65536) (-1015808) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_29 c_32
private def t_34 : TwoVarTree := .skip
private theorem c_34 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (-65536) (-1015808) (65536) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (-65536) (-1015808) (65536) (32768) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.splitX2 (.leafQ3 4) .skip))
private theorem c_36 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-98304) (-1032192) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leaf ⟨128,-28⟩ ⟨-1,0⟩ ⟨-1,2⟩ 4)))
private theorem c_37 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-98304) (-999424) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-98304) (-1015808) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 5))))
private theorem c_39 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-32768) (-1032192) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leaf ⟨122,-70⟩ ⟨-1,0⟩ ⟨0,4⟩ 4))) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leafQ3 5) (.leaf ⟨130,-2⟩ ⟨-1,0⟩ ⟨-2,3⟩ 3))))
private theorem c_40 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-32768) (-999424) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-32768) (-1015808) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX3 t_38 t_41
private theorem c_42 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-65536) (-1015808) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_38 c_41
private def t_43 : TwoVarTree := .skip
private theorem c_43 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (-65536) (-1015808) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (-65536) (-1015808) (65536) (32768) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY2 t_35 t_44
private theorem c_45 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-65536) (-1015808) (65536) (32768) t_45 = true := combine_splitY2 (by decide) c_35 c_44
private def t_46 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨126,60⟩ ⟨0,-1⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.splitX2 (.leaf ⟨144,-18⟩ ⟨-1,0⟩ ⟨-2,1⟩ 7) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_46 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-65536) (-950272) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY3 t_45 t_46
private theorem c_47 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-65536) (-983040) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX3 t_26 t_47
private theorem c_48 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-131072) (-983040) (131072) (65536) t_48 = true := combine_splitX3 (by decide) c_26 c_47
private def t_49 : TwoVarTree := .skip
private theorem c_49 : checkTwoVarTree false (-655360) (131072) (131072) (131072) (-131072) (-983040) (131072) (65536) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree false (-786432) (131072) (262144) (131072) (-131072) (-983040) (131072) (65536) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨1,1⟩ ⟨186,56⟩ 5) (.leafQ3 3)) (.leafQ3 4)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨1,1⟩ ⟨192,48⟩ 4) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_51 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-229376) (-1032192) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 7) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 (.leaf ⟨122,-18⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨144,-16⟩ ⟨-1,0⟩ ⟨0,0⟩ 4)))
private theorem c_52 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-229376) (-999424) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY3 t_51 t_52
private theorem c_53 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-229376) (-1015808) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 6) (.leafQ3 3)) (.splitX2 (.leafQ3 4) (.leafQ3 4))) (.splitY2 (.splitX2 (.leaf ⟨116,-52⟩ ⟨-1,0⟩ ⟨0,2⟩ 3) (.leafQ3 4)) (.leaf ⟨144,-24⟩ ⟨-1,0⟩ ⟨-1,2⟩ 5)))
private theorem c_54 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-163840) (-1015808) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-196608) (-1015808) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨180,18⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_56 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (-196608) (-1015808) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (-196608) (-1015808) (65536) (32768) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨144,14⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leafQ3 5) (.leaf ⟨160,22⟩ ⟨-1,0⟩ ⟨0,0⟩ 2))))
private theorem c_58 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (-196608) (-1015808) (65536) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.splitX2 .skip (.splitY3 (.leafQ3 3) (.leafQ3 4))) (.splitX2 .skip (.splitY2 (.splitY3 (.leafQ3 3) (.leaf ⟨0,-1⟩ ⟨124,84⟩ ⟨0,0⟩ 6)) .skip)))))
private theorem c_59 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (-196608) (-1015808) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree false (-983040) (458752) (65536) (65536) (-196608) (-1015808) (65536) (32768) t_60 = true := combine_splitY2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨184,56⟩ ⟨-1,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.leaf ⟨192,54⟩ ⟨-1,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip)) (.leaf ⟨196,72⟩ ⟨-1,0⟩ ⟨0,0⟩ 5)))
private theorem c_61 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (-196608) (-1015808) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree false (-917504) (458752) (131072) (65536) (-196608) (-1015808) (65536) (32768) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY2 t_57 t_62
private theorem c_63 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-196608) (-1015808) (65536) (32768) t_63 = true := combine_splitY2 (by decide) c_57 c_62
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨160,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨180,48⟩ ⟨-1,0⟩ ⟨-2,0⟩ 5) (.leaf ⟨64,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 4))) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX3 (.leaf ⟨142,-90⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.leaf ⟨144,-56⟩ ⟨0,1⟩ ⟨0,2⟩ 2)) (.leaf ⟨158,-74⟩ ⟨0,1⟩ ⟨0,0⟩ 2))))
private theorem c_64 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-196608) (-950272) (65536) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY3 t_63 t_64
private theorem c_65 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-196608) (-983040) (65536) (65536) t_65 = true := combine_splitY3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_66 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-98304) (-1032192) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨132,-26⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨146,10⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨144,20⟩ ⟨-1,0⟩ ⟨0,0⟩ 3))
private theorem c_67 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-98304) (-999424) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-98304) (-1015808) (32768) (32768) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.splitX3 (.leafQ3 4) (.splitY3 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨184,4⟩ 6) (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨172,8⟩ 7))))
private theorem c_69 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (-32768) (-1032192) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 4)))) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 4)) (.splitY3 (.leafQ3 6) (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨176,70⟩ 7))))
private theorem c_70 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (-32768) (-1032192) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY2 t_69 t_70
private theorem c_71 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-32768) (-1032192) (32768) (16384) t_71 = true := combine_splitY2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitX2 (.leaf ⟨130,6⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨144,2⟩ ⟨-1,0⟩ ⟨-2,3⟩ 3) (.leaf ⟨160,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)))
private theorem c_72 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (-32768) (-999424) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)
private theorem c_73 : checkTwoVarTree false (-1015808) (360448) (32768) (32768) (-32768) (-999424) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.leafQ3 5) (.splitY2 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨142,12⟩ 7) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)))
private theorem c_74 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (-49152) (-999424) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.leaf ⟨164,20⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)
private theorem c_75 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (-16384) (-999424) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨158,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨140,14⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨152,-20⟩ ⟨0,0⟩ 4))
private theorem c_76 : checkTwoVarTree false (-966656) (376832) (16384) (16384) (-16384) (-999424) (16384) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨114,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨96,0⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨132,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 6)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨120,-18⟩ ⟨0,0⟩ 4))))
private theorem c_77 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (-16384) (-999424) (16384) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (-16384) (-999424) (16384) (16384) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_75 t_78
private theorem c_79 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (-16384) (-999424) (16384) (16384) t_79 = true := combine_splitY2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := .splitX3 t_74 t_79
private theorem c_80 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (-32768) (-999424) (32768) (16384) t_80 = true := combine_splitX3 (by decide) c_74 c_79
private def t_81 : TwoVarTree := .splitX2 t_73 t_80
private theorem c_81 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (-32768) (-999424) (32768) (16384) t_81 = true := combine_splitX2 (by decide) c_73 c_80
private def t_82 : TwoVarTree := .splitY2 t_72 t_81
private theorem c_82 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-32768) (-999424) (32768) (16384) t_82 = true := combine_splitY2 (by decide) c_72 c_81
private def t_83 : TwoVarTree := .splitY3 t_71 t_82
private theorem c_83 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-32768) (-1015808) (32768) (32768) t_83 = true := combine_splitY3 (by decide) c_71 c_82
private def t_84 : TwoVarTree := .splitX3 t_68 t_83
private theorem c_84 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-65536) (-1015808) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_68 c_83
private def t_85 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨178,38⟩ ⟨-1,0⟩ ⟨-2,2⟩ 2) .skip))) (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,12⟩ 3))) .skip))))
private theorem c_85 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (-65536) (-1015808) (65536) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (-65536) (-1015808) (65536) (32768) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .skip
private theorem c_87 : checkTwoVarTree false (-1015808) (425984) (32768) (32768) (-65536) (-1015808) (65536) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY3 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 5)))
private theorem c_88 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (-98304) (-1015808) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.leaf ⟨-1,0⟩ ⟨160,-22⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leafQ3 3) (.leafQ3 5)) (.leaf ⟨-1,0⟩ ⟨176,-20⟩ ⟨0,0⟩ 3)))
private theorem c_89 : checkTwoVarTree false (-966656) (409600) (16384) (16384) (-32768) (-1015808) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX3 (.leafQ3 4) (.splitY3 (.leafQ3 4) (.leafQ3 8)))
private theorem c_90 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (-32768) (-1032192) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-26⟩ ⟨0,0⟩ 3) (.leafQ3 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨120,4⟩ ⟨0,0⟩ 8))) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨144,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,4⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨144,-18⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,-8⟩ ⟨0,0⟩ 3))))
private theorem c_91 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (-32768) (-999424) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY3 t_90 t_91
private theorem c_92 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (-32768) (-1015808) (32768) (32768) t_92 = true := combine_splitY3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitX2 t_89 t_92
private theorem c_93 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (-32768) (-1015808) (32768) (32768) t_93 = true := combine_splitX2 (by decide) c_89 c_92
private def t_94 : TwoVarTree := .splitX3 t_88 t_93
private theorem c_94 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (-65536) (-1015808) (65536) (32768) t_94 = true := combine_splitX3 (by decide) c_88 c_93
private def t_95 : TwoVarTree := (.splitY3 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨176,-24⟩ ⟨-1,-1⟩ 5) (.splitY2 (.splitX3 (.leafQ3 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))))
private theorem c_95 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (-98304) (-1015808) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨184,-56⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨160,0⟩ ⟨-1,0⟩ 5))
private theorem c_96 : checkTwoVarTree false (-966656) (442368) (16384) (16384) (-32768) (-1015808) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY3 (.splitX3 (.leafQ3 4) (.splitY3 (.leafQ3 4) (.splitX3 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨94,16⟩ 3)))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_97 : checkTwoVarTree false (-933888) (434176) (16384) (8192) (-32768) (-1015808) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY3 (.splitX3 (.leafQ3 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨108,26⟩ 6) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨168,-36⟩ ⟨0,0⟩ 5))
private theorem c_98 : checkTwoVarTree false (-933888) (450560) (16384) (8192) (-32768) (-1015808) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree false (-933888) (442368) (16384) (16384) (-32768) (-1015808) (32768) (32768) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitX2 t_96 t_99
private theorem c_100 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (-32768) (-1015808) (32768) (32768) t_100 = true := combine_splitX2 (by decide) c_96 c_99
private def t_101 : TwoVarTree := .splitX3 t_95 t_100
private theorem c_101 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (-65536) (-1015808) (65536) (32768) t_101 = true := combine_splitX3 (by decide) c_95 c_100
private def t_102 : TwoVarTree := .splitY2 t_94 t_101
private theorem c_102 : checkTwoVarTree false (-950272) (425984) (32768) (32768) (-65536) (-1015808) (65536) (32768) t_102 = true := combine_splitY2 (by decide) c_94 c_101
private def t_103 : TwoVarTree := .splitX2 t_87 t_102
private theorem c_103 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (-65536) (-1015808) (65536) (32768) t_103 = true := combine_splitX2 (by decide) c_87 c_102
private def t_104 : TwoVarTree := .skip
private theorem c_104 : checkTwoVarTree false (-1015808) (491520) (32768) (32768) (-65536) (-1015808) (65536) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leaf ⟨-1,0⟩ ⟨172,-36⟩ ⟨0,0⟩ 5)) (.splitY3 (.splitX3 (.leafQ3 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨184,-38⟩ ⟨0,0⟩ 3))))
private theorem c_105 : checkTwoVarTree false (-950272) (475136) (32768) (16384) (-98304) (-1015808) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leafQ3 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨142,-28⟩ ⟨0,-1⟩ 2) (.leaf ⟨-1,0⟩ ⟨142,-16⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨176,-44⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2))))
private theorem c_106 : checkTwoVarTree false (-950272) (475136) (32768) (16384) (-32768) (-1015808) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX3 t_105 t_106
private theorem c_107 : checkTwoVarTree false (-950272) (475136) (32768) (16384) (-65536) (-1015808) (65536) (32768) t_107 = true := combine_splitX3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨172,-16⟩ ⟨0,0⟩ 8) (.leaf ⟨-1,0⟩ ⟨192,-66⟩ ⟨0,0⟩ 3)) .skip)) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨150,-30⟩ ⟨-1,0⟩ 4) .skip)))
private theorem c_108 : checkTwoVarTree false (-950272) (507904) (32768) (16384) (-65536) (-1015808) (65536) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY2 t_107 t_108
private theorem c_109 : checkTwoVarTree false (-950272) (491520) (32768) (32768) (-65536) (-1015808) (65536) (32768) t_109 = true := combine_splitY2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitX2 t_104 t_109
private theorem c_110 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (-65536) (-1015808) (65536) (32768) t_110 = true := combine_splitX2 (by decide) c_104 c_109
private def t_111 : TwoVarTree := .splitY2 t_103 t_110
private theorem c_111 : checkTwoVarTree false (-983040) (458752) (65536) (65536) (-65536) (-1015808) (65536) (32768) t_111 = true := combine_splitY2 (by decide) c_103 c_110
private def t_112 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.splitY3 .skip (.leafQ3 5))) .skip) (.splitX2 (.splitX3 (.leafQ3 7) (.splitY3 (.leafQ3 8) (.splitY2 (.leafQ3 5) (.splitX2 (.leaf ⟨0,-2⟩ ⟨1,-1⟩ ⟨206,-74⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨206,-72⟩ 7))))) .skip))
private theorem c_112 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (-98304) (-1032192) (32768) (16384) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨192,56⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨134,-90⟩ ⟨0,1⟩ ⟨0,2⟩ 2))
private theorem c_113 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (-98304) (-999424) (32768) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY3 t_112 t_113
private theorem c_114 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (-98304) (-1015808) (32768) (32768) t_114 = true := combine_splitY3 (by decide) c_112 c_113
private def t_115 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leaf ⟨176,48⟩ ⟨-1,0⟩ ⟨0,0⟩ 2))) (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨200,-64⟩ 5) .skip)))) .skip)
private theorem c_115 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (-32768) (-1032192) (32768) (16384) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.splitX2 (.leaf ⟨0,-2⟩ ⟨1,-1⟩ ⟨204,-68⟩ 6) .skip)) (.splitY2 (.splitX2 (.leaf ⟨0,-2⟩ ⟨1,-1⟩ ⟨206,-72⟩ 6) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) (.splitX3 (.leaf ⟨0,-2⟩ ⟨1,-1⟩ ⟨198,-62⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-48⟩ 3)))))
private theorem c_116 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (-49152) (-1032192) (16384) (16384) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-56⟩ 5) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-40⟩ 5) .skip)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-48⟩ 5) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨178,-32⟩ 6) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-32⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨176,-32⟩ 4)))))
private theorem c_117 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (-16384) (-1032192) (16384) (16384) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitX3 t_116 t_117
private theorem c_118 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (-32768) (-1032192) (32768) (16384) t_118 = true := combine_splitX3 (by decide) c_116 c_117
private def t_119 : TwoVarTree := .skip
private theorem c_119 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (-32768) (-1032192) (32768) (16384) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX2 t_118 t_119
private theorem c_120 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (-32768) (-1032192) (32768) (16384) t_120 = true := combine_splitX2 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitY2 t_115 t_120
private theorem c_121 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (-32768) (-1032192) (32768) (16384) t_121 = true := combine_splitY2 (by decide) c_115 c_120
private def t_122 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨184,56⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_122 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (-49152) (-999424) (16384) (16384) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨84,4⟩ 7) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨98,16⟩ 5)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨196,-56⟩ 5) .skip)) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,12⟩ 4) (.leaf ⟨102,-24⟩ ⟨0,1⟩ ⟨0,4⟩ 2)))
private theorem c_123 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (-16384) (-999424) (16384) (16384) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitX3 t_122 t_123
private theorem c_124 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (-32768) (-999424) (32768) (16384) t_124 = true := combine_splitX3 (by decide) c_122 c_123
private def t_125 : TwoVarTree := .skip
private theorem c_125 : checkTwoVarTree false (-819200) (425984) (32768) (32768) (-32768) (-999424) (32768) (16384) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (-32768) (-999424) (32768) (16384) t_126 = true := combine_splitX2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,-44⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,-28⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,-48⟩ ⟨0,-1⟩ 2) (.leaf ⟨-1,0⟩ ⟨126,-34⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨134,-18⟩ ⟨-1,0⟩ 6))
private theorem c_127 : checkTwoVarTree false (-901120) (475136) (16384) (16384) (-32768) (-999424) (32768) (16384) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨0,-2⟩ ⟨1,-1⟩ ⟨198,-70⟩ 3) (.leaf ⟨0,-2⟩ ⟨1,-1⟩ ⟨208,-54⟩ 3)) (.leaf ⟨144,-58⟩ ⟨0,1⟩ ⟨0,4⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨176,-48⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-32⟩ 3)) (.leaf ⟨120,-34⟩ ⟨0,1⟩ ⟨0,4⟩ 2)))
private theorem c_128 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (-32768) (-999424) (32768) (16384) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitX2 t_127 t_128
private theorem c_129 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (-32768) (-999424) (32768) (16384) t_129 = true := combine_splitX2 (by decide) c_127 c_128
private def t_130 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)
private theorem c_130 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (-32768) (-999424) (32768) (16384) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitY2 t_129 t_130
private theorem c_131 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (-32768) (-999424) (32768) (16384) t_131 = true := combine_splitY2 (by decide) c_129 c_130
private def t_132 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 6) (.leaf ⟨132,-42⟩ ⟨0,1⟩ ⟨0,4⟩ 2))
private theorem c_132 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (-32768) (-999424) (32768) (16384) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitX2 t_131 t_132
private theorem c_133 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (-32768) (-999424) (32768) (16384) t_133 = true := combine_splitX2 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitY2 t_126 t_133
private theorem c_134 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (-32768) (-999424) (32768) (16384) t_134 = true := combine_splitY2 (by decide) c_126 c_133
private def t_135 : TwoVarTree := .splitY3 t_121 t_134
private theorem c_135 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (-32768) (-1015808) (32768) (32768) t_135 = true := combine_splitY3 (by decide) c_121 c_134
private def t_136 : TwoVarTree := .splitX3 t_114 t_135
private theorem c_136 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (-65536) (-1015808) (65536) (32768) t_136 = true := combine_splitX3 (by decide) c_114 c_135
private def t_137 : TwoVarTree := .splitX2 t_111 t_136
private theorem c_137 : checkTwoVarTree false (-917504) (458752) (131072) (65536) (-65536) (-1015808) (65536) (32768) t_137 = true := combine_splitX2 (by decide) c_111 c_136
private def t_138 : TwoVarTree := .splitY2 t_86 t_137
private theorem c_138 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-65536) (-1015808) (65536) (32768) t_138 = true := combine_splitY2 (by decide) c_86 c_137
private def t_139 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨176,50⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_139 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-65536) (-950272) (65536) (32768) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := .splitY3 t_138 t_139
private theorem c_140 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-65536) (-983040) (65536) (65536) t_140 = true := combine_splitY3 (by decide) c_138 c_139
private def t_141 : TwoVarTree := .splitX3 t_65 t_140
private theorem c_141 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-131072) (-983040) (131072) (65536) t_141 = true := combine_splitX3 (by decide) c_65 c_140
private def t_142 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨64,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 3)) .skip))) (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_142 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (-131072) (-983040) (131072) (65536) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := .splitX2 t_141 t_142
private theorem c_143 : checkTwoVarTree false (-786432) (393216) (262144) (131072) (-131072) (-983040) (131072) (65536) t_143 = true := combine_splitX2 (by decide) c_141 c_142
private def t_144 : TwoVarTree := .splitY2 t_50 t_143
private theorem c_144 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-131072) (-983040) (131072) (65536) t_144 = true := combine_splitY2 (by decide) c_50 c_143
private def t_145 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_145 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-131072) (-851968) (131072) (65536) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := .splitY3 t_144 t_145
private theorem c_146 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-131072) (-917504) (131072) (131072) t_146 = true := combine_splitY3 (by decide) c_144 c_145

def s2_tree_2 : TwoVarTree := t_146
theorem s2_cert_2 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-131072) (-917504) (131072) (131072) s2_tree_2 = true := c_146

end DualSmale
