import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,-42⟩ 5)) (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-4⟩ 3))))
private theorem c_0 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-1032192) (-245760) (16384) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,10⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,16⟩ 3)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,16⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,20⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,8⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,-4⟩ 4)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,4⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,-4⟩ 3))))
private theorem c_1 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-999424) (-245760) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX3 t_0 t_1
private theorem c_2 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-1015808) (-245760) (32768) (16384) t_2 = true := combine_splitX3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,8⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,4⟩ 3))) (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨96,22⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨100,10⟩ 3))))
private theorem c_3 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-1032192) (-212992) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨96,14⟩ 3) (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨96,10⟩ 3) (.leaf ⟨1,91⟩ ⟨134,0⟩ ⟨0,0⟩ 7)))
private theorem c_4 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-999424) (-221184) (16384) (8192) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨126,10⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨124,16⟩ 5)) (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨126,8⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,30⟩ 4)) (.leaf ⟨1,92⟩ ⟨128,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨-17,48⟩ ⟨80,28⟩ ⟨0,0⟩ 4)))
private theorem c_5 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-999424) (-204800) (16384) (8192) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-999424) (-212992) (16384) (16384) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX3 t_3 t_6
private theorem c_7 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-1015808) (-212992) (32768) (16384) t_7 = true := combine_splitX3 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitY3 t_2 t_7
private theorem c_8 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitX2 (.leaf ⟨64,0⟩ ⟨3,-64⟩ ⟨0,0⟩ 4) (.leaf ⟨-12,101⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_9 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-950272) (-229376) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-983040) (-229376) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨94,22⟩ 4)) (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨98,10⟩ 3) (.splitY2 .skip (.splitX2 (.leaf ⟨-5,89⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,-10⟩ 2) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨94,12⟩ 2)))))))
private theorem c_11 : checkTwoVarTree false (409600) (933888) (16384) (16384) (-1032192) (-180224) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨124,16⟩ 5) (.splitX2 (.leaf ⟨7,102⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-33,51⟩ ⟨70,36⟩ ⟨0,0⟩ 3))) (.leaf ⟨14,123⟩ ⟨156,-6⟩ ⟨0,0⟩ 3)) (.leaf ⟨-9,94⟩ ⟨136,12⟩ ⟨0,0⟩ 5))
private theorem c_12 : checkTwoVarTree false (409600) (933888) (16384) (16384) (-999424) (-188416) (16384) (8192) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨9,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨9,-128⟩ ⟨0,0⟩ 4)) (.leaf ⟨112,0⟩ ⟨11,-144⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,56⟩ ⟨84,-4⟩ ⟨0,0⟩ 4))
private theorem c_13 : checkTwoVarTree false (409600) (933888) (16384) (16384) (-999424) (-172032) (16384) (8192) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree false (409600) (933888) (16384) (16384) (-999424) (-180224) (16384) (16384) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX3 t_11 t_14
private theorem c_15 : checkTwoVarTree false (409600) (933888) (16384) (16384) (-1015808) (-180224) (32768) (16384) t_15 = true := combine_splitX3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-3,89⟩ ⟨126,-2⟩ ⟨0,0⟩ 4)))) (.splitX3 .skip (.splitY3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-5,90⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨112,14⟩ 3)))))) (.splitX2 (.leaf ⟨55,12⟩ ⟨14,-70⟩ ⟨0,0⟩ 3) (.leaf ⟨104,0⟩ ⟨3,-144⟩ ⟨0,0⟩ 3)))
private theorem c_16 : checkTwoVarTree false (409600) (925696) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,22⟩ ⟨32,2⟩ ⟨0,0⟩ 4)) (.leaf ⟨-42,87⟩ ⟨128,40⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,2⟩ ⟨168,16⟩ ⟨1,1⟩ 5)) (.leaf ⟨9,77⟩ ⟨118,-26⟩ ⟨0,0⟩ 7)) (.leaf ⟨96,2⟩ ⟨-3,-144⟩ ⟨0,0⟩ 3))
private theorem c_17 : checkTwoVarTree false (409600) (942080) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY2 t_16 t_17
private theorem c_18 : checkTwoVarTree false (409600) (933888) (16384) (16384) (-1015808) (-147456) (32768) (16384) t_18 = true := combine_splitY2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY3 t_15 t_18
private theorem c_19 : checkTwoVarTree false (409600) (933888) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_15 c_18
private def t_20 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨92,20⟩ 3)) (.splitX3 .skip (.splitY3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨94,14⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨96,4⟩ 3)))) (.leaf ⟨-19,92⟩ ⟨128,20⟩ ⟨0,0⟩ 7))
private theorem c_20 : checkTwoVarTree false (442368) (925696) (16384) (8192) (-1015808) (-180224) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-3,44⟩ ⟨64,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨-10,45⟩ ⟨66,8⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨122,-10⟩ 4)) (.splitY3 (.splitX2 (.leaf ⟨-17,88⟩ ⟨128,10⟩ ⟨0,0⟩ 4) (.leaf ⟨-29,92⟩ ⟨144,20⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-5,88⟩ ⟨128,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨-15,80⟩ ⟨124,8⟩ ⟨0,0⟩ 3))))) (.leaf ⟨144,14⟩ ⟨37,-183⟩ ⟨0,1⟩ 3))
private theorem c_21 : checkTwoVarTree false (442368) (925696) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree false (442368) (925696) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-28⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨94,18⟩ 4)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨102,22⟩ 3) (.splitY3 (.splitX2 (.leaf ⟨-3,78⟩ ⟨128,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨-9,80⟩ ⟨136,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-11,79⟩ ⟨128,4⟩ ⟨0,0⟩ 3) (.leaf ⟨-7,80⟩ ⟨140,0⟩ ⟨0,0⟩ 3))))) (.leaf ⟨-5,33⟩ ⟨56,8⟩ ⟨0,0⟩ 3))
private theorem c_23 : checkTwoVarTree false (442368) (942080) (16384) (8192) (-1015808) (-180224) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-5,47⟩ ⟨80,2⟩ ⟨0,0⟩ 4) (.leaf ⟨-2,16⟩ ⟨29,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨-3,68⟩ ⟨128,18⟩ ⟨0,0⟩ 3))
private theorem c_24 : checkTwoVarTree false (442368) (942080) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree false (442368) (942080) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_22 t_25
private theorem c_26 : checkTwoVarTree false (442368) (933888) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitX2 t_19 t_26
private theorem c_27 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_19 c_26
private def t_28 : TwoVarTree := (.splitX2 (.leaf ⟨4,55⟩ ⟨78,2⟩ ⟨0,0⟩ 4) (.leaf ⟨32,0⟩ ⟨7,-53⟩ ⟨0,0⟩ 3))
private theorem c_28 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-950272) (-163840) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-983040) (-163840) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY3 t_10 t_29
private theorem c_30 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-983040) (-196608) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_10 c_29
private def t_31 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-56⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-56⟩ 3))) (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-36⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-40⟩ 3))))
private theorem c_31 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-1032192) (-245760) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨106,22⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,20⟩ 3)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨110,14⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,20⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,10⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,0⟩ 4)) (.splitY2 (.leaf ⟨-5,68⟩ ⟨128,18⟩ ⟨0,0⟩ 4) .skip)))
private theorem c_32 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-999424) (-245760) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-1015808) (-245760) (32768) (16384) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨110,6⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨110,0⟩ 3))) (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,8⟩ 4)) (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,4⟩ 3)))) (.splitX2 (.splitY2 (.leaf ⟨13,32⟩ ⟨50,-24⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨198,40⟩ ⟨1,1⟩ 5)) (.splitY2 (.leaf ⟨-9,69⟩ ⟨128,12⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_34 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-1015808) (-212992) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY3 t_33 t_34
private theorem c_35 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_35 = true := combine_splitY3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitX2 (.leaf ⟨24,0⟩ ⟨1,-42⟩ ⟨0,0⟩ 3) (.leaf ⟨80,16⟩ ⟨39,-159⟩ ⟨0,0⟩ 3))
private theorem c_36 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-950272) (-229376) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-983040) (-229376) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-2⟩ 5) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨90,32⟩ 6)) (.leaf ⟨-1,32⟩ ⟨52,-6⟩ ⟨0,0⟩ 6)) (.leaf ⟨4,67⟩ ⟨112,-14⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨178,32⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨192,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨1,34⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨-16,69⟩ ⟨144,20⟩ ⟨0,0⟩ 5))
private theorem c_38 : checkTwoVarTree false (409600) (966656) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-9,64⟩ ⟨128,16⟩ ⟨0,0⟩ 4) (.leaf ⟨7,58⟩ ⟨122,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨-8,65⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) .skip)
private theorem c_39 : checkTwoVarTree false (442368) (966656) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitX2 (.leaf ⟨1,61⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨7,47⟩ ⟨120,0⟩ ⟨0,0⟩ 2))
private theorem c_41 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-950272) (-163840) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-983040) (-163840) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY3 t_37 t_42
private theorem c_43 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-983040) (-196608) (65536) (65536) t_43 = true := combine_splitY3 (by decide) c_37 c_42
private def t_44 : TwoVarTree := .splitY2 t_30 t_43
private theorem c_44 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-983040) (-196608) (65536) (65536) t_44 = true := combine_splitY2 (by decide) c_30 c_43
private def t_45 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨122,-28⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-44⟩ 3)) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-44⟩ 7)))
private theorem c_45 : checkTwoVarTree false (491520) (933888) (32768) (16384) (-1032192) (-245760) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨106,20⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨100,24⟩ 3)) (.leafQ3 6)) (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,2⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,-6⟩ 3)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,6⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,-2⟩ 3))))
private theorem c_46 : checkTwoVarTree false (491520) (933888) (32768) (16384) (-999424) (-245760) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree false (491520) (933888) (32768) (16384) (-1015808) (-245760) (32768) (16384) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,0⟩ 3))) (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨96,18⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨96,16⟩ 3)))) (.splitX2 (.splitY2 (.leaf ⟨-11,88⟩ ⟨128,8⟩ ⟨0,0⟩ 4) (.leaf ⟨3,68⟩ ⟨120,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨-4,69⟩ ⟨128,8⟩ ⟨0,0⟩ 5)))
private theorem c_48 : checkTwoVarTree false (491520) (933888) (32768) (16384) (-1015808) (-212992) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY3 t_47 t_48
private theorem c_49 : checkTwoVarTree false (491520) (933888) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_49 = true := combine_splitY3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX2 (.leaf ⟨7,86⟩ ⟨138,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,73⟩ ⟨136,20⟩ ⟨0,0⟩ 3))
private theorem c_50 : checkTwoVarTree false (491520) (933888) (32768) (16384) (-950272) (-229376) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX3 t_49 t_50
private theorem c_51 : checkTwoVarTree false (491520) (933888) (32768) (16384) (-983040) (-229376) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨5,94⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,94⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨-4,81⟩ ⟨128,8⟩ ⟨0,0⟩ 3))
private theorem c_52 : checkTwoVarTree false (475136) (925696) (16384) (8192) (-1015808) (-180224) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,-4⟩ 3) (.leaf ⟨3,79⟩ ⟨128,-8⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,-16⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,-14⟩ 4)) (.leaf ⟨5,87⟩ ⟨150,-2⟩ ⟨0,0⟩ 5))) (.leaf ⟨96,-16⟩ ⟨-23,-162⟩ ⟨0,0⟩ 3))
private theorem c_53 : checkTwoVarTree false (475136) (925696) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY3 t_52 t_53
private theorem c_54 : checkTwoVarTree false (475136) (925696) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_54 = true := combine_splitY3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY3 (.leaf ⟨1,67⟩ ⟨126,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-15,67⟩ ⟨128,8⟩ ⟨0,0⟩ 6))
private theorem c_55 : checkTwoVarTree false (475136) (942080) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree false (475136) (933888) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨13,66⟩ ⟨128,-10⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,69⟩ ⟨128,14⟩ ⟨0,0⟩ 3)) (.leaf ⟨-3,67⟩ ⟨128,8⟩ ⟨0,0⟩ 5)) .skip)
private theorem c_57 : checkTwoVarTree false (507904) (933888) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree false (491520) (933888) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX2 (.leaf ⟨48,0⟩ ⟨10,-91⟩ ⟨0,0⟩ 3) (.leaf ⟨9,51⟩ ⟨118,0⟩ ⟨0,0⟩ 2))
private theorem c_59 : checkTwoVarTree false (491520) (933888) (32768) (16384) (-950272) (-163840) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree false (491520) (933888) (32768) (16384) (-983040) (-163840) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY3 t_51 t_60
private theorem c_61 : checkTwoVarTree false (491520) (933888) (32768) (16384) (-983040) (-196608) (65536) (65536) t_61 = true := combine_splitY3 (by decide) c_51 c_60
private def t_62 : TwoVarTree := .skip
private theorem c_62 : checkTwoVarTree false (491520) (966656) (32768) (16384) (-983040) (-196608) (65536) (65536) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree false (491520) (950272) (32768) (32768) (-983040) (-196608) (65536) (65536) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX2 t_44 t_63
private theorem c_64 : checkTwoVarTree false (458752) (950272) (65536) (32768) (-983040) (-196608) (65536) (65536) t_64 = true := combine_splitX2 (by decide) c_44 c_63
private def t_65 : TwoVarTree := .skip
private theorem c_65 : checkTwoVarTree false (458752) (1015808) (65536) (32768) (-983040) (-196608) (65536) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-983040) (-196608) (65536) (65536) t_66 = true := combine_splitY2 (by decide) c_64 c_65

def s2_tree_105 : TwoVarTree := t_66
theorem s2_cert_105 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-983040) (-196608) (65536) (65536) s2_tree_105 = true := c_66

end DualSmale
