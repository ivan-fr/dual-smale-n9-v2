import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨148,0⟩ ⟨1,0⟩ 4) (.leaf ⟨1,2⟩ ⟨140,16⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨148,16⟩ ⟨1,0⟩ 3)))) (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨168,34⟩ ⟨1,0⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,5⟩ ⟨118,-2⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨148,-20⟩ ⟨1,-1⟩ 3)))))
private theorem c_0 : checkTwoVarTree true (409600) (933888) (16384) (16384) (-1015808) (294912) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨160,16⟩ ⟨1,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨168,0⟩ ⟨1,0⟩ 6)) (.splitY3 (.leaf ⟨0,2⟩ ⟨172,42⟩ ⟨1,0⟩ 3) (.leaf ⟨2,2⟩ ⟨218,2⟩ ⟨1,0⟩ 3)))
private theorem c_1 : checkTwoVarTree true (442368) (933888) (16384) (16384) (-1015808) (294912) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-1015808) (294912) (32768) (32768) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨4,27⟩ ⟨218,36⟩ ⟨1,1⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨162,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,2⟩ ⟨172,-2⟩ ⟨1,-1⟩ 5))) (.splitY2 (.splitY3 (.leaf ⟨-7,42⟩ ⟨128,16⟩ ⟨0,0⟩ 7) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨148,-8⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨164,32⟩ ⟨1,-1⟩ 3))) (.leaf ⟨1,2⟩ ⟨218,42⟩ ⟨1,0⟩ 3)))
private theorem c_3 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-950272) (294912) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-983040) (294912) (65536) (32768) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨124,0⟩ ⟨1,-1⟩ 5)) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨140,-12⟩ ⟨1,-1⟩ 3))) .skip) (.leaf ⟨2,4⟩ ⟨216,-14⟩ ⟨1,0⟩ 3)))
private theorem c_5 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-1015808) (360448) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,7⟩ ⟨128,-8⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,2⟩ ⟨140,-16⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,4⟩ ⟨164,16⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨2,7⟩ ⟨144,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,2⟩ ⟨126,0⟩ ⟨1,-1⟩ 4)) (.splitX2 (.leaf ⟨3,40⟩ ⟨124,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨154,16⟩ ⟨1,-1⟩ 3))))
private theorem c_6 : checkTwoVarTree true (409600) (925696) (16384) (8192) (-950272) (360448) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨148,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨182,40⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨148,-10⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,1⟩ ⟨166,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,4⟩ ⟨164,44⟩ ⟨1,-1⟩ 3)))
private theorem c_7 : checkTwoVarTree true (409600) (942080) (16384) (8192) (-950272) (360448) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (409600) (933888) (16384) (16384) (-950272) (360448) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨134,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,1⟩ ⟨134,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨160,32⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨140,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨158,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,4⟩ ⟨164,32⟩ ⟨1,-1⟩ 3))) (.leaf ⟨5,8⟩ ⟨218,-4⟩ ⟨1,0⟩ 3))
private theorem c_9 : checkTwoVarTree true (442368) (933888) (16384) (16384) (-950272) (360448) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-950272) (360448) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX3 t_5 t_10
private theorem c_11 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-983040) (360448) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitY3 t_4 t_11
private theorem c_12 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-983040) (327680) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_4 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,4⟩ ⟨192,44⟩ ⟨1,0⟩ 3) (.leaf ⟨0,4⟩ ⟨204,16⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨218,58⟩ ⟨1,0⟩ 2)))
private theorem c_13 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-983040) (294912) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨140,16⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,1⟩ ⟨198,32⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨176,16⟩ ⟨1,-1⟩ 3) .skip)) (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨218,64⟩ ⟨1,0⟩ 3) (.leaf ⟨0,2⟩ ⟨182,72⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)))
private theorem c_14 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-983040) (360448) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-983040) (327680) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (425984) (950272) (32768) (32768) (-983040) (327680) (65536) (65536) t_16 = true := combine_splitY2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,4⟩ ⟨178,36⟩ ⟨1,0⟩ 4) (.leaf ⟨1,25⟩ ⟨112,4⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨202,64⟩ ⟨1,0⟩ 3) .skip)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨218,88⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨166,0⟩ ⟨1,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨212,20⟩ ⟨1,-1⟩ 4)) (.leaf ⟨5,26⟩ ⟨138,-2⟩ ⟨0,0⟩ 5)))
private theorem c_17 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-983040) (294912) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,4⟩ ⟨180,44⟩ ⟨1,0⟩ 3) (.leaf ⟨0,2⟩ ⟨170,14⟩ ⟨1,-1⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨1,-1⟩ 4) .skip)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 7) (.leaf ⟨0,0⟩ ⟨200,32⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)))
private theorem c_18 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-983040) (360448) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-983040) (327680) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .skip
private theorem c_20 : checkTwoVarTree true (491520) (966656) (32768) (16384) (-983040) (327680) (65536) (65536) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (491520) (950272) (32768) (32768) (-983040) (327680) (65536) (65536) t_21 = true := combine_splitY2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitX2 t_16 t_21
private theorem c_22 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-983040) (327680) (65536) (65536) t_22 = true := combine_splitX2 (by decide) c_16 c_21
private def t_23 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨218,90⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,90⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,90⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)))
private theorem c_23 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-851968) (327680) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.leaf ⟨2,7⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_24 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-851968) (327680) (65536) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (425984) (950272) (32768) (32768) (-851968) (327680) (65536) (65536) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,13⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨214,90⟩ ⟨1,-1⟩ 3) (.leaf ⟨5,13⟩ ⟨140,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))) .skip)
private theorem c_26 : checkTwoVarTree true (491520) (950272) (32768) (32768) (-851968) (327680) (65536) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-851968) (327680) (65536) (65536) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX3 t_22 t_27
private theorem c_28 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-917504) (327680) (131072) (65536) t_28 = true := combine_splitX3 (by decide) c_22 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-1015808) (425984) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨2,7⟩ ⟨168,-16⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨150,0⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨1,3⟩ ⟨146,-8⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨168,0⟩ ⟨1,-2⟩ 3)))) (.splitX3 .skip (.leaf ⟨2,4⟩ ⟨174,-16⟩ ⟨1,-1⟩ 6))) (.leaf ⟨2,5⟩ ⟨188,8⟩ ⟨1,0⟩ 4))
private theorem c_30 : checkTwoVarTree true (409600) (933888) (16384) (16384) (-950272) (425984) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.leaf ⟨5,7⟩ ⟨192,-28⟩ ⟨1,0⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 7) (.leaf ⟨0,1⟩ ⟨176,4⟩ ⟨1,-1⟩ 3)))
private theorem c_31 : checkTwoVarTree true (442368) (933888) (16384) (16384) (-950272) (425984) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-950272) (425984) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX3 t_29 t_32
private theorem c_33 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-983040) (425984) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_29 c_32
private def t_34 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨106,4⟩ ⟨1,-1⟩ 7) .skip) (.leaf ⟨2,7⟩ ⟨180,-16⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨146,4⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨210,20⟩ ⟨1,-1⟩ 3))))
private theorem c_34 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-983040) (491520) (65536) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-983040) (458752) (65536) (65536) t_35 = true := combine_splitY3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨216,28⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨218,-6⟩ ⟨1,-2⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨2,0⟩ ⟨148,-90⟩ ⟨0,-1⟩ 6) (.splitY2 (.leaf ⟨0,1⟩ ⟨218,54⟩ ⟨1,-1⟩ 2) .skip))))
private theorem c_36 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-983040) (458752) (65536) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (425984) (950272) (32768) (32768) (-983040) (458752) (65536) (65536) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,4⟩ ⟨176,64⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨3,4⟩ ⟨218,-8⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨218,10⟩ ⟨1,-2⟩ 4)))) .skip)
private theorem c_38 : checkTwoVarTree true (491520) (950272) (32768) (32768) (-983040) (458752) (65536) (65536) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-983040) (458752) (65536) (65536) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,6⟩ ⟨154,58⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨184,32⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 2)))
private theorem c_40 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-851968) (425984) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,6⟩ ⟨170,12⟩ ⟨1,0⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨142,14⟩ ⟨1,-2⟩ 6) (.leaf ⟨1,7⟩ ⟨186,10⟩ ⟨1,0⟩ 3))) (.leaf ⟨1,6⟩ ⟨154,26⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨1,7⟩ ⟨192,54⟩ ⟨1,0⟩ 4) (.leaf ⟨1,2⟩ ⟨154,50⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨204,16⟩ ⟨0,-1⟩ 4)))
private theorem c_41 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-851968) (491520) (65536) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-851968) (458752) (65536) (65536) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨192,-36⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨154,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨3,4⟩ ⟨218,-12⟩ ⟨1,0⟩ 4) (.leaf ⟨2,3⟩ ⟨218,-6⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4)))
private theorem c_43 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-851968) (458752) (65536) (65536) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (425984) (950272) (32768) (32768) (-851968) (458752) (65536) (65536) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨218,90⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,90⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,2⟩ ⟨194,90⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨212,90⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5))) .skip)
private theorem c_45 : checkTwoVarTree true (491520) (950272) (32768) (32768) (-851968) (458752) (65536) (65536) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-851968) (458752) (65536) (65536) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX3 t_39 t_46
private theorem c_47 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-917504) (458752) (131072) (65536) t_47 = true := combine_splitX3 (by decide) c_39 c_46
private def t_48 : TwoVarTree := .splitY3 t_28 t_47
private theorem c_48 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-917504) (393216) (131072) (131072) t_48 = true := combine_splitY3 (by decide) c_28 c_47
private def t_49 : TwoVarTree := .skip
private theorem c_49 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (-917504) (393216) (131072) (131072) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (458752) (983040) (65536) (65536) (-917504) (393216) (131072) (131072) t_50 = true := combine_splitY2 (by decide) c_48 c_49

def s3_tree_218 : TwoVarTree := t_50
theorem s3_cert_218 : checkTwoVarTree true (458752) (983040) (65536) (65536) (-917504) (393216) (131072) (131072) s3_tree_218 = true := c_50

end DualSmale
