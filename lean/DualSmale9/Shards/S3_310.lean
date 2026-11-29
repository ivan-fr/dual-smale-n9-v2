import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨34,33⟩ ⟨120,18⟩ ⟨0,0⟩ 2) (.leaf ⟨25,17⟩ ⟨90,-4⟩ ⟨0,0⟩ 2)) (.leaf ⟨27,17⟩ ⟨64,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨128,0⟩ ⟨68,-57⟩ ⟨0,0⟩ 1))) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨25,19⟩ ⟨120,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨128,0⟩ ⟨93,-88⟩ ⟨0,0⟩ 1)))) .skip) .skip)
private theorem c_0 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-262144) (655360) (262144) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,2⟩ ⟨36,-1⟩ ⟨0,0⟩ 5) (.leaf ⟨9,8⟩ ⟨160,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,2⟩ ⟨35,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨83,-98⟩ ⟨0,0⟩ 5))
private theorem c_1 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-458752) (819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨3,11⟩ ⟨90,16⟩ ⟨0,0⟩ 3) (.leaf ⟨6,7⟩ ⟨116,-24⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨5,8⟩ ⟨82,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨6,7⟩ ⟨138,-32⟩ ⟨0,0⟩ 4)) .skip))
private theorem c_2 : checkTwoVarTree true (802816) (540672) (16384) (16384) (-491520) (884736) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,11⟩ ⟨208,-48⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨1,10⟩ ⟨128,12⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨7,13⟩ ⟨212,8⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,5⟩ ⟨72,4⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨32,0⟩ ⟨0,0⟩ 3))))
private theorem c_3 : checkTwoVarTree true (835584) (540672) (16384) (16384) (-491520) (884736) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-491520) (884736) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,7⟩ ⟨106,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨6,7⟩ ⟨124,-32⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨6,11⟩ ⟨130,32⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨5,8⟩ ⟨120,-32⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,4⟩ ⟨57,-9⟩ ⟨0,0⟩ 3)))) (.leaf ⟨7,13⟩ ⟨204,16⟩ ⟨0,0⟩ 4))
private theorem c_5 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-425984) (884736) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-458752) (884736) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY3 t_1 t_6
private theorem c_7 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-458752) (851968) (65536) (65536) t_7 = true := combine_splitY3 (by decide) c_1 c_6
private def t_8 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨6,11⟩ ⟨134,48⟩ ⟨0,0⟩ 3) (.leaf ⟨3,2⟩ ⟨33,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,2⟩ ⟨20,0⟩ ⟨0,0⟩ 2))
private theorem c_8 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-458752) (819200) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨178,6⟩ ⟨0,-1⟩ 3) (.leaf ⟨5,8⟩ ⟨118,-22⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,8⟩ ⟨128,2⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨32,-8⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨3,11⟩ ⟨152,24⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨4,9⟩ ⟨160,-34⟩ ⟨0,0⟩ 2))))) (.splitY2 (.leaf ⟨0,1⟩ ⟨34,1⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨65,3⟩ ⟨0,0⟩ 3)))
private theorem c_9 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-491520) (884736) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,9⟩ ⟨136,40⟩ ⟨0,0⟩ 2) (.leaf ⟨5,8⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨4,9⟩ ⟨200,16⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,11⟩ ⟨186,30⟩ ⟨0,0⟩ 2))
private theorem c_10 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-425984) (884736) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-458752) (884736) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY3 t_8 t_11
private theorem c_12 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-458752) (851968) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .splitY2 t_7 t_12
private theorem c_13 : checkTwoVarTree true (819200) (557056) (32768) (32768) (-458752) (851968) (65536) (65536) t_13 = true := combine_splitY2 (by decide) c_7 c_12
private def t_14 : TwoVarTree := (.splitY3 (.leaf ⟨13,8⟩ ⟨80,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨3,3⟩ ⟨212,-28⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,5⟩ ⟨160,20⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_14 : checkTwoVarTree true (884736) (540672) (32768) (16384) (-458752) (851968) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨7,6⟩ ⟨204,-24⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨13,8⟩ ⟨160,0⟩ ⟨0,0⟩ 3)))
private theorem c_15 : checkTwoVarTree true (884736) (573440) (32768) (16384) (-458752) (851968) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (884736) (557056) (32768) (32768) (-458752) (851968) (65536) (65536) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX2 t_13 t_16
private theorem c_17 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-458752) (851968) (65536) (65536) t_17 = true := combine_splitX2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitY3 (.leaf ⟨45,28⟩ ⟨144,-12⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨6,11⟩ ⟨132,32⟩ ⟨0,0⟩ 7) (.leaf ⟨3,2⟩ ⟨35,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨3,2⟩ ⟨27,0⟩ ⟨0,0⟩ 2) (.leaf ⟨3,2⟩ ⟨19,0⟩ ⟨0,0⟩ 1))))
private theorem c_18 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-327680) (851968) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.leaf ⟨25,19⟩ ⟨100,2⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨6,11⟩ ⟨136,52⟩ ⟨0,0⟩ 3) (.leaf ⟨3,2⟩ ⟨34,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨6,5⟩ ⟨52,1⟩ ⟨0,0⟩ 2) (.leaf ⟨3,2⟩ ⟨20,0⟩ ⟨0,0⟩ 1))))
private theorem c_19 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-327680) (851968) (65536) (65536) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (819200) (557056) (32768) (32768) (-327680) (851968) (65536) (65536) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY2 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_21 : checkTwoVarTree true (884736) (557056) (32768) (32768) (-327680) (851968) (65536) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-327680) (851968) (65536) (65536) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX3 t_17 t_22
private theorem c_23 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-393216) (851968) (131072) (65536) t_23 = true := combine_splitX3 (by decide) c_17 c_22
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,10⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.leaf ⟨0,5⟩ ⟨64,0⟩ ⟨0,0⟩ 5) .skip)))) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨4,9⟩ ⟨176,-72⟩ ⟨0,0⟩ 5) (.leaf ⟨0,2⟩ ⟨69,2⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨4,9⟩ ⟨160,-60⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨4,9⟩ ⟨192,-48⟩ ⟨0,0⟩ 2))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨35,2⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨0,2⟩ ⟨71,6⟩ ⟨0,0⟩ 3)))) .skip))
private theorem c_24 : checkTwoVarTree true (819200) (557056) (32768) (32768) (-458752) (983040) (65536) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,6⟩ ⟨128,-72⟩ ⟨0,0⟩ 2) (.leaf ⟨3,5⟩ ⟨200,-76⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨7,10⟩ ⟨212,-60⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_25 : checkTwoVarTree true (884736) (540672) (32768) (16384) (-458752) (983040) (65536) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,2⟩ ⟨200,-74⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨5,4⟩ ⟨212,-52⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_26 : checkTwoVarTree true (884736) (573440) (32768) (16384) (-458752) (983040) (65536) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (884736) (557056) (32768) (32768) (-458752) (983040) (65536) (65536) t_27 = true := combine_splitY2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX2 t_24 t_27
private theorem c_28 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-458752) (983040) (65536) (65536) t_28 = true := combine_splitX2 (by decide) c_24 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨3,4⟩ ⟨58,-16⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨5,8⟩ ⟨132,-48⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,8⟩ ⟨104,-16⟩ ⟨0,0⟩ 3)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,5⟩ ⟨198,0⟩ ⟨0,-2⟩ 2)))) (.splitY3 (.leaf ⟨6,9⟩ ⟨212,-22⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,11⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨35,0⟩ ⟨0,0⟩ 2))))))
private theorem c_29 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-360448) (950272) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,4⟩ ⟨68,-8⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨3,4⟩ ⟨80,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨5,9⟩ ⟨176,-44⟩ ⟨0,0⟩ 2))))) (.splitY2 (.splitY3 (.leaf ⟨3,2⟩ ⟨40,-6⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,9⟩ ⟨176,-72⟩ ⟨0,0⟩ 6) (.leaf ⟨0,1⟩ ⟨65,3⟩ ⟨0,0⟩ 3))) (.leaf ⟨3,5⟩ ⟨148,-22⟩ ⟨0,0⟩ 4)))
private theorem c_30 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-294912) (950272) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-327680) (950272) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨148,-72⟩ ⟨0,0⟩ 2))) .skip))))
private theorem c_32 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-327680) (1015808) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-327680) (983040) (65536) (65536) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,9⟩ ⟨128,0⟩ ⟨0,0⟩ 8) .skip) (.splitY3 (.leaf ⟨4,9⟩ ⟨212,-4⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,7⟩ ⟨134,14⟩ ⟨0,0⟩ 3))))) (.splitY2 (.splitY3 (.leaf ⟨7,13⟩ ⟨192,8⟩ ⟨0,0⟩ 2) (.leaf ⟨3,6⟩ ⟨190,-84⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,1⟩ ⟨65,0⟩ ⟨0,0⟩ 3)))
private theorem c_34 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-360448) (950272) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,3⟩ ⟨44,4⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨5,10⟩ ⟨200,-58⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,9⟩ ⟨204,-36⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨6,9⟩ ⟨140,24⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,7⟩ ⟨144,32⟩ ⟨0,0⟩ 4) (.leaf ⟨2,5⟩ ⟨112,10⟩ ⟨0,0⟩ 3)))) (.leaf ⟨6,9⟩ ⟨214,2⟩ ⟨0,0⟩ 7))
private theorem c_35 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-294912) (950272) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-327680) (950272) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨79,1⟩ ⟨0,0⟩ 8))) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨3,7⟩ ⟨186,-84⟩ ⟨0,0⟩ 5) (.leaf ⟨3,7⟩ ⟨190,-66⟩ ⟨0,0⟩ 4)) .skip) (.leaf ⟨4,7⟩ ⟨188,-58⟩ ⟨0,0⟩ 7))))
private theorem c_37 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-327680) (1015808) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-327680) (983040) (65536) (65536) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_33 t_38
private theorem c_39 : checkTwoVarTree true (819200) (557056) (32768) (32768) (-327680) (983040) (65536) (65536) t_39 = true := combine_splitY2 (by decide) c_33 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨3,5⟩ ⟨208,-20⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,9⟩ ⟨192,28⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))
private theorem c_40 : checkTwoVarTree true (884736) (540672) (32768) (16384) (-327680) (950272) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨200,-84⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨1,1⟩ ⟨136,-84⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,5⟩ ⟨200,36⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨204,-84⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨3,3⟩ ⟨204,-76⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨200,16⟩ ⟨0,0⟩ 2)))
private theorem c_41 : checkTwoVarTree true (884736) (540672) (32768) (16384) (-327680) (1015808) (65536) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (884736) (540672) (32768) (16384) (-327680) (983040) (65536) (65536) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨7,6⟩ ⟨212,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,6⟩ ⟨176,32⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨212,-52⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨3,2⟩ ⟨200,-40⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_43 : checkTwoVarTree true (884736) (573440) (32768) (16384) (-327680) (983040) (65536) (65536) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (884736) (557056) (32768) (32768) (-327680) (983040) (65536) (65536) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_39 t_44
private theorem c_45 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-327680) (983040) (65536) (65536) t_45 = true := combine_splitX2 (by decide) c_39 c_44
private def t_46 : TwoVarTree := .splitX3 t_28 t_45
private theorem c_46 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-393216) (983040) (131072) (65536) t_46 = true := combine_splitX3 (by decide) c_28 c_45
private def t_47 : TwoVarTree := .splitY3 t_23 t_46
private theorem c_47 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-393216) (917504) (131072) (131072) t_47 = true := combine_splitY3 (by decide) c_23 c_46
private def t_48 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨12,9⟩ ⟨152,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨4,3⟩ ⟨48,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨12,9⟩ ⟨88,0⟩ ⟨0,0⟩ 2))
private theorem c_48 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-458752) (819200) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,9⟩ ⟨184,16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨3,9⟩ ⟨184,-16⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,9⟩ ⟨184,0⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨3,5⟩ ⟨126,12⟩ ⟨0,0⟩ 2) (.leaf ⟨3,6⟩ ⟨144,-26⟩ ⟨0,0⟩ 6))) (.leaf ⟨3,5⟩ ⟨150,2⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨3,7⟩ ⟨104,16⟩ ⟨0,0⟩ 4) (.leaf ⟨3,3⟩ ⟨80,16⟩ ⟨0,0⟩ 2)))
private theorem c_49 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-458752) (884736) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-458752) (851968) (65536) (65536) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨12,9⟩ ⟨144,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨84,5⟩ ⟨0,0⟩ 4) (.leaf ⟨1,3⟩ ⟨96,18⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨3,3⟩ ⟨108,20⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_51 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-458752) (851968) (65536) (65536) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (819200) (622592) (32768) (32768) (-458752) (851968) (65536) (65536) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨7,6⟩ ⟨176,32⟩ ⟨0,0⟩ 4) (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_53 : checkTwoVarTree true (884736) (622592) (32768) (32768) (-458752) (851968) (65536) (65536) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-458752) (851968) (65536) (65536) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨25,18⟩ ⟨112,-4⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨12,9⟩ ⟨152,-14⟩ ⟨0,0⟩ 2) (.leaf ⟨4,3⟩ ⟨48,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨4,3⟩ ⟨32,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨25,20⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨12,9⟩ ⟨144,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_55 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-327680) (851968) (65536) (65536) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-393216) (851968) (131072) (65536) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨3,6⟩ ⟨136,-44⟩ ⟨0,0⟩ 4)) .skip)) (.leaf ⟨0,1⟩ ⟨63,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,7⟩ ⟨164,16⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,6⟩ ⟨140,-32⟩ ⟨0,0⟩ 4)) .skip) (.leaf ⟨3,6⟩ ⟨136,-40⟩ ⟨0,0⟩ 5)) (.leaf ⟨3,7⟩ ⟨218,2⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_57 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-458752) (983040) (65536) (65536) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨78,-8⟩ ⟨0,0⟩ 6) (.leaf ⟨3,3⟩ ⟨148,-18⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨2,7⟩ ⟨188,8⟩ ⟨0,0⟩ 4) (.leaf ⟨3,3⟩ ⟨148,0⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_58 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-458752) (983040) (65536) (65536) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (819200) (622592) (32768) (32768) (-458752) (983040) (65536) (65536) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip)) .skip) .skip)
private theorem c_60 : checkTwoVarTree true (884736) (622592) (32768) (32768) (-458752) (983040) (65536) (65536) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-458752) (983040) (65536) (65536) t_61 = true := combine_splitX2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,5⟩ ⟨112,16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨3,6⟩ ⟨136,-48⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,2⟩ ⟨40,-12⟩ ⟨0,0⟩ 5))) (.leaf ⟨3,7⟩ ⟨154,-18⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,5⟩ ⟨154,4⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨3,7⟩ ⟨160,10⟩ ⟨0,0⟩ 3) (.leaf ⟨3,7⟩ ⟨140,20⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,3⟩ ⟨96,16⟩ ⟨0,0⟩ 2)))
private theorem c_62 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-327680) (950272) (65536) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX3 (.splitX2 .skip (.leaf ⟨3,8⟩ ⟨210,-26⟩ ⟨0,0⟩ 6)) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨3,7⟩ ⟨130,-32⟩ ⟨0,0⟩ 8)) .skip) (.splitY3 (.leaf ⟨2,7⟩ ⟨144,-8⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.leaf ⟨0,1⟩ ⟨65,3⟩ ⟨0,0⟩ 3) (.leaf ⟨3,5⟩ ⟨148,-10⟩ ⟨0,0⟩ 2))))
private theorem c_63 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-327680) (1015808) (65536) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-327680) (983040) (65536) (65536) t_64 = true := combine_splitY3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨2,7⟩ ⟨192,32⟩ ⟨0,0⟩ 6) (.leaf ⟨3,3⟩ ⟨128,16⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨3,5⟩ ⟨112,18⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_65 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-327680) (950272) (65536) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,7⟩ ⟨154,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨1,7⟩ ⟨200,22⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,3⟩ ⟨148,-26⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨2,7⟩ ⟨162,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨1,4⟩ ⟨196,34⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,3⟩ ⟨148,-4⟩ ⟨0,0⟩ 2)))
private theorem c_66 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-327680) (1015808) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-327680) (983040) (65536) (65536) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY2 t_64 t_67
private theorem c_68 : checkTwoVarTree true (819200) (622592) (32768) (32768) (-327680) (983040) (65536) (65536) t_68 = true := combine_splitY2 (by decide) c_64 c_67
private def t_69 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨7,6⟩ ⟨176,32⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨7,6⟩ ⟨212,-56⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) .skip))) .skip)
private theorem c_69 : checkTwoVarTree true (884736) (622592) (32768) (32768) (-327680) (983040) (65536) (65536) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-327680) (983040) (65536) (65536) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitX3 t_61 t_70
private theorem c_71 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-393216) (983040) (131072) (65536) t_71 = true := combine_splitX3 (by decide) c_61 c_70
private def t_72 : TwoVarTree := .splitY3 t_56 t_71
private theorem c_72 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-393216) (917504) (131072) (131072) t_72 = true := combine_splitY3 (by decide) c_56 c_71
private def t_73 : TwoVarTree := .splitY2 t_47 t_72
private theorem c_73 : checkTwoVarTree true (851968) (589824) (65536) (65536) (-393216) (917504) (131072) (131072) t_73 = true := combine_splitY2 (by decide) c_47 c_72
private def t_74 : TwoVarTree := .skip
private theorem c_74 : checkTwoVarTree true (983040) (589824) (65536) (65536) (-393216) (917504) (131072) (131072) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-393216) (917504) (131072) (131072) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨75,54⟩ ⟨110,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨25,18⟩ ⟨122,0⟩ ⟨0,0⟩ 3) (.leaf ⟨25,18⟩ ⟨88,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨112,0⟩ ⟨136,-101⟩ ⟨0,0⟩ 1) (.leaf ⟨25,19⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨27,17⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_76 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-196608) (851968) (65536) (65536) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨88,-16⟩ ⟨119,-122⟩ ⟨0,0⟩ 2) (.leaf ⟨45,33⟩ ⟨124,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨27,17⟩ ⟨64,0⟩ ⟨0,0⟩ 1))
private theorem c_77 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-65536) (851968) (65536) (65536) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-131072) (851968) (131072) (65536) t_78 = true := combine_splitX3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,2⟩ ⟨34,-4⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨3,4⟩ ⟨68,-20⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨7,8⟩ ⟨200,-32⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨3,2⟩ ⟨32,-4⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,9⟩ ⟨176,-32⟩ ⟨0,0⟩ 5) (.leaf ⟨6,9⟩ ⟨176,2⟩ ⟨0,0⟩ 3)))) (.leaf ⟨7,13⟩ ⟨156,32⟩ ⟨0,0⟩ 7))
private theorem c_79 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-229376) (950272) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨6,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨6,13⟩ ⟨122,34⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,2⟩ ⟨34,0⟩ ⟨0,0⟩ 2))
private theorem c_80 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-163840) (950272) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-196608) (950272) (65536) (32768) t_81 = true := combine_splitX3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨35,2⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨31,1⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨3,5⟩ ⟨120,-52⟩ ⟨0,0⟩ 2) (.leaf ⟨4,5⟩ ⟨212,-50⟩ ⟨0,0⟩ 2))) .skip))) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,10⟩ ⟨212,-28⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.splitX3 (.leaf ⟨6,7⟩ ⟨212,-34⟩ ⟨0,0⟩ 3) (.leaf ⟨7,9⟩ ⟨214,-4⟩ ⟨0,0⟩ 2)) .skip))))
private theorem c_82 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-196608) (1015808) (65536) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-196608) (983040) (65536) (65536) t_83 = true := combine_splitY3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,5⟩ ⟨84,4⟩ ⟨0,0⟩ 4) (.leaf ⟨6,9⟩ ⟨152,12⟩ ⟨0,0⟩ 2)) (.leaf ⟨6,5⟩ ⟨128,16⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨6,13⟩ ⟨128,48⟩ ⟨0,0⟩ 4) (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 2)))
private theorem c_84 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-196608) (950272) (65536) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨3,7⟩ ⟨128,-32⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨3,7⟩ ⟨148,-16⟩ ⟨0,0⟩ 2))) .skip)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨34,1⟩ ⟨0,0⟩ 7) (.leaf ⟨4,5⟩ ⟨212,-42⟩ ⟨0,0⟩ 3)) .skip) (.leaf ⟨2,4⟩ ⟨102,-13⟩ ⟨0,0⟩ 7)))
private theorem c_85 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-229376) (1015808) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨4,7⟩ ⟨144,-24⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨5,9⟩ ⟨184,2⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨4,7⟩ ⟨140,-16⟩ ⟨0,0⟩ 8) (.leaf ⟨4,7⟩ ⟨184,6⟩ ⟨0,0⟩ 4)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨7,9⟩ ⟨216,-6⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨6,5⟩ ⟨200,8⟩ ⟨0,0⟩ 2) (.leaf ⟨5,9⟩ ⟨204,-26⟩ ⟨0,0⟩ 3))))
private theorem c_86 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-163840) (1015808) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-196608) (1015808) (65536) (32768) t_87 = true := combine_splitX3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitY3 t_84 t_87
private theorem c_88 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-196608) (983040) (65536) (65536) t_88 = true := combine_splitY3 (by decide) c_84 c_87
private def t_89 : TwoVarTree := .splitY2 t_83 t_88
private theorem c_89 : checkTwoVarTree true (819200) (557056) (32768) (32768) (-196608) (983040) (65536) (65536) t_89 = true := combine_splitY2 (by decide) c_83 c_88
private def t_90 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨13,8⟩ ⟨152,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨13,8⟩ ⟨88,0⟩ ⟨0,0⟩ 3))
private theorem c_90 : checkTwoVarTree true (884736) (540672) (32768) (16384) (-196608) (950272) (65536) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨200,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨1,3⟩ ⟨200,-72⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨200,-68⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,5⟩ ⟨188,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨212,-84⟩ ⟨0,-2⟩ 4)) (.leaf ⟨7,5⟩ ⟨216,-58⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,5⟩ ⟨168,24⟩ ⟨0,0⟩ 2)))
private theorem c_91 : checkTwoVarTree true (884736) (540672) (32768) (16384) (-196608) (1015808) (65536) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (884736) (540672) (32768) (16384) (-196608) (983040) (65536) (65536) t_92 = true := combine_splitY3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨7,6⟩ ⟨214,-38⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,6⟩ ⟨192,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_93 : checkTwoVarTree true (884736) (573440) (32768) (16384) (-196608) (983040) (65536) (65536) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (884736) (557056) (32768) (32768) (-196608) (983040) (65536) (65536) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX2 t_89 t_94
private theorem c_95 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-196608) (983040) (65536) (65536) t_95 = true := combine_splitX2 (by decide) c_89 c_94
private def t_96 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,2⟩ ⟨28,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨3,2⟩ ⟨35,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,2⟩ ⟨24,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨6,4⟩ ⟨51,0⟩ ⟨0,0⟩ 3) (.leaf ⟨3,2⟩ ⟨25,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨6,4⟩ ⟨39,0⟩ ⟨0,0⟩ 2)))
private theorem c_96 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-65536) (950272) (65536) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨106,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨6,9⟩ ⟨170,10⟩ ⟨0,0⟩ 2))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨7,9⟩ ⟨188,4⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨7,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨64,-2⟩ ⟨0,-1⟩ 3))))))
private theorem c_97 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-98304) (1015808) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨6,9⟩ ⟨136,12⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨6,9⟩ ⟨140,32⟩ ⟨0,0⟩ 2))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨7,9⟩ ⟨140,28⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨7,9⟩ ⟨128,32⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨218,-38⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))))
private theorem c_98 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-32768) (1015808) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX3 t_97 t_98
private theorem c_99 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-65536) (1015808) (65536) (32768) t_99 = true := combine_splitX3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY3 t_96 t_99
private theorem c_100 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-65536) (983040) (65536) (65536) t_100 = true := combine_splitY3 (by decide) c_96 c_99
private def t_101 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨6,5⟩ ⟨62,2⟩ ⟨0,0⟩ 2) (.leaf ⟨3,2⟩ ⟨24,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨6,5⟩ ⟨49,0⟩ ⟨0,0⟩ 2) (.leaf ⟨3,2⟩ ⟨20,0⟩ ⟨0,0⟩ 1)))
private theorem c_101 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-65536) (950272) (65536) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨6,9⟩ ⟨184,12⟩ ⟨0,0⟩ 2)) (.leaf ⟨2,3⟩ ⟨52,4⟩ ⟨0,0⟩ 6)) .skip) (.splitY3 (.leaf ⟨2,3⟩ ⟨52,4⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.splitY3 (.leaf ⟨7,5⟩ ⟨152,8⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨6,5⟩ ⟨152,24⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨200,-54⟩ ⟨0,-2⟩ 6))))
private theorem c_102 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-98304) (1015808) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,13⟩ ⟨128,0⟩ ⟨0,0⟩ 6) .skip) (.splitY3 (.leaf ⟨6,9⟩ ⟨132,32⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨3,2⟩ ⟨38,-3⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨3,2⟩ ⟨36,-3⟩ ⟨0,0⟩ 2) (.leaf ⟨6,9⟩ ⟨204,20⟩ ⟨0,0⟩ 6))))
private theorem c_103 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-32768) (1015808) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX3 t_102 t_103
private theorem c_104 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-65536) (1015808) (65536) (32768) t_104 = true := combine_splitX3 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitY3 t_101 t_104
private theorem c_105 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-65536) (983040) (65536) (65536) t_105 = true := combine_splitY3 (by decide) c_101 c_104
private def t_106 : TwoVarTree := .splitY2 t_100 t_105
private theorem c_106 : checkTwoVarTree true (819200) (557056) (32768) (32768) (-65536) (983040) (65536) (65536) t_106 = true := combine_splitY2 (by decide) c_100 c_105
private def t_107 : TwoVarTree := (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 4)
private theorem c_107 : checkTwoVarTree true (884736) (540672) (32768) (16384) (-65536) (950272) (65536) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨13,8⟩ ⟨160,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨5,3⟩ ⟨212,-56⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,5⟩ ⟨192,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,5⟩ ⟨160,24⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨13,8⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,5⟩ ⟨200,-20⟩ ⟨0,0⟩ 6)) (.leaf ⟨7,5⟩ ⟨160,8⟩ ⟨0,0⟩ 4)) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))
private theorem c_108 : checkTwoVarTree true (884736) (540672) (32768) (16384) (-65536) (1015808) (65536) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (884736) (540672) (32768) (16384) (-65536) (983040) (65536) (65536) t_109 = true := combine_splitY3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitY3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨7,6⟩ ⟨176,32⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,6⟩ ⟨160,24⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_110 : checkTwoVarTree true (884736) (573440) (32768) (16384) (-65536) (983040) (65536) (65536) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (884736) (557056) (32768) (32768) (-65536) (983040) (65536) (65536) t_111 = true := combine_splitY2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitX2 t_106 t_111
private theorem c_112 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-65536) (983040) (65536) (65536) t_112 = true := combine_splitX2 (by decide) c_106 c_111
private def t_113 : TwoVarTree := .splitX3 t_95 t_112
private theorem c_113 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-131072) (983040) (131072) (65536) t_113 = true := combine_splitX3 (by decide) c_95 c_112
private def t_114 : TwoVarTree := .splitY3 t_78 t_113
private theorem c_114 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-131072) (917504) (131072) (131072) t_114 = true := combine_splitY3 (by decide) c_78 c_113
private def t_115 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨25,18⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨13,9⟩ ⟨200,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨25,19⟩ ⟨88,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,9⟩ ⟨200,0⟩ ⟨0,0⟩ 1)))
private theorem c_115 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-131072) (851968) (131072) (65536) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨3,3⟩ ⟨84,16⟩ ⟨0,0⟩ 5) (.leaf ⟨12,9⟩ ⟨160,-12⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨4,3⟩ ⟨48,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 1)))
private theorem c_116 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-196608) (950272) (65536) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨3,7⟩ ⟨140,-20⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,7⟩ ⟨148,-8⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨2,7⟩ ⟨184,6⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.leaf ⟨3,5⟩ ⟨148,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨3,5⟩ ⟨142,10⟩ ⟨0,0⟩ 2)))
private theorem c_117 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-229376) (1015808) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,8⟩ ⟨168,32⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨3,5⟩ ⟨114,14⟩ ⟨0,0⟩ 2) (.leaf ⟨1,4⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨3,5⟩ ⟨146,14⟩ ⟨0,0⟩ 3) (.leaf ⟨3,3⟩ ⟨128,12⟩ ⟨0,0⟩ 2)))
private theorem c_118 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-163840) (1015808) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX3 t_117 t_118
private theorem c_119 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-196608) (1015808) (65536) (32768) t_119 = true := combine_splitX3 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitY3 t_116 t_119
private theorem c_120 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-196608) (983040) (65536) (65536) t_120 = true := combine_splitY3 (by decide) c_116 c_119
private def t_121 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨3,3⟩ ⟨80,12⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨12,9⟩ ⟨148,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))
private theorem c_121 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-196608) (950272) (65536) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,4⟩ ⟨112,16⟩ ⟨0,0⟩ 4) (.leaf ⟨3,7⟩ ⟨144,10⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,3⟩ ⟨136,24⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨3,7⟩ ⟨140,12⟩ ⟨0,0⟩ 3) (.leaf ⟨3,5⟩ ⟨134,14⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,3⟩ ⟨120,28⟩ ⟨0,0⟩ 2)))
private theorem c_122 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-196608) (1015808) (65536) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitY3 t_121 t_122
private theorem c_123 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-196608) (983040) (65536) (65536) t_123 = true := combine_splitY3 (by decide) c_121 c_122
private def t_124 : TwoVarTree := .splitY2 t_120 t_123
private theorem c_124 : checkTwoVarTree true (819200) (622592) (32768) (32768) (-196608) (983040) (65536) (65536) t_124 = true := combine_splitY2 (by decide) c_120 c_123
private def t_125 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨7,6⟩ ⟨176,16⟩ ⟨0,0⟩ 2) .skip))) .skip)
private theorem c_125 : checkTwoVarTree true (884736) (622592) (32768) (32768) (-196608) (983040) (65536) (65536) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-196608) (983040) (65536) (65536) t_126 = true := combine_splitX2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨4,3⟩ ⟨40,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,9⟩ ⟨104,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨12,9⟩ ⟨100,0⟩ ⟨0,0⟩ 1) (.leaf ⟨12,9⟩ ⟨88,0⟩ ⟨0,0⟩ 1)))
private theorem c_127 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-65536) (950272) (65536) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,9⟩ ⟨144,16⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨3,8⟩ ⟨176,16⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨3,3⟩ ⟨84,16⟩ ⟨0,0⟩ 2) (.leaf ⟨1,4⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨3,7⟩ ⟨128,40⟩ ⟨0,0⟩ 3) (.leaf ⟨3,3⟩ ⟨112,28⟩ ⟨0,0⟩ 3)))
private theorem c_128 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-98304) (1015808) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,9⟩ ⟨124,32⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨6,13⟩ ⟨204,8⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))) (.splitY3 (.leaf ⟨3,3⟩ ⟨56,8⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,7⟩ ⟨104,16⟩ ⟨0,0⟩ 5)))) (.splitY2 (.leaf ⟨3,5⟩ ⟨112,48⟩ ⟨0,0⟩ 5) (.leaf ⟨3,3⟩ ⟨96,20⟩ ⟨0,0⟩ 2)))
private theorem c_129 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-32768) (1015808) (32768) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitX3 t_128 t_129
private theorem c_130 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-65536) (1015808) (65536) (32768) t_130 = true := combine_splitX3 (by decide) c_128 c_129
private def t_131 : TwoVarTree := .splitY3 t_127 t_130
private theorem c_131 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-65536) (983040) (65536) (65536) t_131 = true := combine_splitY3 (by decide) c_127 c_130
private def t_132 : TwoVarTree := (.splitX3 (.leaf ⟨12,9⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leaf ⟨4,3⟩ ⟨32,0⟩ ⟨0,0⟩ 2))
private theorem c_132 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-65536) (950272) (65536) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,7⟩ ⟨120,20⟩ ⟨0,0⟩ 4) (.leaf ⟨3,3⟩ ⟨128,28⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,3⟩ ⟨104,20⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,3⟩ ⟨60,8⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨3,3⟩ ⟨116,12⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨40,8⟩ ⟨0,0⟩ 4))) (.leaf ⟨3,5⟩ ⟨104,32⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,3⟩ ⟨80,16⟩ ⟨0,0⟩ 2)))
private theorem c_133 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-65536) (1015808) (65536) (32768) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := .splitY3 t_132 t_133
private theorem c_134 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-65536) (983040) (65536) (65536) t_134 = true := combine_splitY3 (by decide) c_132 c_133
private def t_135 : TwoVarTree := .splitY2 t_131 t_134
private theorem c_135 : checkTwoVarTree true (819200) (622592) (32768) (32768) (-65536) (983040) (65536) (65536) t_135 = true := combine_splitY2 (by decide) c_131 c_134
private def t_136 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨7,6⟩ ⟨184,32⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨7,6⟩ ⟨168,24⟩ ⟨0,0⟩ 2) .skip))) .skip)
private theorem c_136 : checkTwoVarTree true (884736) (622592) (32768) (32768) (-65536) (983040) (65536) (65536) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := .splitX2 t_135 t_136
private theorem c_137 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-65536) (983040) (65536) (65536) t_137 = true := combine_splitX2 (by decide) c_135 c_136
private def t_138 : TwoVarTree := .splitX3 t_126 t_137
private theorem c_138 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-131072) (983040) (131072) (65536) t_138 = true := combine_splitX3 (by decide) c_126 c_137
private def t_139 : TwoVarTree := .splitY3 t_115 t_138
private theorem c_139 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-131072) (917504) (131072) (131072) t_139 = true := combine_splitY3 (by decide) c_115 c_138
private def t_140 : TwoVarTree := .splitY2 t_114 t_139
private theorem c_140 : checkTwoVarTree true (851968) (589824) (65536) (65536) (-131072) (917504) (131072) (131072) t_140 = true := combine_splitY2 (by decide) c_114 c_139
private def t_141 : TwoVarTree := .skip
private theorem c_141 : checkTwoVarTree true (983040) (589824) (65536) (65536) (-131072) (917504) (131072) (131072) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := .splitX2 t_140 t_141
private theorem c_142 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-131072) (917504) (131072) (131072) t_142 = true := combine_splitX2 (by decide) c_140 c_141
private def t_143 : TwoVarTree := .splitX3 t_75 t_142
private theorem c_143 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-262144) (917504) (262144) (131072) t_143 = true := combine_splitX3 (by decide) c_75 c_142
private def t_144 : TwoVarTree := .splitY3 t_0 t_143
private theorem c_144 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-262144) (786432) (262144) (262144) t_144 = true := combine_splitY3 (by decide) c_0 c_143

def s3_tree_310 : TwoVarTree := t_144
theorem s3_cert_310 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-262144) (786432) (262144) (262144) s3_tree_310 = true := c_144

end DualSmale
