import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))
private theorem c_0 : checkTwoVarTree true (327680) (851968) (65536) (65536) (589824) (557056) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨3,-64⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨128,0⟩ ⟨19,-127⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨17,-127⟩ ⟨0,0⟩ 2))))
private theorem c_1 : checkTwoVarTree true (327680) (851968) (65536) (65536) (557056) (622592) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨43,54⟩ ⟨0,0⟩ ⟨72,0⟩ 2)) (.splitX3 (.leaf ⟨144,0⟩ ⟨6,-31⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨124,0⟩ ⟨20,-75⟩ ⟨0,0⟩ 7) (.splitY2 (.leaf ⟨61,72⟩ ⟨0,0⟩ ⟨112,0⟩ 1) (.splitX2 (.leafQ3 3) (.leaf ⟨5,47⟩ ⟨64,14⟩ ⟨0,0⟩ 6))))))
private theorem c_2 : checkTwoVarTree true (327680) (819200) (65536) (32768) (622592) (606208) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨53,-78⟩ 1) (.leaf ⟨64,0⟩ ⟨4,-43⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨35,34⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.splitX2 (.leafQ3 2) (.leaf ⟨112,-8⟩ ⟨11,-127⟩ ⟨0,0⟩ 4)))))
private theorem c_3 : checkTwoVarTree true (294912) (884736) (32768) (32768) (622592) (606208) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨25,125⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨96,-24⟩ ⟨7,-157⟩ ⟨0,0⟩ 6)) (.leaf ⟨64,0⟩ ⟨11,-63⟩ ⟨0,0⟩ 3))
private theorem c_4 : checkTwoVarTree true (360448) (884736) (32768) (32768) (622592) (606208) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (327680) (884736) (65536) (32768) (622592) (606208) (32768) (16384) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (327680) (851968) (65536) (65536) (622592) (606208) (32768) (16384) t_6 = true := combine_splitY2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨64,-111⟩ 3) (.splitY3 (.leaf ⟨35,35⟩ ⟨0,0⟩ ⟨128,-8⟩ 2) (.leaf ⟨35,34⟩ ⟨0,0⟩ ⟨142,-16⟩ 2))) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨33,124⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨25,-126⟩ ⟨0,0⟩ 3)) (.leaf ⟨33,36⟩ ⟨0,0⟩ ⟨120,-8⟩ 2)) (.splitY3 (.leaf ⟨35,47⟩ ⟨0,0⟩ ⟨136,16⟩ 2) (.leaf ⟨35,44⟩ ⟨0,0⟩ ⟨148,8⟩ 2))))
private theorem c_7 : checkTwoVarTree true (327680) (819200) (65536) (32768) (622592) (638976) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨110,4⟩ ⟨30,-127⟩ ⟨0,0⟩ 4)) (.leaf ⟨64,0⟩ ⟨5,-64⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leaf ⟨7,50⟩ ⟨80,0⟩ ⟨0,0⟩ 4))))
private theorem c_8 : checkTwoVarTree true (294912) (884736) (32768) (32768) (606208) (638976) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨35,35⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_9 : checkTwoVarTree true (294912) (884736) (32768) (32768) (638976) (638976) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (294912) (884736) (32768) (32768) (622592) (638976) (32768) (16384) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨23,-126⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨11,-63⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨20,67⟩ ⟨124,-4⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨25,-126⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨35,38⟩ ⟨31,-13⟩ ⟨128,0⟩ 2) (.splitX2 (.leafQ3 2) (.leaf ⟨6,59⟩ ⟨140,20⟩ ⟨0,0⟩ 4)))))
private theorem c_11 : checkTwoVarTree true (360448) (884736) (32768) (32768) (622592) (638976) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (327680) (884736) (65536) (32768) (622592) (638976) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_7 t_12
private theorem c_13 : checkTwoVarTree true (327680) (851968) (65536) (65536) (622592) (638976) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_7 c_12
private def t_14 : TwoVarTree := .splitY3 t_6 t_13
private theorem c_14 : checkTwoVarTree true (327680) (851968) (65536) (65536) (622592) (622592) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_6 c_13
private def t_15 : TwoVarTree := .splitX3 t_1 t_14
private theorem c_15 : checkTwoVarTree true (327680) (851968) (65536) (65536) (589824) (622592) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_1 c_14
private def t_16 : TwoVarTree := .splitY3 t_0 t_15
private theorem c_16 : checkTwoVarTree true (327680) (851968) (65536) (65536) (589824) (589824) (65536) (65536) t_16 = true := combine_splitY3 (by decide) c_0 c_15
private def t_17 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨43,104⟩ ⟨176,0⟩ ⟨0,0⟩ 4) (.splitY3 (.splitX2 (.leaf ⟨35,94⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨41,85⟩ ⟨148,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨64,0⟩ ⟨19,-61⟩ ⟨0,0⟩ 3) (.leaf ⟨35,53⟩ ⟨8,-2⟩ ⟨128,18⟩ 3)))))
private theorem c_17 : checkTwoVarTree true (425984) (802816) (32768) (16384) (589824) (589824) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨34,-123⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨43,-8⟩ ⟨20,-82⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY3 (.leaf ⟨34,75⟩ ⟨152,-8⟩ ⟨0,0⟩ 7) (.splitX3 (.leaf ⟨27,61⟩ ⟨152,0⟩ ⟨0,0⟩ 3) (.leaf ⟨35,37⟩ ⟨0,0⟩ ⟨128,-4⟩ 2))) (.leaf ⟨24,69⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_18 : checkTwoVarTree true (425984) (835584) (32768) (16384) (589824) (589824) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (425984) (819200) (32768) (32768) (589824) (589824) (65536) (65536) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨80,121⟩ ⟨128,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨98,-16⟩ ⟨45,-136⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨31,62⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨31,60⟩ ⟨116,2⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨57,104⟩ ⟨128,-4⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨96,-16⟩ ⟨51,-153⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨29,51⟩ ⟨124,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨31,59⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))))
private theorem c_20 : checkTwoVarTree true (491520) (819200) (32768) (32768) (589824) (589824) (65536) (65536) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (458752) (819200) (65536) (32768) (589824) (589824) (65536) (65536) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY3 (.leaf ⟨35,92⟩ ⟨144,8⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨12,28⟩ ⟨66,1⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY2 (.leaf ⟨25,68⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨7,21⟩ ⟨52,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨17,42⟩ ⟨110,4⟩ ⟨0,0⟩ 4))))
private theorem c_22 : checkTwoVarTree true (425984) (868352) (32768) (16384) (589824) (589824) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.leaf ⟨27,71⟩ ⟨124,4⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨26,41⟩ ⟨116,-16⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨72,0⟩ ⟨61,-184⟩ ⟨0,0⟩ 6) (.leaf ⟨11,26⟩ ⟨76,4⟩ ⟨0,0⟩ 2))))
private theorem c_23 : checkTwoVarTree true (425984) (901120) (32768) (16384) (589824) (589824) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (425984) (884736) (32768) (32768) (589824) (589824) (65536) (65536) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨112,-16⟩ ⟨50,-137⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨30,61⟩ ⟨128,4⟩ ⟨0,0⟩ 1) (.leaf ⟨27,48⟩ ⟨124,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨27,50⟩ ⟨84,0⟩ ⟨0,0⟩ 1) (.leaf ⟨15,28⟩ ⟨84,0⟩ ⟨0,0⟩ 3)))
private theorem c_25 : checkTwoVarTree true (491520) (884736) (32768) (32768) (589824) (589824) (65536) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (458752) (884736) (65536) (32768) (589824) (589824) (65536) (65536) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY2 t_21 t_26
private theorem c_27 : checkTwoVarTree true (458752) (851968) (65536) (65536) (589824) (589824) (65536) (65536) t_27 = true := combine_splitY2 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitX2 t_16 t_27
private theorem c_28 : checkTwoVarTree true (393216) (851968) (131072) (65536) (589824) (589824) (65536) (65536) t_28 = true := combine_splitX2 (by decide) c_16 c_27
private def t_29 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_29 : checkTwoVarTree true (294912) (933888) (32768) (16384) (589824) (557056) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.leaf ⟨32,0⟩ ⟨1,-32⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX2 (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨13,92⟩ ⟨132,-4⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨9,-128⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))))
private theorem c_30 : checkTwoVarTree true (294912) (933888) (32768) (16384) (589824) (622592) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (294912) (933888) (32768) (16384) (589824) (589824) (65536) (65536) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY3 (.leaf ⟨32,0⟩ ⟨1,-32⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨10,49⟩ ⟨128,-8⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY3 (.leaf ⟨98,-22⟩ ⟨-15,-144⟩ ⟨0,0⟩ 3) (.leaf ⟨16,0⟩ ⟨1,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,75⟩ ⟨128,0⟩ ⟨0,0⟩ 6))))
private theorem c_32 : checkTwoVarTree true (294912) (966656) (32768) (16384) (589824) (589824) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (294912) (950272) (32768) (32768) (589824) (589824) (65536) (65536) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,39⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨8,27⟩ ⟨88,8⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 6) (.leaf ⟨36,-3⟩ ⟨16,-88⟩ ⟨0,0⟩ 5)))) (.splitY3 (.leaf ⟨72,-16⟩ ⟨15,-169⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨9,28⟩ ⟨128,8⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨5,26⟩ ⟨64,3⟩ ⟨0,0⟩ 4) (.leaf ⟨8,43⟩ ⟨134,16⟩ ⟨0,0⟩ 2)))))
private theorem c_34 : checkTwoVarTree true (360448) (950272) (32768) (32768) (589824) (589824) (65536) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (327680) (950272) (65536) (32768) (589824) (589824) (65536) (65536) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨84,-14⟩ ⟨-1,-162⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨5,29⟩ ⟨108,8⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨3,41⟩ ⟨82,0⟩ ⟨0,0⟩ 4) (.leaf ⟨4,27⟩ ⟨67,0⟩ ⟨0,0⟩ 3)))) .skip) (.splitY2 (.splitY3 (.leaf ⟨8,29⟩ ⟨136,8⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨7,28⟩ ⟨100,0⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_36 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (589824) (589824) (65536) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (327680) (983040) (65536) (65536) (589824) (589824) (65536) (65536) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨18,61⟩ ⟨120,16⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨13,29⟩ ⟨88,0⟩ ⟨0,0⟩ 1) (.leaf ⟨9,27⟩ ⟨88,8⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨3,7⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,13⟩ ⟨176,8⟩ ⟨0,0⟩ 4)))) (.splitY2 (.splitY3 (.leaf ⟨7,14⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,14⟩ ⟨160,0⟩ ⟨0,0⟩ 3)) .skip)) .skip)
private theorem c_38 : checkTwoVarTree true (458752) (983040) (65536) (65536) (589824) (589824) (65536) (65536) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (393216) (983040) (131072) (65536) (589824) (589824) (65536) (65536) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY2 t_28 t_39
private theorem c_40 : checkTwoVarTree true (393216) (917504) (131072) (131072) (589824) (589824) (65536) (65536) t_40 = true := combine_splitY2 (by decide) c_28 c_39

def s3_tree_373 : TwoVarTree := t_40
theorem s3_cert_373 : checkTwoVarTree true (393216) (917504) (131072) (131072) (589824) (589824) (65536) (65536) s3_tree_373 = true := c_40

end DualSmale
