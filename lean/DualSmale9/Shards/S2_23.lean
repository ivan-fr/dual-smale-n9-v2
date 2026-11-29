import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨96,42⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,0⟩ ⟨-1,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨128,8⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨108,44⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨102,48⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨104,-4⟩ ⟨-1,-1⟩ 3))))
private theorem c_0 : checkTwoVarTree false (-1032192) (147456) (16384) (16384) (425984) (-901120) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨120,4⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨124,8⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨3,-109⟩ ⟨0,0⟩ ⟨128,2⟩ 3) (.leaf ⟨16,-1⟩ ⟨0,0⟩ ⟨1,16⟩ 3)))
private theorem c_1 : checkTwoVarTree false (-999424) (139264) (16384) (8192) (409600) (-901120) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨90,-20⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨1,-111⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨128,-2⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨14,-1⟩ ⟨0,0⟩ ⟨1,16⟩ 3) (.leaf ⟨-1,1⟩ ⟨124,-36⟩ ⟨0,0⟩ 3))))
private theorem c_2 : checkTwoVarTree false (-999424) (155648) (16384) (8192) (409600) (-901120) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (409600) (-901120) (16384) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY3 (.leaf ⟨160,-2⟩ ⟨0,-1⟩ ⟨21,175⟩ 3) (.leaf ⟨120,-8⟩ ⟨0,0⟩ ⟨16,127⟩ 3))
private theorem c_4 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (442368) (-901120) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (425984) (-901120) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_0 t_5
private theorem c_6 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (425984) (-901120) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,24⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨96,24⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,38⟩ ⟨0,0⟩ 4)))
private theorem c_7 : checkTwoVarTree false (-1032192) (180224) (16384) (16384) (425984) (-901120) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨96,-22⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨57,-3⟩ ⟨0,0⟩ ⟨4,64⟩ 3) (.leaf ⟨-1,1⟩ ⟨126,-30⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨118,-26⟩ ⟨0,0⟩ 6))) (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,1⟩ ⟨124,-24⟩ ⟨0,0⟩ 4)) (.leaf ⟨146,16⟩ ⟨0,-1⟩ ⟨17,147⟩ 5)))
private theorem c_8 : checkTwoVarTree false (-999424) (172032) (16384) (8192) (425984) (-901120) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨102,-18⟩ ⟨-1,-1⟩ 2) (.splitY2 (.leaf ⟨-1,1⟩ ⟨120,-24⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨118,-6⟩ ⟨0,0⟩ ⟨7,128⟩ 3) (.leaf ⟨-1,1⟩ ⟨98,-16⟩ ⟨-1,-1⟩ 2)))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨86,22⟩ ⟨0,0⟩ 6) (.leaf ⟨148,16⟩ ⟨0,-1⟩ ⟨15,151⟩ 5)))
private theorem c_9 : checkTwoVarTree false (-999424) (188416) (16384) (8192) (425984) (-901120) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (425984) (-901120) (32768) (16384) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_7 t_10
private theorem c_11 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (425984) (-901120) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .splitY2 t_6 t_11
private theorem c_12 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (425984) (-901120) (32768) (16384) t_12 = true := combine_splitY2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨9,128⟩ 7) (.leaf ⟨-11,-140⟩ ⟨0,0⟩ ⟨128,-16⟩ 3)) (.splitY3 (.leaf ⟨-1,-16⟩ ⟨0,0⟩ ⟨16,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,127⟩ 5)))
private theorem c_13 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (425984) (-901120) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (425984) (-901120) (32768) (16384) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨104,-8⟩ ⟨-1,-1⟩ 4) (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,6⟩ ⟨-1,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨118,8⟩ ⟨0,0⟩ 6))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨102,18⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨96,-20⟩ ⟨-1,-1⟩ 8))))
private theorem c_15 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (425984) (-868352) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨98,-16⟩ ⟨-1,-1⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 5))))
private theorem c_16 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (425984) (-868352) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (425984) (-868352) (32768) (16384) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX3 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨3,39⟩ 4) (.splitY3 (.leaf ⟨64,-4⟩ ⟨0,0⟩ ⟨11,55⟩ 3) (.leaf ⟨10,-147⟩ ⟨0,0⟩ ⟨112,-8⟩ 2)))
private theorem c_18 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (425984) (-868352) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (425984) (-868352) (32768) (16384) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY3 t_14 t_19
private theorem c_20 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (425984) (-884736) (32768) (32768) t_20 = true := combine_splitY3 (by decide) c_14 c_19
private def t_21 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨112,2⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_21 : checkTwoVarTree false (-1032192) (212992) (16384) (16384) (425984) (-884736) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,42⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨80,44⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨88,30⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨-5,-112⟩ ⟨0,0⟩ ⟨128,-4⟩ 3) (.leaf ⟨-1,0⟩ ⟨80,40⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨120,-8⟩ ⟨0,0⟩ 5)))) (.leaf ⟨-1,0⟩ ⟨104,36⟩ ⟨0,0⟩ 5))
private theorem c_22 : checkTwoVarTree false (-999424) (204800) (16384) (8192) (425984) (-884736) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨152,16⟩ ⟨0,-1⟩ ⟨7,136⟩ 4) (.splitX2 (.leaf ⟨-1,1⟩ ⟨108,-4⟩ ⟨-1,-1⟩ 2) (.splitY2 (.leaf ⟨-1,1⟩ ⟨124,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨128,10⟩ ⟨0,0⟩ 4)))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_23 : checkTwoVarTree false (-999424) (221184) (16384) (8192) (425984) (-884736) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree false (-999424) (212992) (16384) (16384) (425984) (-884736) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_21 t_24
private theorem c_25 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (425984) (-884736) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7)
private theorem c_26 : checkTwoVarTree false (-1032192) (245760) (16384) (16384) (425984) (-884736) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨110,40⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,40⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨104,0⟩ ⟨-1,-1⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,18⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_27 : checkTwoVarTree false (-999424) (245760) (16384) (16384) (425984) (-884736) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (425984) (-884736) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY2 t_25 t_28
private theorem c_29 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (425984) (-884736) (32768) (32768) t_29 = true := combine_splitY2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨63,-7⟩ ⟨0,0⟩ ⟨4,64⟩ 5) (.leaf ⟨134,-2⟩ ⟨0,0⟩ ⟨7,111⟩ 3)) (.splitY3 (.leaf ⟨-9,-128⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨112,-6⟩ ⟨0,0⟩ ⟨13,103⟩ 4)))
private theorem c_30 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (425984) (-901120) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨20,0⟩ ⟨0,0⟩ ⟨1,13⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,73⟩ 3)) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨124,-2⟩ ⟨0,0⟩ ⟨5,79⟩ 3) (.leaf ⟨96,-14⟩ ⟨0,0⟩ ⟨9,73⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨104,-6⟩ ⟨0,0⟩ ⟨15,74⟩ 5))) (.splitX3 (.leaf ⟨128,-4⟩ ⟨0,0⟩ ⟨6,79⟩ 3) (.leaf ⟨16,-153⟩ ⟨0,0⟩ ⟨112,0⟩ 6))))
private theorem c_31 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (425984) (-868352) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY3 t_30 t_31
private theorem c_32 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (425984) (-884736) (32768) (32768) t_32 = true := combine_splitY3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX2 t_29 t_32
private theorem c_33 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (425984) (-884736) (32768) (32768) t_33 = true := combine_splitX2 (by decide) c_29 c_32
private def t_34 : TwoVarTree := .splitY2 t_20 t_33
private theorem c_34 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (425984) (-884736) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_20 c_33
private def t_35 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨100,2⟩ ⟨-1,-1⟩ 2) (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨116,14⟩ ⟨0,0⟩ 4) (.leaf ⟨5,-92⟩ ⟨0,0⟩ ⟨144,-8⟩ 3)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨120,26⟩ ⟨0,0⟩ 3) (.leaf ⟨-7,-92⟩ ⟨0,0⟩ ⟨136,-12⟩ 3)))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,8⟩ ⟨-1,-1⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨120,16⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,1⟩ ⟨128,6⟩ ⟨0,0⟩ 5))))
private theorem c_35 : checkTwoVarTree false (-1032192) (147456) (16384) (16384) (475136) (-909312) (16384) (8192) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX3 (.leaf ⟨8,-91⟩ ⟨0,0⟩ ⟨124,8⟩ 3) (.leaf ⟨96,12⟩ ⟨0,0⟩ ⟨-17,139⟩ 3))
private theorem c_36 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (475136) (-909312) (16384) (8192) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (475136) (-909312) (16384) (8192) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨104,6⟩ ⟨-1,-1⟩ 6) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,42⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨104,-2⟩ ⟨-1,-1⟩ 3))) (.leaf ⟨152,2⟩ ⟨0,-1⟩ ⟨25,173⟩ 3))
private theorem c_38 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (475136) (-892928) (16384) (8192) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (475136) (-901120) (16384) (16384) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨120,32⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨13,-77⟩ ⟨0,0⟩ ⟨128,12⟩ 4) (.leaf ⟨10,-65⟩ ⟨0,0⟩ ⟨120,4⟩ 3))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨106,12⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitX3 (.leaf ⟨13,-77⟩ ⟨0,0⟩ ⟨128,8⟩ 4) (.leaf ⟨-3,-32⟩ ⟨0,0⟩ ⟨56,-10⟩ 3)) (.splitX3 (.leaf ⟨5,-77⟩ ⟨0,0⟩ ⟨128,-12⟩ 5) (.leaf ⟨-3,-32⟩ ⟨0,0⟩ ⟨56,-12⟩ 3)))))
private theorem c_40 : checkTwoVarTree false (-1032192) (147456) (16384) (16384) (507904) (-909312) (16384) (8192) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.leaf ⟨13,-77⟩ ⟨0,0⟩ ⟨128,8⟩ 6) .skip)
private theorem c_41 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (507904) (-909312) (16384) (8192) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (507904) (-909312) (16384) (8192) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨100,8⟩ ⟨-1,-1⟩ 2) (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨112,32⟩ ⟨0,0⟩ 4) (.leaf ⟨-13,-96⟩ ⟨0,0⟩ ⟨144,-12⟩ 3)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨120,14⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,26⟩ ⟨0,0⟩ 7)))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨108,0⟩ ⟨-1,-1⟩ 2) (.splitY2 (.leaf ⟨-1,1⟩ ⟨120,16⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,1⟩ ⟨128,-4⟩ ⟨0,0⟩ 4))))
private theorem c_43 : checkTwoVarTree false (-1032192) (147456) (16384) (16384) (507904) (-892928) (16384) (8192) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 (.leaf ⟨0,-91⟩ ⟨0,0⟩ ⟨128,-10⟩ 3) (.leaf ⟨96,16⟩ ⟨0,0⟩ ⟨-24,141⟩ 4))
private theorem c_44 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (507904) (-892928) (16384) (8192) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (507904) (-892928) (16384) (8192) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY3 t_42 t_45
private theorem c_46 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (507904) (-901120) (16384) (16384) t_46 = true := combine_splitY3 (by decide) c_42 c_45
private def t_47 : TwoVarTree := .splitX3 t_39 t_46
private theorem c_47 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (491520) (-901120) (32768) (16384) t_47 = true := combine_splitX3 (by decide) c_39 c_46
private def t_48 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,42⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨92,-20⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨102,-18⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨13,-77⟩ ⟨0,0⟩ ⟨128,2⟩ 4) (.leaf ⟨-3,-32⟩ ⟨0,0⟩ ⟨56,-12⟩ 3)) (.leaf ⟨-1,1⟩ ⟨124,-30⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,1⟩ ⟨122,-22⟩ ⟨0,0⟩ 5))))
private theorem c_48 : checkTwoVarTree false (-1032192) (172032) (16384) (8192) (491520) (-901120) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨102,24⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨88,28⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,24⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨80,38⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨80,40⟩ ⟨0,0⟩ 4))))
private theorem c_49 : checkTwoVarTree false (-1032192) (188416) (16384) (8192) (491520) (-901120) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree false (-1032192) (180224) (16384) (16384) (491520) (-901120) (32768) (16384) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨25,-90⟩ ⟨0,0⟩ ⟨128,16⟩ 3) (.leaf ⟨-5,-91⟩ ⟨0,0⟩ ⟨128,-6⟩ 3)) (.leaf ⟨-1,1⟩ ⟨120,-30⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨118,-20⟩ ⟨0,0⟩ 6) (.leaf ⟨-3,-91⟩ ⟨0,0⟩ ⟨128,-6⟩ 3)) (.leaf ⟨-1,1⟩ ⟨120,-34⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨104,20⟩ ⟨0,0⟩ ⟨-19,138⟩ 3) .skip) (.leaf ⟨150,12⟩ ⟨0,-1⟩ ⟨25,176⟩ 2)))
private theorem c_51 : checkTwoVarTree false (-999424) (172032) (16384) (8192) (475136) (-901120) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨120,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨-11,-91⟩ ⟨0,0⟩ ⟨128,-24⟩ 3)) (.leaf ⟨-1,0⟩ ⟨84,22⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨80,30⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,-91⟩ ⟨0,0⟩ ⟨128,-16⟩ 3)) (.leaf ⟨-1,0⟩ ⟨84,28⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨144,8⟩ ⟨0,-1⟩ ⟨23,182⟩ 2) .skip) (.leaf ⟨-8,-71⟩ ⟨0,0⟩ ⟨80,-12⟩ 4)))
private theorem c_52 : checkTwoVarTree false (-999424) (188416) (16384) (8192) (475136) (-901120) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (475136) (-901120) (16384) (16384) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-4,-45⟩ ⟨0,0⟩ ⟨66,-2⟩ 4) (.leaf ⟨-3,-48⟩ ⟨0,0⟩ ⟨80,-10⟩ 3)) (.splitX3 (.leaf ⟨3,-41⟩ ⟨0,0⟩ ⟨54,2⟩ 3) (.leaf ⟨-5,-93⟩ ⟨0,0⟩ ⟨130,0⟩ 3)))
private theorem c_54 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (507904) (-901120) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (491520) (-901120) (32768) (16384) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX2 t_50 t_55
private theorem c_56 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (491520) (-901120) (32768) (16384) t_56 = true := combine_splitX2 (by decide) c_50 c_55
private def t_57 : TwoVarTree := .splitY2 t_47 t_56
private theorem c_57 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (491520) (-901120) (32768) (16384) t_57 = true := combine_splitY2 (by decide) c_47 c_56
private def t_58 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-15,62⟩ 5) (.leaf ⟨21,-126⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) .skip)
private theorem c_58 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (491520) (-901120) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (491520) (-901120) (32768) (16384) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨92,28⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨104,-12⟩ ⟨-1,-1⟩ 5)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨104,42⟩ ⟨0,0⟩ 5) (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨102,-14⟩ ⟨-1,-1⟩ 2))))
private theorem c_60 : checkTwoVarTree false (-1032192) (212992) (16384) (16384) (491520) (-901120) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨120,-12⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨120,-28⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨2,-21⟩ ⟨0,0⟩ ⟨26,2⟩ 3) (.leaf ⟨13,-90⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨-12,-59⟩ ⟨0,0⟩ ⟨66,-16⟩ 4)))
private theorem c_61 : checkTwoVarTree false (-999424) (204800) (16384) (8192) (475136) (-901120) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨8,-45⟩ ⟨0,0⟩ ⟨64,14⟩ 4) (.leaf ⟨-9,-81⟩ ⟨0,0⟩ ⟨128,-18⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨112,-36⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨120,-14⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨-2,-105⟩ ⟨0,0⟩ ⟨132,-4⟩ 3) (.leaf ⟨-7,-98⟩ ⟨0,0⟩ ⟨132,0⟩ 3))))
private theorem c_62 : checkTwoVarTree false (-999424) (204800) (16384) (8192) (507904) (-901120) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree false (-999424) (204800) (16384) (8192) (491520) (-901120) (32768) (16384) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨96,-4⟩ ⟨-1,-1⟩ 3) (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨116,8⟩ ⟨0,0⟩ 6) (.leaf ⟨13,-90⟩ ⟨0,0⟩ ⟨124,4⟩ 3)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨120,14⟩ ⟨0,0⟩ 4) (.leaf ⟨19,-94⟩ ⟨0,0⟩ ⟨132,6⟩ 3))) (.leaf ⟨-1,1⟩ ⟨124,-12⟩ ⟨0,0⟩ 5)))
private theorem c_64 : checkTwoVarTree false (-999424) (221184) (16384) (8192) (475136) (-901120) (16384) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨120,8⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨126,0⟩ ⟨0,0⟩ 4)) (.splitY3 .skip (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨112,20⟩ ⟨0,0⟩ 5) (.leaf ⟨-7,-109⟩ ⟨0,0⟩ ⟨144,0⟩ 3)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨120,10⟩ ⟨0,0⟩ 4) (.leaf ⟨-7,-101⟩ ⟨0,0⟩ ⟨132,0⟩ 3)))))
private theorem c_65 : checkTwoVarTree false (-999424) (221184) (16384) (8192) (507904) (-901120) (16384) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX3 t_64 t_65
private theorem c_66 : checkTwoVarTree false (-999424) (221184) (16384) (8192) (491520) (-901120) (32768) (16384) t_66 = true := combine_splitX3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitY2 t_63 t_66
private theorem c_67 : checkTwoVarTree false (-999424) (212992) (16384) (16384) (491520) (-901120) (32768) (16384) t_67 = true := combine_splitY2 (by decide) c_63 c_66
private def t_68 : TwoVarTree := .splitX2 t_60 t_67
private theorem c_68 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (491520) (-901120) (32768) (16384) t_68 = true := combine_splitX2 (by decide) c_60 c_67
private def t_69 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨114,2⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨108,40⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8))
private theorem c_69 : checkTwoVarTree false (-1032192) (245760) (16384) (16384) (491520) (-901120) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,-8⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨17,-98⟩ ⟨0,0⟩ ⟨136,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨96,-12⟩ ⟨-1,-1⟩ 2)) (.splitY3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,1⟩ ⟨102,-14⟩ ⟨-1,-1⟩ 2))))
private theorem c_70 : checkTwoVarTree false (-999424) (237568) (16384) (8192) (475136) (-901120) (16384) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨96,-14⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,-91⟩ ⟨0,0⟩ ⟨128,-2⟩ 3) .skip) (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-7,-101⟩ ⟨0,0⟩ ⟨128,-4⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨5,-91⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip) (.leaf ⟨-1,1⟩ ⟨128,-2⟩ ⟨0,0⟩ 6))))
private theorem c_71 : checkTwoVarTree false (-999424) (237568) (16384) (8192) (507904) (-901120) (16384) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX3 t_70 t_71
private theorem c_72 : checkTwoVarTree false (-999424) (237568) (16384) (8192) (491520) (-901120) (32768) (16384) t_72 = true := combine_splitX3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,32⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨96,-12⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,38⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨5,-91⟩ ⟨0,0⟩ ⟨128,-2⟩ 3) .skip) (.leaf ⟨-1,1⟩ ⟨128,-36⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,1⟩ ⟨124,-38⟩ ⟨0,0⟩ 7))))
private theorem c_73 : checkTwoVarTree false (-999424) (253952) (16384) (8192) (491520) (-901120) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree false (-999424) (245760) (16384) (16384) (491520) (-901120) (32768) (16384) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX2 t_69 t_74
private theorem c_75 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (491520) (-901120) (32768) (16384) t_75 = true := combine_splitX2 (by decide) c_69 c_74
private def t_76 : TwoVarTree := .splitY2 t_68 t_75
private theorem c_76 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (491520) (-901120) (32768) (16384) t_76 = true := combine_splitY2 (by decide) c_68 c_75
private def t_77 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨-19,-112⟩ ⟨0,0⟩ ⟨128,-24⟩ 3) .skip) .skip)) (.splitY2 (.leaf ⟨21,-126⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitX2 (.leaf ⟨21,-126⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip))) (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨-6,-69⟩ ⟨0,0⟩ ⟨82,-8⟩ 3) .skip) .skip))))
private theorem c_77 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (491520) (-901120) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (491520) (-901120) (32768) (16384) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_59 t_78
private theorem c_79 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (491520) (-901120) (32768) (16384) t_79 = true := combine_splitY2 (by decide) c_59 c_78
private def t_80 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨96,48⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,8⟩ ⟨-1,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨126,8⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,32⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨94,-16⟩ ⟨-1,-1⟩ 2))))
private theorem c_80 : checkTwoVarTree false (-1032192) (147456) (16384) (16384) (491520) (-868352) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨120,26⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨21,-118⟩ ⟨0,0⟩ ⟨130,6⟩ 3) (.leaf ⟨-1,1⟩ ⟨118,8⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨92,-16⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨64,-24⟩ ⟨0,0⟩ ⟨28,67⟩ 3) (.leaf ⟨-1,1⟩ ⟨120,-32⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨112,12⟩ ⟨0,0⟩ 8))))
private theorem c_81 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (475136) (-868352) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-23,126⟩ 3) (.leaf ⟨10,-61⟩ ⟨0,0⟩ ⟨64,3⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨17,-110⟩ ⟨0,0⟩ ⟨132,18⟩ 4) (.leaf ⟨-1,1⟩ ⟨126,-24⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨118,-22⟩ ⟨0,0⟩ 6)) (.splitY3 (.leaf ⟨104,28⟩ ⟨0,0⟩ ⟨-23,126⟩ 5) (.leaf ⟨19,-126⟩ ⟨0,0⟩ ⟨128,2⟩ 3))))
private theorem c_82 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (507904) (-868352) (16384) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX3 t_81 t_82
private theorem c_83 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (491520) (-868352) (32768) (16384) t_83 = true := combine_splitX3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX2 t_80 t_83
private theorem c_84 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (491520) (-868352) (32768) (16384) t_84 = true := combine_splitX2 (by decide) c_80 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,20⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨96,-20⟩ ⟨-1,-1⟩ 2))) (.leaf ⟨-1,0⟩ ⟨104,26⟩ ⟨0,0⟩ 5))
private theorem c_85 : checkTwoVarTree false (-1032192) (180224) (16384) (16384) (491520) (-868352) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨94,-16⟩ ⟨-1,-1⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨20,103⟩ 8)) (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨118,-28⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨120,-24⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨3,-112⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨11,-128⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_86 : checkTwoVarTree false (-999424) (172032) (16384) (8192) (491520) (-868352) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitX3 (.leaf ⟨-1,1⟩ ⟨92,-12⟩ ⟨-1,-1⟩ 7) (.splitX2 (.leaf ⟨-1,0⟩ ⟨80,38⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨112,10⟩ ⟨0,0⟩ ⟨-7,126⟩ 4) (.leaf ⟨-1,1⟩ ⟨118,-16⟩ ⟨0,0⟩ 4))))
private theorem c_87 : checkTwoVarTree false (-999424) (188416) (16384) (8192) (491520) (-868352) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (491520) (-868352) (32768) (16384) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX2 t_85 t_88
private theorem c_89 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (491520) (-868352) (32768) (16384) t_89 = true := combine_splitX2 (by decide) c_85 c_88
private def t_90 : TwoVarTree := .splitY2 t_84 t_89
private theorem c_90 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (491520) (-868352) (32768) (16384) t_90 = true := combine_splitY2 (by decide) c_84 c_89
private def t_91 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨15,-121⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨11,-127⟩ ⟨0,0⟩ ⟨128,-2⟩ 4)) (.leaf ⟨-14,-141⟩ ⟨0,0⟩ ⟨128,-16⟩ 3)) (.splitY3 (.leaf ⟨-5,-128⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨128,-24⟩ ⟨0,0⟩ ⟨33,124⟩ 5)))
private theorem c_91 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (491520) (-868352) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX2 t_90 t_91
private theorem c_92 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (491520) (-868352) (32768) (16384) t_92 = true := combine_splitX2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨110,30⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_93 : checkTwoVarTree false (-1032192) (212992) (16384) (16384) (491520) (-868352) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨96,-16⟩ ⟨-1,-1⟩ 4) (.splitX2 (.leaf ⟨-1,1⟩ ⟨96,-8⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨-1,1⟩ ⟨112,-12⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨120,-28⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨112,-30⟩ ⟨0,0⟩ 4)))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨96,48⟩ ⟨0,0⟩ 7) (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,-8⟩ ⟨-1,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨124,4⟩ ⟨0,0⟩ 5))))
private theorem c_94 : checkTwoVarTree false (-999424) (212992) (16384) (16384) (491520) (-868352) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX2 t_93 t_94
private theorem c_95 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (491520) (-868352) (32768) (16384) t_95 = true := combine_splitX2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,42⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨96,-14⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,32⟩ ⟨0,0⟩ 3)))))
private theorem c_96 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (491520) (-868352) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY2 t_95 t_96
private theorem c_97 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (491520) (-868352) (32768) (16384) t_97 = true := combine_splitY2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨112,-10⟩ ⟨0,0⟩ ⟨19,103⟩ 5) (.leaf ⟨72,-2⟩ ⟨0,0⟩ ⟨10,55⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨-5,-128⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leaf ⟨-11,-64⟩ ⟨0,0⟩ ⟨64,-16⟩ 5) .skip)) (.leaf ⟨-25,-79⟩ ⟨0,0⟩ ⟨64,-34⟩ 4)))
private theorem c_98 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (491520) (-868352) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (491520) (-868352) (32768) (16384) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY2 t_92 t_99
private theorem c_100 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (491520) (-868352) (32768) (16384) t_100 = true := combine_splitY2 (by decide) c_92 c_99
private def t_101 : TwoVarTree := .splitY3 t_79 t_100
private theorem c_101 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (491520) (-884736) (32768) (32768) t_101 = true := combine_splitY3 (by decide) c_79 c_100
private def t_102 : TwoVarTree := .splitX3 t_34 t_101
private theorem c_102 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (458752) (-884736) (65536) (32768) t_102 = true := combine_splitX3 (by decide) c_34 c_101
private def t_103 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_103 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (425984) (-819200) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_104 : checkTwoVarTree false (-1032192) (147456) (16384) (16384) (491520) (-819200) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨98,-14⟩ ⟨-1,-1⟩ 3) (.splitX2 (.leaf ⟨-1,1⟩ ⟨96,-10⟩ ⟨-1,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨116,8⟩ ⟨0,0⟩ 5))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨100,18⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨92,-16⟩ ⟨-1,-1⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_105 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (491520) (-819200) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX2 t_104 t_105
private theorem c_106 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (491520) (-819200) (32768) (32768) t_106 = true := combine_splitX2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitX3 t_103 t_106
private theorem c_107 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (458752) (-819200) (65536) (32768) t_107 = true := combine_splitX3 (by decide) c_103 c_106
private def t_108 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨-1,1⟩ ⟨96,-16⟩ ⟨-1,-1⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨100,-12⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))))
private theorem c_108 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (458752) (-819200) (65536) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY2 t_107 t_108
private theorem c_109 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (458752) (-819200) (65536) (32768) t_109 = true := combine_splitY2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨120,-4⟩ ⟨0,0⟩ ⟨19,77⟩ 4) (.splitY3 (.leaf ⟨17,-74⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.leaf ⟨13,-152⟩ ⟨0,0⟩ ⟨112,-16⟩ 3))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,49⟩ 3)))
private theorem c_110 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (458752) (-819200) (65536) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX2 t_109 t_110
private theorem c_111 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (458752) (-819200) (65536) (32768) t_111 = true := combine_splitX2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨104,24⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))))
private theorem c_112 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (458752) (-819200) (65536) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_113 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (458752) (-819200) (65536) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY2 t_112 t_113
private theorem c_114 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (458752) (-819200) (65536) (32768) t_114 = true := combine_splitY2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨126,-2⟩ ⟨0,0⟩ ⟨15,77⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,71⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,49⟩ 3)))
private theorem c_115 : checkTwoVarTree false (-950272) (212992) (32768) (16384) (458752) (-819200) (65536) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_116 : checkTwoVarTree false (-950272) (245760) (32768) (16384) (425984) (-819200) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,78⟩ 3) (.leaf ⟨52,0⟩ ⟨0,0⟩ ⟨9,36⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨100,-14⟩ ⟨-1,-1⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_117 : checkTwoVarTree false (-966656) (245760) (16384) (16384) (491520) (-819200) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨15,78⟩ 3) (.leaf ⟨52,-6⟩ ⟨0,0⟩ ⟨9,36⟩ 5)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,49⟩ 3))
private theorem c_118 : checkTwoVarTree false (-933888) (245760) (16384) (16384) (491520) (-819200) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX2 t_117 t_118
private theorem c_119 : checkTwoVarTree false (-950272) (245760) (32768) (16384) (491520) (-819200) (32768) (32768) t_119 = true := combine_splitX2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitX3 t_116 t_119
private theorem c_120 : checkTwoVarTree false (-950272) (245760) (32768) (16384) (458752) (-819200) (65536) (32768) t_120 = true := combine_splitX3 (by decide) c_116 c_119
private def t_121 : TwoVarTree := .splitY2 t_115 t_120
private theorem c_121 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (458752) (-819200) (65536) (32768) t_121 = true := combine_splitY2 (by decide) c_115 c_120
private def t_122 : TwoVarTree := .splitX2 t_114 t_121
private theorem c_122 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (458752) (-819200) (65536) (32768) t_122 = true := combine_splitX2 (by decide) c_114 c_121
private def t_123 : TwoVarTree := .splitY2 t_111 t_122
private theorem c_123 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (458752) (-819200) (65536) (32768) t_123 = true := combine_splitY2 (by decide) c_111 c_122
private def t_124 : TwoVarTree := .splitY3 t_102 t_123
private theorem c_124 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (458752) (-851968) (65536) (65536) t_124 = true := combine_splitY3 (by decide) c_102 c_123
private def t_125 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨112,-12⟩ ⟨0,0⟩ ⟨7,78⟩ 4) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨128,-6⟩ ⟨0,0⟩ ⟨7,79⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,37⟩ 3)) .skip))) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,49⟩ 3)) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨40,5⟩ ⟨0,0⟩ ⟨0,24⟩ 3) .skip) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,49⟩ 4)) .skip))))
private theorem c_125 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (458752) (-851968) (65536) (65536) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (458752) (-851968) (65536) (65536) t_126 = true := combine_splitX2 (by decide) c_124 c_125

def s2_tree_23 : TwoVarTree := t_126
theorem s2_cert_23 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (458752) (-851968) (65536) (65536) s2_tree_23 = true := c_126

end DualSmale
