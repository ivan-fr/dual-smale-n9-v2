import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨35,-75⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨55,-117⟩ ⟨0,0⟩ 3)) .skip))))))))
private theorem c_0 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-851968) (458752) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_1 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-851968) (425984) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨128,0⟩ ⟨84,-97⟩ ⟨0,0⟩ 5) (.leaf ⟨83,94⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_2 : checkTwoVarTree true (753664) (540672) (32768) (16384) (-851968) (425984) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨112,2⟩ ⟨78,-103⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨75,-104⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨112,0⟩ ⟨89,-120⟩ ⟨0,0⟩ 4)))) (.splitY2 (.leaf ⟨64,0⟩ ⟨41,-49⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨81,-99⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨79,-101⟩ ⟨0,0⟩ 3))
private theorem c_3 : checkTwoVarTree true (753664) (573440) (32768) (16384) (-851968) (425984) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (753664) (557056) (32768) (32768) (-851968) (425984) (65536) (32768) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-851968) (425984) (65536) (32768) t_5 = true := combine_splitX2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,2⟩ ⟨73,-109⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨57,94⟩ ⟨128,-6⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨36,105⟩ ⟨128,24⟩ ⟨0,0⟩ 6))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_6 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-851968) (425984) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨29,-57⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨112,-4⟩ ⟨53,-115⟩ ⟨0,0⟩ 4)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨65,-110⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨31,102⟩ ⟨144,26⟩ ⟨0,0⟩ 6))) (.splitY3 (.leaf ⟨128,0⟩ ⟨64,-111⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨37,73⟩ ⟨128,8⟩ ⟨0,0⟩ 4))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_7 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-851968) (425984) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-851968) (425984) (65536) (32768) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨74,-105⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨112,16⟩ ⟨110,-121⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨54,71⟩ ⟨128,-6⟩ ⟨0,0⟩ 6) (.splitX3 .skip (.leaf ⟨48,12⟩ ⟨60,-53⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨32,0⟩ ⟨20,-25⟩ ⟨0,0⟩ 4) (.leaf ⟨48,13⟩ ⟨70,-66⟩ ⟨0,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨76,-103⟩ ⟨0,0⟩ 2))
private theorem c_9 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-851968) (425984) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨24,31⟩ ⟨64,-6⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨48,-4⟩ ⟨37,-76⟩ ⟨0,0⟩ 3)) (.leaf ⟨25,27⟩ ⟨68,-14⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨80,-8⟩ ⟨70,-139⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨29,66⟩ ⟨128,6⟩ ⟨0,0⟩ 3) (.leaf ⟨19,39⟩ ⟨162,32⟩ ⟨1,0⟩ 4)) (.leaf ⟨80,0⟩ ⟨110,-139⟩ ⟨0,0⟩ 3)))) (.leaf ⟨9,14⟩ ⟨32,0⟩ ⟨0,0⟩ 4))
private theorem c_10 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-884736) (425984) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨73,-105⟩ ⟨0,0⟩ 2)
private theorem c_11 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-819200) (425984) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-851968) (425984) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-851968) (425984) (65536) (32768) t_13 = true := combine_splitY2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitX2 t_8 t_13
private theorem c_14 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-851968) (425984) (65536) (32768) t_14 = true := combine_splitX2 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitY2 t_5 t_14
private theorem c_15 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-851968) (425984) (65536) (32768) t_15 = true := combine_splitY2 (by decide) c_5 c_14
private def t_16 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨48,-2⟩ ⟨45,-65⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨96,-4⟩ ⟨107,-149⟩ ⟨0,0⟩ 4)) .skip)))))
private theorem c_16 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-884736) (491520) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨18,44⟩ ⟨152,24⟩ ⟨1,0⟩ 5)))))) .skip)
private theorem c_17 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-884736) (491520) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨34,73⟩ ⟨128,20⟩ ⟨0,0⟩ 8))) .skip) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨43,66⟩ ⟨162,10⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨24,44⟩ ⟨194,40⟩ ⟨1,0⟩ 3)))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨30,35⟩ ⟨194,8⟩ ⟨1,0⟩ 3)) (.leaf ⟨12,27⟩ ⟨67,12⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨23,50⟩ ⟨128,24⟩ ⟨0,0⟩ 6)))))
private theorem c_18 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-884736) (491520) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨96,-4⟩ ⟨89,-153⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨30,33⟩ ⟨212,8⟩ ⟨1,0⟩ 5)))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨23,54⟩ ⟨120,-2⟩ ⟨0,0⟩ 5)) (.leaf ⟨27,65⟩ ⟨152,26⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨21,35⟩ ⟨176,16⟩ ⟨1,0⟩ 5) (.leaf ⟨19,37⟩ ⟨200,40⟩ ⟨1,0⟩ 3)))))
private theorem c_19 : checkTwoVarTree true (737280) (638976) (16384) (16384) (-884736) (491520) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,13⟩ ⟨32,0⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 .skip (.leaf ⟨20,31⟩ ⟨214,26⟩ ⟨1,0⟩ 4)) (.leaf ⟨22,49⟩ ⟨140,8⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨10,17⟩ ⟨54,-2⟩ ⟨0,0⟩ 7) (.leaf ⟨29,33⟩ ⟨142,-14⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨20,28⟩ ⟨218,28⟩ ⟨1,0⟩ 2)) (.leaf ⟨20,35⟩ ⟨218,64⟩ ⟨1,0⟩ 3))))
private theorem c_20 : checkTwoVarTree true (770048) (638976) (16384) (16384) (-884736) (491520) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-884736) (491520) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_18 t_21
private theorem c_22 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-884736) (491520) (32768) (32768) t_22 = true := combine_splitY2 (by decide) c_18 c_21
private def t_23 : TwoVarTree := .splitX2 t_17 t_22
private theorem c_23 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-884736) (491520) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_17 c_22
private def t_24 : TwoVarTree := .splitY2 t_16 t_23
private theorem c_24 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-884736) (491520) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_16 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨49,-71⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitY2 (.leaf ⟨128,0⟩ ⟨47,-70⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨90,105⟩ ⟨144,-20⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨112,0⟩ ⟨71,-107⟩ ⟨0,0⟩ 3))))))
private theorem c_25 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-819200) (491520) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨79,-101⟩ ⟨0,0⟩ 4)) (.leaf ⟨32,0⟩ ⟨21,-24⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨128,0⟩ ⟨77,-102⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨41,-49⟩ ⟨0,0⟩ 2)))
private theorem c_26 : checkTwoVarTree true (753664) (557056) (32768) (32768) (-819200) (491520) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-819200) (491520) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨21,-37⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨46,113⟩ ⟨130,16⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨53,106⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.splitY2 (.splitY3 (.leaf ⟨48,101⟩ ⟨128,16⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨70,-107⟩ ⟨0,0⟩ 6)) (.leaf ⟨55,106⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_28 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-819200) (491520) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨60,-113⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨112,10⟩ ⟨85,-113⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨65,107⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨112,8⟩ ⟨87,-130⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨128,0⟩ ⟨67,-109⟩ ⟨0,0⟩ 3) (.leaf ⟨54,73⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_29 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-819200) (491520) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-819200) (491520) (32768) (32768) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨75,-104⟩ ⟨0,0⟩ 3) (.leaf ⟨10,0⟩ ⟨15,-19⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨30,57⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨4,6⟩ ⟨24,1⟩ ⟨0,0⟩ 3)))
private theorem c_31 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-819200) (491520) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-819200) (491520) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY2 t_27 t_32
private theorem c_33 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-819200) (491520) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_27 c_32
private def t_34 : TwoVarTree := .splitX3 t_24 t_33
private theorem c_34 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-851968) (491520) (65536) (32768) t_34 = true := combine_splitX3 (by decide) c_24 c_33
private def t_35 : TwoVarTree := .splitY3 t_15 t_34
private theorem c_35 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-851968) (458752) (65536) (65536) t_35 = true := combine_splitY3 (by decide) c_15 c_34
private def t_36 : TwoVarTree := .splitX2 t_0 t_35
private theorem c_36 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-851968) (458752) (65536) (65536) t_36 = true := combine_splitX2 (by decide) c_0 c_35

def s3_tree_225 : TwoVarTree := t_36
theorem s3_cert_225 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-851968) (458752) (65536) (65536) s3_tree_225 = true := c_36

end DualSmale
