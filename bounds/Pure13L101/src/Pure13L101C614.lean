import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30097 : Forces 13 101 9 [1,0,0,7,0,0,3,0,5,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step117799 : Forces 13 101 11 [1,8,0,7,0,0,3,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step117800 : Forces 13 101 11 [1,8,10,7,0,0,3,0,5,0,2,4] [] Required := by
  refine priced 10000 [(435,p 0x193149325a0e4d11ca40c51852882942),(435,p 0x64c52499283933c62902946),(434,p 0x64c52499283913c62902946)] ?_
  decide +kernel

theorem step117801 : Forces 13 101 11 [1,8,0,7,10,0,3,0,5,0,2,4] [] Required := by
  refine priced 17 [(1,p 0x193149325a0e4c8314398834518828c2),(1,p 0x193149264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step117802 : Forces 13 101 11 [1,8,0,7,0,10,3,0,5,0,2,4] [] Required := by
  refine priced 9999 [(244,p 0x193149325a0e25062239482c418820c2),(976,p 0x193149264a0e25061e39482c418820c2),(243,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step117803 : Forces 13 101 11 [1,8,0,7,0,0,3,10,5,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c9a639482c518828c2),(834,p 0x3c529418c6)] ?_
  decide +kernel

theorem step117804 : Forces 13 101 11 [1,8,0,7,0,0,3,0,5,10,2,4] [] Required := by
  refine priced 10002 [(278,p 0x64c41c9a239482c518828c2),(833,p 0x54941c89e39482c418820c2),(278,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step63824 : Forces 13 101 10 [1,8,0,7,0,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step117799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117800⟩, True.intro⟩, step117801⟩, step117802⟩, True.intro⟩, step117803⟩, True.intro⟩, step117804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30098 : Forces 13 101 9 [1,8,0,7,0,0,3,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63824
  decide +kernel

theorem step30099 : Forces 13 101 9 [1,0,8,7,0,0,3,0,5,0,2,4] [] Required := by
  refine priced 9996 [(312,p 0x32629264b41c9a239481ca3162882),(313,p 0x3262924c941c89e314814a3122082),(625,p 0x325a924c941c89e294814a3122082),(312,p 0x192d49264a0e44f14a4122082)] ?_
  decide +kernel

theorem step30100 : Forces 13 101 9 [1,0,0,7,8,0,3,0,5,0,2,4] [] Required := by
  refine priced 10000 [(179,p 0x32629264b41c99062873105962882),(446,p 0x32629264941c99062873105962882),(89,p 0x32629264941c88e62873105922082),(536,p 0x3262924c941c88e62873105922082)] ?_
  decide +kernel

theorem step30101 : Forces 13 101 9 [1,0,0,7,0,8,3,0,5,0,2,4] [] Required := by
  refine priced 10002 [(294,p 0x3262925c941c4a0c4472906922082),(294,p 0x3262925c941c4a0c4472905922082),(294,p 0x3262924c941c4a0c3c72905922082),(589,p 0x3262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step30102 : Forces 13 101 9 [1,0,0,7,0,0,3,8,5,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a3934482906962882),(834,p 0x631848a1082)] ?_
  decide +kernel

theorem step30103 : Forces 13 101 9 [1,0,0,7,0,0,3,0,5,8,2,4] [] Required := by
  refine priced 50 [(2,p 0xc9683913c72905922082),(6,p 0x99283913c62904922082),(1,p 0x14a50a1082)] ?_
  decide +kernel

theorem step13854 : Forces 13 101 8 [1,0,0,7,0,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step30097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30098⟩, step30099⟩, True.intro⟩, step30100⟩, step30101⟩, True.intro⟩, step30102⟩, True.intro⟩, step30103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30104 : Forces 13 101 9 [1,0,0,0,7,0,3,0,5,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step117805 : Forces 13 101 11 [1,8,0,0,7,0,3,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step187855 : Forces 13 101 12 [1,8,10,0,7,0,3,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187856 : Forces 13 101 12 [1,8,10,11,7,0,3,0,5,0,2,4] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step187857 : Forces 13 101 12 [1,8,10,0,7,11,3,0,5,0,2,4] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step187858 : Forces 13 101 12 [1,8,10,0,7,0,3,11,5,0,2,4] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step187859 : Forces 13 101 12 [1,8,10,0,7,0,3,0,5,11,2,4] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step117806 : Forces 13 101 11 [1,8,10,0,7,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187856⟩, True.intro⟩, step187857⟩, True.intro⟩, step187858⟩, True.intro⟩, step187859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187860 : Forces 13 101 12 [1,8,0,10,7,0,3,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step275815 : Forces 13 101 13 [1,8,11,10,7,0,3,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step275816 : Forces 13 101 13 [1,8,11,10,7,12,3,0,5,0,2,4] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step275817 : Forces 13 101 13 [1,8,11,10,7,0,3,12,5,0,2,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step275818 : Forces 13 101 13 [1,8,11,10,7,0,3,0,5,12,2,4] [] Required := by
  refine collision 1 3 8 11 19 ?_
  decide +kernel

theorem step187861 : Forces 13 101 12 [1,8,11,10,7,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275816⟩, True.intro⟩, step275817⟩, True.intro⟩, step275818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187862 : Forces 13 101 12 [1,8,0,10,7,11,3,0,5,0,2,4] [] Required := by
  refine priced 10000 [(328,p 0xc98a499310712830941442083c518828c2),(164,p 0x32629254941c420c2c418820c2),(656,p 0x3262924c941c420c2c418820c2),(163,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step187863 : Forces 13 101 12 [1,8,0,10,7,0,3,11,5,0,2,4] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441883c518828c2),(277,p 0xc98a48c520628e4c831441882c518828c2),(1389,p 0x18c6)] ?_
  decide +kernel

theorem step187864 : Forces 13 101 12 [1,8,0,10,7,0,3,0,5,11,2,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step117807 : Forces 13 101 11 [1,8,0,10,7,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187861⟩, True.intro⟩, True.intro⟩, step187862⟩, True.intro⟩, step187863⟩, True.intro⟩, step187864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187865 : Forces 13 101 12 [1,8,0,0,7,10,3,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step187866 : Forces 13 101 12 [1,8,11,0,7,10,3,0,5,0,2,4] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step187867 : Forces 13 101 12 [1,8,0,11,7,10,3,0,5,0,2,4] [] Required := by
  refine priced 10000 [(328,p 0xc98a499310712830941442083c518828c2),(164,p 0x32629254941c420c2c418820c2),(656,p 0x3262924c941c420c2c418820c2),(163,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step187868 : Forces 13 101 12 [1,8,0,0,7,10,3,11,5,0,2,4] [] Required := by
  refine priced 10006 [(385,p 0xc98a48c520628e314616a29344818838c2),(1153,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step187869 : Forces 13 101 12 [1,8,0,0,7,10,3,0,5,11,2,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step117808 : Forces 13 101 11 [1,8,0,0,7,10,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187866⟩, step187867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187868⟩, True.intro⟩, step187869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117809 : Forces 13 101 11 [1,8,0,0,7,0,3,10,5,0,2,4] [] Required := by
  refine priced 33 [(2,p 0x19314918a40c51c992628f34518828c2),(1,p 0xc98a48c520992628f34518828c2)] ?_
  decide +kernel

theorem step117810 : Forces 13 101 11 [1,8,0,0,7,0,3,0,5,10,2,4] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step63825 : Forces 13 101 10 [1,8,0,0,7,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step117805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117806⟩, step117807⟩, True.intro⟩, step117808⟩, True.intro⟩, step117809⟩, True.intro⟩, step117810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30105 : Forces 13 101 9 [1,8,0,0,7,0,3,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63825
  decide +kernel

theorem step63826 : Forces 13 101 10 [1,0,8,0,7,0,3,0,5,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step187870 : Forces 13 101 12 [1,9,8,0,7,0,3,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187871 : Forces 13 101 12 [1,9,8,11,7,0,3,0,5,0,2,4] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step187872 : Forces 13 101 12 [1,9,8,0,7,11,3,0,5,0,2,4] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step187873 : Forces 13 101 12 [1,9,8,0,7,0,3,11,5,0,2,4] [] Required := by
  refine priced 9996 [(104,p 0xc98a48c520628e4c931499041872083902),(729,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step187874 : Forces 13 101 12 [1,9,8,0,7,0,3,0,5,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117811 : Forces 13 101 11 [1,9,8,0,7,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187871⟩, True.intro⟩, step187872⟩, True.intro⟩, step187873⟩, True.intro⟩, step187874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63827 : Forces 13 101 10 [1,9,8,0,7,0,3,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117811
  decide +kernel

theorem step63828 : Forces 13 101 10 [1,0,8,9,7,0,3,0,5,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step63829 : Forces 13 101 10 [1,0,8,0,7,9,3,0,5,0,2,4] [] Required := by
  refine priced 10002 [(313,p 0x193149325a0e250612828f1c83162882),(468,p 0xc98a493250712830f1483122082),(625,p 0xc98a493250710830b14830e1882)] ?_
  decide +kernel

theorem step63830 : Forces 13 101 10 [1,0,8,0,7,0,3,9,5,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63831 : Forces 13 101 10 [1,0,8,0,7,0,3,0,5,9,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30106 : Forces 13 101 9 [1,0,8,0,7,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step63826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63827⟩, True.intro⟩, step63828⟩, True.intro⟩, step63829⟩, True.intro⟩, step63830⟩, True.intro⟩, step63831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30107 : Forces 13 101 9 [1,0,0,8,7,0,3,0,5,0,2,4] [] Required := by
  refine priced 84 [(6,p 0x32629264b41c99062873107962882),(2,p 0x3262924c941c78e62873105922082),(1,p 0x3262924c941c78e628631048e1882)] ?_
  decide +kernel

theorem step30108 : Forces 13 101 9 [1,0,0,0,7,8,3,0,5,0,2,4] [] Required := by
  refine priced 9998 [(227,p 0x32629264c41c620c29052679e3882),(152,p 0x193149264a0e25061e58e1882),(757,p 0x193149264a0e21061e58e1882),(152,p 0x193149264a0e21061648e1882),(1439,p 0x38a1082)] ?_
  decide +kernel

theorem step30109 : Forces 13 101 9 [1,0,0,0,7,0,3,8,5,0,2,4] [] Required := by
  refine priced 9997 [(476,p 0x326292314818a39324c51e6962882),(476,p 0x19314918a41320c51e5962882),(238,p 0x34631438a1082),(715,p 0x38a1082)] ?_
  decide +kernel

theorem step30110 : Forces 13 101 9 [1,0,0,0,7,0,3,0,5,8,2,4] [] Required := by
  refine priced 10000 [(357,p 0xc9883911cc51e5962882),(714,p 0x992838f1cc51e58e1882),(1072,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step13855 : Forces 13 101 8 [1,0,0,0,7,0,3,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step30104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30105⟩, step30106⟩, step30107⟩, True.intro⟩, step30108⟩, True.intro⟩, step30109⟩, True.intro⟩, step30110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13856 : Forces 13 101 8 [1,0,0,0,0,7,3,0,5,0,2,4] [] Required := by
  refine priced 10002 [(729,p 0x64c524992838941889e5922082),(209,p 0x64c524992838941879a4922082),(104,p 0x64c524992838841879a4922082),(208,p 0x64c52499283884187964922082),(417,p 0x64c524992838841879648e1882),(104,p 0x529438a1082)] ?_
  decide +kernel

theorem step13857 : Forces 13 101 8 [1,0,0,0,0,0,3,7,5,0,2,4] [] Required := by
  refine priced 10001 [(206,p 0x64c524629031472699e5962882),(103,p 0x64c52462902d472689e5962882),(413,p 0x32629231482689e5962882),(206,p 0x32629231482689e5922082),(103,p 0x3262922d482689a5922082),(206,p 0x2259248e1882)] ?_
  decide +kernel

theorem step13858 : Forces 13 101 8 [1,0,0,0,0,0,3,0,5,7,2,4] [] Required := by
  refine priced 18 [(1,p 0x1925072689e5962882),(1,p 0x1325072279a4922082),(1,p 0x1321071e69638e1882)] ?_
  decide +kernel

theorem step2696 : Forces 13 101 6 [1,0,0,0,0,0,3,0,0,5,2,4] [] Required := by
  refine priced 10000 [(269,p 0x65931072a8a27962882),(180,p 0x65931072289e6962882),(958,p 0x5d121071e69648e1882),(120,p 0x55121071e69648a1082),(120,p 0x55121071e59638a1082),(359,p 0x55121071e59238a1082),(689,p 0x21081a59238a1082)] ?_
  decide +kernel

theorem step878 : Forces 13 101 5 [1,0,0,0,0,0,0,3,0,0,2,0] [4] Required := by
  refine priced 18 [(1,p 0xc98c59964c4a09a689e5962882),(1,p 0xc98c5996494a09a279a4922082),(1,p 0xc98c5994c94a089e69638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step6623 : Forces 13 101 7 [1,4,0,0,0,0,0,3,0,0,2,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb262504d344f2c518828c2),(1,p 0x64c62ccb24a504d13cd24418820c2),(1,p 0x64c62cca64a5044f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step6624 : Forces 13 101 7 [1,4,6,0,0,0,0,3,0,0,2,0] [] Required := by
  refine priced 10002 [(411,p 0x32631665931282a9a268c41852082902),(222,p 0x3263166593128269a268c41852082902),(126,p 0x3263166592d28268a268a41852082902),(159,p 0x3263166572928268a258a41852082902),(601,p 0xc98c5994c94a08a26922106),(32,p 0xc98c5994c94a089a5922106),(31,p 0x3263165494a489a294a),(665,p 0x6318)] ?_
  decide +kernel

theorem step6625 : Forces 13 101 7 [1,4,0,6,0,0,0,3,0,0,2,0] [] Required := by
  refine priced 10001 [(148,p 0x32631665931282e9a2414834618830c2),(503,p 0x32631665931282e9a2414834518828c2),(296,p 0x32631665729282289a314824418820c2),(236,p 0x32631665525282289a294824418820c2),(60,p 0x3263162d4a1e318c),(59,p 0xc630318c)] ?_
  decide +kernel

theorem step6626 : Forces 13 101 7 [1,4,0,0,6,0,0,3,0,0,2,0] [] Required := by
  refine priced 10000 [(833,p 0x326316659312826990628f2c518828c2),(834,p 0x32631665325282278c628b1c318818c2),(3333,p 0x6318)] ?_
  decide +kernel

theorem step6627 : Forces 13 101 7 [1,4,0,0,0,6,0,3,0,0,2,0] [] Required := by
  refine priced 9998 [(145,p 0x32631665931282e49cc45134618830c2),(145,p 0x32631665931282649cc44f34518828c2),(145,p 0x3263166592d282649cc44d2c418820c2),(579,p 0x3263166592d282641cc44d2c418820c2),(435,p 0x32631665325282241cc34b24318818c2)] ?_
  decide +kernel

theorem step6628 : Forces 13 101 7 [1,4,0,0,0,0,6,3,0,0,2,0] [] Required := by
  refine priced 13 [(1,p 0x326316659312816939345134518828c2),(1,p 0x64c62cb92948f2c91c318818c2)] ?_
  decide +kernel

theorem step6629 : Forces 13 101 7 [1,4,0,0,0,0,0,3,6,0,2,0] [] Required := by
  refine priced 10001 [(857,p 0x32631664c52462904d344f2c518828c2),(286,p 0x32631664c5245a904d344b24418820c2)] ?_
  decide +kernel

theorem step6630 : Forces 13 101 7 [1,4,0,0,0,0,0,3,0,6,2,0] [] Required := by
  refine priced 9999 [(476,p 0x326316318a3262505d344f34518828c2),(476,p 0x326316318a325a504513cd24418820c2),(477,p 0x326316318a264a5044f34b1c318818c2),(952,p 0xc98c58c62879a59218c6)] ?_
  decide +kernel

theorem step13859 : Forces 13 101 8 [1,4,0,0,0,0,0,3,0,0,2,6] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step13860 : Forces 13 101 8 [1,4,7,0,0,0,0,3,0,0,2,6] [] Required := by
  refine priced 10004 [(556,p 0x6593128269a268c41852082902),(555,p 0x65325282289a58841842082102),(1667,p 0x5d32528226962108),(1111,p 0x318c)] ?_
  decide +kernel

theorem step63832 : Forces 13 101 10 [1,4,0,7,0,0,0,3,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step63833 : Forces 13 101 10 [1,4,9,7,0,0,0,3,0,0,2,6] [] Required := by
  refine priced 10001 [(411,p 0x32c9894154d118a40c51852882942),(222,p 0x32c9894134d118a40c51852882942),(126,p 0x32c96941345118a40a51852882942),(159,p 0x32b94941345114a40a51852882942),(601,p 0x194c94a08a2314a),(32,p 0x194c94a089a294a),(31,p 0x5494a489a294a)] ?_
  decide +kernel

theorem step63834 : Forces 13 101 10 [1,4,0,7,9,0,0,3,0,0,2,6] [] Required := by
  refine priced 10005 [(152,p 0x32c9894174c8314418834618830c2),(454,p 0x32c9894134c831439882c518828c2),(455,p 0x32c96941344831439882c518828c2),(303,p 0x2d4a1e318c)] ?_
  decide +kernel

theorem step117812 : Forces 13 101 11 [1,4,0,7,0,9,0,3,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117813 : Forces 13 101 11 [1,4,10,7,0,9,0,3,0,0,2,6] [] Required := by
  refine priced 10000 [(588,p 0x1964c4a0992730f1ca40c51852882942),(588,p 0x32b92941320e61a3148),(589,p 0x32992941120e61a2948)] ?_
  decide +kernel

theorem step117814 : Forces 13 101 11 [1,4,0,7,10,9,0,3,0,0,2,6] [] Required := by
  refine priced 10000 [(333,p 0x1964c4a0b92730839441c834518828c2),(667,p 0x1964c4a0990730839441c834518828c2)] ?_
  decide +kernel

theorem step187875 : Forces 13 101 12 [1,4,0,7,0,9,10,3,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step187876 : Forces 13 101 12 [1,4,11,7,0,9,10,3,0,0,2,6] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step187877 : Forces 13 101 12 [1,4,0,7,11,9,10,3,0,0,2,6] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step187878 : Forces 13 101 12 [1,4,0,7,0,9,10,3,11,0,2,6] [] Required := by
  refine priced 9999 [(208,p 0x64c52462902d472239482c518828c2),(625,p 0x32629231482239482c518828c2),(417,p 0x192d491a314824418820c2)] ?_
  decide +kernel

theorem step187879 : Forces 13 101 12 [1,4,0,7,0,9,10,3,0,11,2,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step117815 : Forces 13 101 11 [1,4,0,7,0,9,10,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step187875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187876⟩, True.intro⟩, step187877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187878⟩, step187879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117816 : Forces 13 101 11 [1,4,0,7,0,9,0,3,10,0,2,6] [] Required := by
  refine priced 9999 [(833,p 0x19314918a41324e62239482c518828c2),(139,p 0x19314916a41320e61a314824418820c2),(278,p 0xc96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step187880 : Forces 13 101 12 [1,4,0,7,0,9,0,3,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187881 : Forces 13 101 12 [1,4,11,7,0,9,0,3,0,10,2,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step187882 : Forces 13 101 12 [1,4,0,7,11,9,0,3,0,10,2,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step361374 : Forces 13 101 14 [1,4,0,7,0,9,11,3,0,10,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361375 : Forces 13 101 14 [1,4,13,7,0,9,11,3,0,10,2,6] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step361376 : Forces 13 101 14 [1,4,0,7,13,9,11,3,0,10,2,6] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step361377 : Forces 13 101 14 [1,4,0,7,0,9,11,3,13,10,2,6] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step275819 : Forces 13 101 13 [1,4,0,7,0,9,11,3,0,10,2,6] [] Required := by
  refine splitGap ?_ step361374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361375⟩, True.intro⟩, step361376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187883 : Forces 13 101 12 [1,4,0,7,0,9,11,3,0,10,2,6] [] Required := by
  refine advance 9 11 ?_ step275819
  decide +kernel

theorem step187884 : Forces 13 101 12 [1,4,0,7,0,9,0,3,11,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117817 : Forces 13 101 11 [1,4,0,7,0,9,0,3,0,10,2,6] [] Required := by
  refine splitGap ?_ step187880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187881⟩, True.intro⟩, step187882⟩, True.intro⟩, step187883⟩, True.intro⟩, step187884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63835 : Forces 13 101 10 [1,4,0,7,0,9,0,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step117812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117813⟩, True.intro⟩, step117814⟩, True.intro⟩, step117815⟩, True.intro⟩, step117816⟩, step117817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117818 : Forces 13 101 11 [1,4,0,7,0,0,9,3,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step117819 : Forces 13 101 11 [1,4,10,7,0,0,9,3,0,0,2,6] [] Required := by
  refine priced 50 [(1,p 0x1964c4a05a4e4cf1ca40a51852882942),(2,p 0x65725281293913452902946),(7,p 0x65325281293913452902946),(2,p 0x32992940949c8962948),(1,p 0x5c94a4294a)] ?_
  decide +kernel

theorem step117820 : Forces 13 101 11 [1,4,0,7,10,0,9,3,0,0,2,6] [] Required := by
  refine priced 10003 [(217,p 0x1964c4a05a4e4c8314418834518828c2),(435,p 0x1964c4a0524e4c8314418834518828c2),(218,p 0x1964c4a0524e44831439882c518828c2),(217,p 0x653252822318a24418820c2),(217,p 0x16a50631818c6)] ?_
  decide +kernel

theorem step187885 : Forces 13 101 12 [1,4,0,7,0,10,9,3,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step187886 : Forces 13 101 12 [1,4,11,7,0,10,9,3,0,0,2,6] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step187887 : Forces 13 101 12 [1,4,0,7,11,10,9,3,0,0,2,6] [] Required := by
  refine priced 10004 [(870,p 0x32c98940a49c4a4c34518828c2),(217,p 0xca64a5024418820c2),(652,p 0x5294)] ?_
  decide +kernel

theorem step187888 : Forces 13 101 12 [1,4,0,7,0,10,9,3,11,0,2,6] [] Required := by
  refine priced 9997 [(833,p 0x64c5246290314722414834518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step187889 : Forces 13 101 12 [1,4,0,7,0,10,9,3,0,11,2,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step117821 : Forces 13 101 11 [1,4,0,7,0,10,9,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step187885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187886⟩, True.intro⟩, step187887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187888⟩, step187889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117822 : Forces 13 101 11 [1,4,0,7,0,0,9,3,10,0,2,6] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c9a2414834518828c2),(834,p 0x631818c6)] ?_
  decide +kernel

theorem step117823 : Forces 13 101 11 [1,4,0,7,0,0,9,3,0,10,2,6] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step63836 : Forces 13 101 10 [1,4,0,7,0,0,9,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step117818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117819⟩, True.intro⟩, step117820⟩, step117821⟩, True.intro⟩, True.intro⟩, step117822⟩, step117823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63837 : Forces 13 101 10 [1,4,0,7,0,0,0,3,9,0,2,6] [] Required := by
  refine priced 9997 [(816,p 0x3262923148269a239482c518828c2),(204,p 0x3262922d482699e31482c418820c2),(204,p 0x192d492689a294824418820c2),(205,p 0x1e318c)] ?_
  decide +kernel

theorem step117824 : Forces 13 101 11 [1,4,0,7,0,0,0,3,0,9,2,6] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step117825 : Forces 13 101 11 [1,4,10,7,0,0,0,3,0,9,2,6] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step117826 : Forces 13 101 11 [1,4,0,7,10,0,0,3,0,9,2,6] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step275820 : Forces 13 101 13 [1,4,0,7,0,10,0,3,0,9,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step275821 : Forces 13 101 13 [1,4,12,7,0,10,0,3,0,9,2,6] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step361378 : Forces 13 101 14 [1,4,0,7,12,10,0,3,0,9,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step361379 : Forces 13 101 14 [1,4,13,7,12,10,0,3,0,9,2,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step410121 : Forces 13 101 15 [1,4,0,7,12,10,13,3,0,9,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step410122 : Forces 13 101 15 [1,4,14,7,12,10,13,3,0,9,2,6] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step410123 : Forces 13 101 15 [1,4,0,7,12,10,13,3,14,9,2,6] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step361380 : Forces 13 101 14 [1,4,0,7,12,10,13,3,0,9,2,6] [] Required := by
  refine splitGap ?_ step410121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361381 : Forces 13 101 14 [1,4,0,7,12,10,0,3,13,9,2,6] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step275822 : Forces 13 101 13 [1,4,0,7,12,10,0,3,0,9,2,6] [] Required := by
  refine splitGap ?_ step361378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361380⟩, True.intro⟩, step361381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361382 : Forces 13 101 14 [1,4,0,7,0,10,12,3,0,9,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361383 : Forces 13 101 14 [1,4,13,7,0,10,12,3,0,9,2,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step410124 : Forces 13 101 15 [1,4,0,7,13,10,12,3,0,9,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step410125 : Forces 13 101 15 [1,4,14,7,13,10,12,3,0,9,2,6] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step410126 : Forces 13 101 15 [1,4,0,7,13,10,12,3,14,9,2,6] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step361384 : Forces 13 101 14 [1,4,0,7,13,10,12,3,0,9,2,6] [] Required := by
  refine splitGap ?_ step410124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361385 : Forces 13 101 14 [1,4,0,7,0,10,12,3,13,9,2,6] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step275823 : Forces 13 101 13 [1,4,0,7,0,10,12,3,0,9,2,6] [] Required := by
  refine splitGap ?_ step361382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361383⟩, True.intro⟩, step361384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275824 : Forces 13 101 13 [1,4,0,7,0,10,0,3,12,9,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187890 : Forces 13 101 12 [1,4,0,7,0,10,0,3,0,9,2,6] [] Required := by
  refine splitGap ?_ step275820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275821⟩, True.intro⟩, step275822⟩, True.intro⟩, step275823⟩, True.intro⟩, step275824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117827 : Forces 13 101 11 [1,4,0,7,0,10,0,3,0,9,2,6] [] Required := by
  refine advance 9 11 ?_ step187890
  decide +kernel

theorem step117828 : Forces 13 101 11 [1,4,0,7,0,0,10,3,0,9,2,6] [] Required := by
  refine priced 10002 [(698,p 0xc98940b49c9a239482c518828c2),(232,p 0xb96940949c89a294824418820c2),(2326,p 0x34529418c6),(465,p 0x318c)] ?_
  decide +kernel

theorem step117829 : Forces 13 101 11 [1,4,0,7,0,0,0,3,10,9,2,6] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step63838 : Forces 13 101 10 [1,4,0,7,0,0,0,3,0,9,2,6] [] Required := by
  refine splitGap ?_ step117824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117825⟩, True.intro⟩, step117826⟩, step117827⟩, step117828⟩, True.intro⟩, step117829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30111 : Forces 13 101 9 [1,4,0,7,0,0,0,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step63832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63833⟩, True.intro⟩, step63834⟩, step63835⟩, step63836⟩, True.intro⟩, step63837⟩, step63838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13861 : Forces 13 101 8 [1,4,0,7,0,0,0,3,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step30111
  decide +kernel

end Pure13L101
