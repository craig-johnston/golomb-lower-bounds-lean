import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36520 : Forces 13 101 9 [1,0,0,0,3,0,5,0,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step137370 : Forces 13 101 11 [1,8,0,0,3,0,5,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step214018 : Forces 13 101 12 [1,8,10,0,3,0,5,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step306546 : Forces 13 101 13 [1,8,10,11,3,0,5,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step306547 : Forces 13 101 13 [1,8,10,11,3,12,5,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step306548 : Forces 13 101 13 [1,8,10,11,3,0,5,12,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step306549 : Forces 13 101 13 [1,8,10,11,3,0,5,0,7,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step214019 : Forces 13 101 12 [1,8,10,11,3,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step306546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306547⟩, True.intro⟩, step306548⟩, True.intro⟩, step306549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214020 : Forces 13 101 12 [1,8,10,0,3,11,5,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step214021 : Forces 13 101 12 [1,8,10,0,3,0,5,11,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step214022 : Forces 13 101 12 [1,8,10,0,3,0,5,0,7,11,4,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step137371 : Forces 13 101 11 [1,8,10,0,3,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step214018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214019⟩, True.intro⟩, step214020⟩, True.intro⟩, step214021⟩, True.intro⟩, step214022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214023 : Forces 13 101 12 [1,8,0,10,3,0,5,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step306550 : Forces 13 101 13 [1,8,11,10,3,0,5,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step306551 : Forces 13 101 13 [1,8,11,10,3,12,5,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step306552 : Forces 13 101 13 [1,8,11,10,3,0,5,12,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step306553 : Forces 13 101 13 [1,8,11,10,3,0,5,0,7,12,4,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step214024 : Forces 13 101 12 [1,8,11,10,3,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step306550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306551⟩, True.intro⟩, step306552⟩, True.intro⟩, step306553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306554 : Forces 13 101 13 [1,8,0,10,3,11,5,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step306555 : Forces 13 101 13 [1,8,12,10,3,11,5,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step306556 : Forces 13 101 13 [1,8,0,10,3,11,5,12,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step306557 : Forces 13 101 13 [1,8,0,10,3,11,5,0,7,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step214025 : Forces 13 101 12 [1,8,0,10,3,11,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step306554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306556⟩, True.intro⟩, step306557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306558 : Forces 13 101 13 [1,8,0,10,3,0,5,11,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step419567 : Forces 13 101 15 [1,8,12,10,3,0,5,11,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step419568 : Forces 13 101 15 [1,8,12,10,3,14,5,11,7,0,4,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step419569 : Forces 13 101 15 [1,8,12,10,3,0,5,11,7,14,4,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step379231 : Forces 13 101 14 [1,8,12,10,3,0,5,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step419567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306559 : Forces 13 101 13 [1,8,12,10,3,0,5,11,7,0,4,2] [] Required := by
  refine advance 3 5 ?_ step379231
  decide +kernel

theorem step306560 : Forces 13 101 13 [1,8,0,10,3,12,5,11,7,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520528e3c518828c2),(1,p 0x3262922c318818c2)] ?_
  decide +kernel

theorem step306561 : Forces 13 101 13 [1,8,0,10,3,0,5,11,7,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step214026 : Forces 13 101 12 [1,8,0,10,3,0,5,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step306558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306559⟩, True.intro⟩, True.intro⟩, step306560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306562 : Forces 13 101 13 [1,8,0,10,3,0,5,0,7,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step306563 : Forces 13 101 13 [1,8,12,10,3,0,5,0,7,11,4,2] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step306564 : Forces 13 101 13 [1,8,0,10,3,12,5,0,7,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step306565 : Forces 13 101 13 [1,8,0,10,3,0,5,12,7,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step214027 : Forces 13 101 12 [1,8,0,10,3,0,5,0,7,11,4,2] [] Required := by
  refine splitGap ?_ step306562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306563⟩, True.intro⟩, True.intro⟩, step306564⟩, True.intro⟩, step306565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137372 : Forces 13 101 11 [1,8,0,10,3,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step214023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214024⟩, True.intro⟩, True.intro⟩, step214025⟩, True.intro⟩, step214026⟩, True.intro⟩, step214027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214028 : Forces 13 101 12 [1,8,0,0,3,10,5,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step306566 : Forces 13 101 13 [1,8,11,0,3,10,5,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step306567 : Forces 13 101 13 [1,8,11,12,3,10,5,0,7,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step306568 : Forces 13 101 13 [1,8,11,0,3,10,5,12,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step306569 : Forces 13 101 13 [1,8,11,0,3,10,5,0,7,12,4,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step214029 : Forces 13 101 12 [1,8,11,0,3,10,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step306566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306568⟩, True.intro⟩, step306569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306570 : Forces 13 101 13 [1,8,0,11,3,10,5,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step306571 : Forces 13 101 13 [1,8,12,11,3,10,5,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step306572 : Forces 13 101 13 [1,8,0,11,3,10,5,12,7,0,4,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step306573 : Forces 13 101 13 [1,8,0,11,3,10,5,0,7,12,4,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step214030 : Forces 13 101 12 [1,8,0,11,3,10,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step306570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306572⟩, True.intro⟩, step306573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214031 : Forces 13 101 12 [1,8,0,0,3,10,5,11,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step214032 : Forces 13 101 12 [1,8,0,0,3,10,5,0,7,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step137373 : Forces 13 101 11 [1,8,0,0,3,10,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step214028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214029⟩, step214030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214031⟩, True.intro⟩, step214032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214033 : Forces 13 101 12 [1,8,0,0,3,0,5,10,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step306574 : Forces 13 101 13 [1,8,11,0,3,0,5,10,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306575 : Forces 13 101 13 [1,8,11,12,3,0,5,10,7,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step306576 : Forces 13 101 13 [1,8,11,0,3,12,5,10,7,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step306577 : Forces 13 101 13 [1,8,11,0,3,0,5,10,7,12,4,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step214034 : Forces 13 101 12 [1,8,11,0,3,0,5,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step306574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306575⟩, True.intro⟩, step306576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214035 : Forces 13 101 12 [1,8,0,11,3,0,5,10,7,0,4,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c9314398834518828c2)] ?_
  decide +kernel

theorem step214036 : Forces 13 101 12 [1,8,0,0,3,11,5,10,7,0,4,2] [] Required := by
  refine priced 9999 [(286,p 0x326292314818a3913c518828c2),(285,p 0x326292314818a38f34518828c2),(286,p 0x326292314816a38f34518828c2)] ?_
  decide +kernel

theorem step214037 : Forces 13 101 12 [1,8,0,0,3,0,5,10,7,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step137374 : Forces 13 101 11 [1,8,0,0,3,0,5,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step214033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214034⟩, step214035⟩, True.intro⟩, step214036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214038 : Forces 13 101 12 [1,8,0,0,3,0,5,0,7,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step214039 : Forces 13 101 12 [1,8,11,0,3,0,5,0,7,10,4,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e3c731458a41842082102),(1,p 0x990838f1cc5162106),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step214040 : Forces 13 101 12 [1,8,0,11,3,0,5,0,7,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step214041 : Forces 13 101 12 [1,8,0,0,3,11,5,0,7,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step214042 : Forces 13 101 12 [1,8,0,0,3,0,5,11,7,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step137375 : Forces 13 101 11 [1,8,0,0,3,0,5,0,7,10,4,2] [] Required := by
  refine splitGap ?_ step214038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214039⟩, step214040⟩, True.intro⟩, step214041⟩, True.intro⟩, step214042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77219 : Forces 13 101 10 [1,8,0,0,3,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step137370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137371⟩, step137372⟩, True.intro⟩, step137373⟩, True.intro⟩, step137374⟩, True.intro⟩, step137375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36521 : Forces 13 101 9 [1,8,0,0,3,0,5,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step77219
  decide +kernel

theorem step77220 : Forces 13 101 10 [1,0,8,0,3,0,5,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step214043 : Forces 13 101 12 [1,9,8,0,3,0,5,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step214044 : Forces 13 101 12 [1,9,8,11,3,0,5,0,7,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step306578 : Forces 13 101 13 [1,9,8,0,3,11,5,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step306579 : Forces 13 101 13 [1,9,8,12,3,11,5,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step306580 : Forces 13 101 13 [1,9,8,0,3,11,5,12,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step306581 : Forces 13 101 13 [1,9,8,0,3,11,5,0,7,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step214045 : Forces 13 101 12 [1,9,8,0,3,11,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step306578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306580⟩, True.intro⟩, step306581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214046 : Forces 13 101 12 [1,9,8,0,3,0,5,11,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step214047 : Forces 13 101 12 [1,9,8,0,3,0,5,0,7,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step137376 : Forces 13 101 11 [1,9,8,0,3,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step214043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214044⟩, True.intro⟩, step214045⟩, True.intro⟩, step214046⟩, True.intro⟩, step214047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77221 : Forces 13 101 10 [1,9,8,0,3,0,5,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137376
  decide +kernel

theorem step77222 : Forces 13 101 10 [1,0,8,9,3,0,5,0,7,0,4,2] [] Required := by
  refine priced 10004 [(89,p 0x19314932520e4c9314498820c31e3882),(655,p 0x19314932520e448314398818c3162882),(89,p 0x1931492a4a0e448314398818c3162882),(323,p 0xc98a49325071e398a18c4162882),(200,p 0x21080a1082)] ?_
  decide +kernel

theorem step137377 : Forces 13 101 11 [1,0,8,0,3,9,5,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step379232 : Forces 13 101 14 [1,10,8,0,3,9,5,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step379233 : Forces 13 101 14 [1,10,8,13,3,9,5,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step379234 : Forces 13 101 14 [1,10,8,0,3,9,5,13,7,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step379235 : Forces 13 101 14 [1,10,8,0,3,9,5,0,7,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step306582 : Forces 13 101 13 [1,10,8,0,3,9,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step379232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379234⟩, True.intro⟩, step379235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214048 : Forces 13 101 12 [1,10,8,0,3,9,5,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306582
  decide +kernel

theorem step137378 : Forces 13 101 11 [1,10,8,0,3,9,5,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step214048
  decide +kernel

theorem step137379 : Forces 13 101 11 [1,0,8,10,3,9,5,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step137380 : Forces 13 101 11 [1,0,8,0,3,9,5,10,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step137381 : Forces 13 101 11 [1,0,8,0,3,9,5,0,7,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step77223 : Forces 13 101 10 [1,0,8,0,3,9,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step137377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137378⟩, True.intro⟩, step137379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137380⟩, True.intro⟩, step137381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77224 : Forces 13 101 10 [1,0,8,0,3,0,5,9,7,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step77225 : Forces 13 101 10 [1,0,8,0,3,0,5,0,7,9,4,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36522 : Forces 13 101 9 [1,0,8,0,3,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step77220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77221⟩, True.intro⟩, step77222⟩, True.intro⟩, step77223⟩, True.intro⟩, step77224⟩, True.intro⟩, step77225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77226 : Forces 13 101 10 [1,0,0,8,3,0,5,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step306583 : Forces 13 101 13 [1,9,0,8,3,0,5,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step306584 : Forces 13 101 13 [1,9,12,8,3,0,5,0,7,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step306585 : Forces 13 101 13 [1,9,0,8,3,12,5,0,7,0,4,2] [] Required := by
  refine priced 9999 [(451,p 0xc98a499310712830941442083c618830c2),(75,p 0x64c524a928388418420a34518828c2),(677,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step306586 : Forces 13 101 13 [1,9,0,8,3,0,5,12,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c8314398834518828c2)] ?_
  decide +kernel

theorem step379236 : Forces 13 101 14 [1,9,0,8,3,0,5,0,7,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step379237 : Forces 13 101 14 [1,9,13,8,3,0,5,0,7,12,4,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step379238 : Forces 13 101 14 [1,9,0,8,3,13,5,0,7,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step379239 : Forces 13 101 14 [1,9,0,8,3,0,5,13,7,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step306587 : Forces 13 101 13 [1,9,0,8,3,0,5,0,7,12,4,2] [] Required := by
  refine splitGap ?_ step379236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379237⟩, True.intro⟩, True.intro⟩, step379238⟩, True.intro⟩, step379239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214049 : Forces 13 101 12 [1,9,0,8,3,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step306583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306584⟩, True.intro⟩, True.intro⟩, step306585⟩, True.intro⟩, step306586⟩, True.intro⟩, step306587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137382 : Forces 13 101 11 [1,9,0,8,3,0,5,0,7,0,4,2] [] Required := by
  refine advance 3 5 ?_ step214049
  decide +kernel

theorem step77227 : Forces 13 101 10 [1,9,0,8,3,0,5,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137382
  decide +kernel

theorem step77228 : Forces 13 101 10 [1,0,9,8,3,0,5,0,7,0,4,2] [] Required := by
  refine priced 10004 [(89,p 0x19314932520e4c9314498820c31e3882),(655,p 0x19314932520e448314398818c3162882),(89,p 0x1931492a4a0e448314398818c3162882),(323,p 0xc98a49325071e398a18c4162882),(200,p 0x21080a1082)] ?_
  decide +kernel

theorem step77229 : Forces 13 101 10 [1,0,0,8,3,9,5,0,7,0,4,2] [] Required := by
  refine priced 5000 [(326,p 0x19314932520e250612828841079a3082),(109,p 0x3262924c841c58e1882),(217,p 0xc96a48942038a1082)] ?_
  decide +kernel

theorem step77230 : Forces 13 101 10 [1,0,0,8,3,0,5,9,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step77231 : Forces 13 101 10 [1,0,0,8,3,0,5,0,7,9,4,2] [] Required := by
  refine priced 10002 [(460,p 0x64c41c99062883107962882),(689,p 0x54941c78e62873105922082),(58,p 0x44841c78e628731048a1082),(1034,p 0xa1082)] ?_
  decide +kernel

theorem step36523 : Forces 13 101 9 [1,0,0,8,3,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step77226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77227⟩, step77228⟩, True.intro⟩, True.intro⟩, step77229⟩, True.intro⟩, step77230⟩, True.intro⟩, step77231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77232 : Forces 13 101 10 [1,0,0,0,3,8,5,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step306588 : Forces 13 101 13 [1,9,0,0,3,8,5,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step419570 : Forces 13 101 15 [1,9,12,0,3,8,5,0,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step419571 : Forces 13 101 15 [1,9,12,14,3,8,5,0,7,0,4,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step419572 : Forces 13 101 15 [1,9,12,0,3,8,5,14,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step419573 : Forces 13 101 15 [1,9,12,0,3,8,5,0,7,14,4,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step379240 : Forces 13 101 14 [1,9,12,0,3,8,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step419570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419572⟩, True.intro⟩, step419573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306589 : Forces 13 101 13 [1,9,12,0,3,8,5,0,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step379240
  decide +kernel

theorem step306590 : Forces 13 101 13 [1,9,0,12,3,8,5,0,7,0,4,2] [] Required := by
  refine priced 9999 [(451,p 0xc98a499310712830941442083c618830c2),(75,p 0x64c524a928388418420a34518828c2),(677,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step306591 : Forces 13 101 13 [1,9,0,0,3,8,5,12,7,0,4,2] [] Required := by
  refine priced 10005 [(556,p 0xc98a48c520628e294614a2913c618830c2),(555,p 0xc94a48d1c318818c2)] ?_
  decide +kernel

theorem step306592 : Forces 13 101 13 [1,9,0,0,3,8,5,0,7,12,4,2] [] Required := by
  refine collision 4 7 9 11 16 ?_
  decide +kernel

theorem step214050 : Forces 13 101 12 [1,9,0,0,3,8,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step306588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306589⟩, step306590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306591⟩, True.intro⟩, step306592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137383 : Forces 13 101 11 [1,9,0,0,3,8,5,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step214050
  decide +kernel

theorem step77233 : Forces 13 101 10 [1,9,0,0,3,8,5,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137383
  decide +kernel

theorem step137384 : Forces 13 101 11 [1,0,9,0,3,8,5,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step137385 : Forces 13 101 11 [1,10,9,0,3,8,5,0,7,0,4,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step137386 : Forces 13 101 11 [1,0,9,10,3,8,5,0,7,0,4,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step137387 : Forces 13 101 11 [1,0,9,0,3,8,5,10,7,0,4,2] [] Required := by
  refine priced 10002 [(294,p 0x326292314814a38f1c831a3082),(1177,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step137388 : Forces 13 101 11 [1,0,9,0,3,8,5,0,7,10,4,2] [] Required := by
  refine collision 4 7 9 12 16 ?_
  decide +kernel

theorem step77234 : Forces 13 101 10 [1,0,9,0,3,8,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step137384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137385⟩, True.intro⟩, step137386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137387⟩, True.intro⟩, step137388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77235 : Forces 13 101 10 [1,0,0,9,3,8,5,0,7,0,4,2] [] Required := by
  refine priced 5000 [(326,p 0x19314932520e250612828841079a3082),(109,p 0x3262924c841c58e1882),(217,p 0xc96a48942038a1082)] ?_
  decide +kernel

theorem step77236 : Forces 13 101 10 [1,0,0,0,3,8,5,9,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 16 ?_
  decide +kernel

theorem step77237 : Forces 13 101 10 [1,0,0,0,3,8,5,0,7,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step36524 : Forces 13 101 9 [1,0,0,0,3,8,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step77232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77233⟩, step77234⟩, step77235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77236⟩, True.intro⟩, step77237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36525 : Forces 13 101 9 [1,0,0,0,3,0,5,8,7,0,4,2] [] Required := by
  refine priced 9997 [(625,p 0x326292314818a39324c5227962882),(208,p 0x326292314818a39324c51a5962882),(1250,p 0x38a1082)] ?_
  decide +kernel

theorem step36526 : Forces 13 101 9 [1,0,0,0,3,0,5,0,7,8,4,2] [] Required := by
  refine priced 10000 [(192,p 0xc98839320c51e5962882),(770,p 0xa92838f1cc51e58e1882),(256,p 0x990838f18c51658e1882),(961,p 0x990838f18c51638e1882),(257,p 0x1638a1082)] ?_
  decide +kernel

theorem step16386 : Forces 13 101 8 [1,0,0,0,3,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step36520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36521⟩, step36522⟩, step36523⟩, True.intro⟩, step36524⟩, True.intro⟩, step36525⟩, True.intro⟩, step36526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36527 : Forces 13 101 9 [1,0,0,0,3,0,5,0,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step137389 : Forces 13 101 11 [1,8,0,0,3,0,5,0,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step306593 : Forces 13 101 13 [1,8,10,0,3,0,5,0,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step306594 : Forces 13 101 13 [1,8,10,12,3,0,5,0,0,7,4,2] [] Required := by
  refine priced 4 [(1,p 0x55121071e398a),(2,p 0x264210)] ?_
  decide +kernel

theorem step306595 : Forces 13 101 13 [1,8,10,0,3,12,5,0,0,7,4,2] [] Required := by
  refine priced 8 [(1,p 0x6532107162906),(1,p 0x134c841c2908),(1,p 0x1344841c2908)] ?_
  decide +kernel

theorem step419574 : Forces 13 101 15 [1,8,10,0,3,0,5,12,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step419575 : Forces 13 101 15 [1,8,10,14,3,0,5,12,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step419576 : Forces 13 101 15 [1,8,10,0,3,14,5,12,0,7,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step439094 : Forces 13 101 16 [1,8,10,0,3,0,5,12,14,7,4,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step439095 : Forces 13 101 16 [1,8,10,15,3,0,5,12,14,7,4,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step439096 : Forces 13 101 16 [1,8,10,0,3,15,5,12,14,7,4,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step419577 : Forces 13 101 15 [1,8,10,0,3,0,5,12,14,7,4,2] [] Required := by
  refine splitGap ?_ step439094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439095⟩, True.intro⟩, step439096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379241 : Forces 13 101 14 [1,8,10,0,3,0,5,12,0,7,4,2] [] Required := by
  refine splitGap ?_ step419574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419575⟩, True.intro⟩, step419576⟩, True.intro⟩, True.intro⟩, step419577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306596 : Forces 13 101 13 [1,8,10,0,3,0,5,12,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step379241
  decide +kernel

theorem step306597 : Forces 13 101 13 [1,8,10,0,3,0,5,0,12,7,4,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step214051 : Forces 13 101 12 [1,8,10,0,3,0,5,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step306593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306594⟩, True.intro⟩, step306595⟩, True.intro⟩, step306596⟩, step306597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137390 : Forces 13 101 11 [1,8,10,0,3,0,5,0,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step214051
  decide +kernel

theorem step137391 : Forces 13 101 11 [1,8,0,10,3,0,5,0,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step137392 : Forces 13 101 11 [1,8,0,0,3,10,5,0,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step306598 : Forces 13 101 13 [1,8,0,0,3,0,5,10,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step419578 : Forces 13 101 15 [1,8,12,0,3,0,5,10,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step446998 : Forces 13 101 17 [1,8,12,14,3,0,5,10,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step446999 : Forces 13 101 17 [1,8,12,14,3,16,5,10,0,7,4,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step447000 : Forces 13 101 17 [1,8,12,14,3,0,5,10,16,7,4,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step439097 : Forces 13 101 16 [1,8,12,14,3,0,5,10,0,7,4,2] [] Required := by
  refine splitGap ?_ step446998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446999⟩, True.intro⟩, True.intro⟩, step447000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419579 : Forces 13 101 15 [1,8,12,14,3,0,5,10,0,7,4,2] [] Required := by
  refine advance 6 8 ?_ step439097
  decide +kernel

theorem step419580 : Forces 13 101 15 [1,8,12,0,3,14,5,10,0,7,4,2] [] Required := by
  refine priced 4 [(1,p 0x5494a02908),(1,p 0x94a42908)] ?_
  decide +kernel

theorem step419581 : Forces 13 101 15 [1,8,12,0,3,0,5,10,14,7,4,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step379242 : Forces 13 101 14 [1,8,12,0,3,0,5,10,0,7,4,2] [] Required := by
  refine splitGap ?_ step419578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419579⟩, True.intro⟩, step419580⟩, True.intro⟩, True.intro⟩, step419581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306599 : Forces 13 101 13 [1,8,12,0,3,0,5,10,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step379242
  decide +kernel

theorem step306600 : Forces 13 101 13 [1,8,0,12,3,0,5,10,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step306601 : Forces 13 101 13 [1,8,0,0,3,12,5,10,0,7,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step306602 : Forces 13 101 13 [1,8,0,0,3,0,5,10,12,7,4,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step214052 : Forces 13 101 12 [1,8,0,0,3,0,5,10,0,7,4,2] [] Required := by
  refine splitGap ?_ step306598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306599⟩, step306600⟩, True.intro⟩, step306601⟩, True.intro⟩, True.intro⟩, step306602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137393 : Forces 13 101 11 [1,8,0,0,3,0,5,10,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step214052
  decide +kernel

theorem step137394 : Forces 13 101 11 [1,8,0,0,3,0,5,0,10,7,4,2] [] Required := by
  refine priced 9998 [(270,p 0x64c41c990628f2c518828c2),(1892,p 0x4c841c78e628b24318818c2),(811,p 0x84202908)] ?_
  decide +kernel

theorem step77238 : Forces 13 101 10 [1,8,0,0,3,0,5,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step137389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137390⟩, step137391⟩, True.intro⟩, step137392⟩, True.intro⟩, step137393⟩, step137394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36528 : Forces 13 101 9 [1,8,0,0,3,0,5,0,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step77238
  decide +kernel

theorem step77239 : Forces 13 101 10 [1,0,8,0,3,0,5,0,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step306603 : Forces 13 101 13 [1,9,8,0,3,0,5,0,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step306604 : Forces 13 101 13 [1,9,8,12,3,0,5,0,0,7,4,2] [] Required := by
  refine priced 4 [(1,p 0x55121071e398a),(2,p 0x264210)] ?_
  decide +kernel

theorem step306605 : Forces 13 101 13 [1,9,8,0,3,12,5,0,0,7,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step306606 : Forces 13 101 13 [1,9,8,0,3,0,5,12,0,7,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step306607 : Forces 13 101 13 [1,9,8,0,3,0,5,0,12,7,4,2] [] Required := by
  refine priced 10000 [(1667,p 0x990838f18c5162906),(1666,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step214053 : Forces 13 101 12 [1,9,8,0,3,0,5,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step306603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306604⟩, True.intro⟩, step306605⟩, True.intro⟩, step306606⟩, step306607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137395 : Forces 13 101 11 [1,9,8,0,3,0,5,0,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step214053
  decide +kernel

theorem step77240 : Forces 13 101 10 [1,9,8,0,3,0,5,0,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step137395
  decide +kernel

theorem step77241 : Forces 13 101 10 [1,0,8,9,3,0,5,0,0,7,4,2] [] Required := by
  refine priced 16 [(1,p 0xcb2620e44831439881cc3162882),(2,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step77242 : Forces 13 101 10 [1,0,8,0,3,9,5,0,0,7,4,2] [] Required := by
  refine priced 20 [(1,p 0xca6420e210610828d14830e1882),(1,p 0xca6420e210610828b14830e1882),(1,p 0xba6420e210610828b14830e1882),(1,p 0x2e990838b14830e1882),(1,p 0x2a890838b10830e1882)] ?_
  decide +kernel

theorem step137396 : Forces 13 101 11 [1,0,8,0,3,0,5,9,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step137397 : Forces 13 101 11 [1,10,8,0,3,0,5,9,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step137398 : Forces 13 101 11 [1,0,8,10,3,0,5,9,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step137399 : Forces 13 101 11 [1,0,8,0,3,10,5,9,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step137400 : Forces 13 101 11 [1,0,8,0,3,0,5,9,10,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step77243 : Forces 13 101 10 [1,0,8,0,3,0,5,9,0,7,4,2] [] Required := by
  refine splitGap ?_ step137396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137397⟩, True.intro⟩, step137398⟩, True.intro⟩, step137399⟩, True.intro⟩, True.intro⟩, step137400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77244 : Forces 13 101 10 [1,0,8,0,3,0,5,0,9,7,4,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36529 : Forces 13 101 9 [1,0,8,0,3,0,5,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step77239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77240⟩, True.intro⟩, step77241⟩, True.intro⟩, step77242⟩, True.intro⟩, step77243⟩, step77244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36530 : Forces 13 101 9 [1,0,0,8,3,0,5,0,0,7,4,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step36531 : Forces 13 101 9 [1,0,0,0,3,8,5,0,0,7,4,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step36532 : Forces 13 101 9 [1,0,0,0,3,0,5,8,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step36533 : Forces 13 101 9 [1,0,0,0,3,0,5,0,8,7,4,2] [] Required := by
  refine priced 10000 [(192,p 0xc98839320c51e5962882),(770,p 0xa92838f1cc51e58e1882),(256,p 0x990838f18c51658e1882),(961,p 0x990838f18c51638e1882),(257,p 0x1638a1082)] ?_
  decide +kernel

theorem step16387 : Forces 13 101 8 [1,0,0,0,3,0,5,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step36527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36528⟩, step36529⟩, step36530⟩, True.intro⟩, step36531⟩, True.intro⟩, step36532⟩, step36533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16388 : Forces 13 101 8 [1,0,0,0,3,0,0,5,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
