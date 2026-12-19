import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5649 : Forces 13 101 7 [1,0,0,0,0,0,2,0,4,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

theorem step59313 : Forces 13 101 10 [1,6,0,0,0,0,2,0,4,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step111714 : Forces 13 101 11 [1,6,9,0,0,0,2,0,4,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step179230 : Forces 13 101 12 [1,6,9,10,0,0,2,0,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step267091 : Forces 13 101 13 [1,6,9,10,11,0,2,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267092 : Forces 13 101 13 [1,6,9,10,11,12,2,0,4,0,5,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step267093 : Forces 13 101 13 [1,6,9,10,11,0,2,12,4,0,5,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step267094 : Forces 13 101 13 [1,6,9,10,11,0,2,0,4,12,5,3] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step179231 : Forces 13 101 12 [1,6,9,10,11,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step267091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267092⟩, True.intro⟩, step267093⟩, True.intro⟩, step267094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179232 : Forces 13 101 12 [1,6,9,10,0,11,2,0,4,0,5,3] [] Required := by
  refine priced 11 [(1,p 0x3262924c941c4a0c3c72902946),(1,p 0x192d49264a0e21061e2948)] ?_
  decide +kernel

theorem step179233 : Forces 13 101 12 [1,6,9,10,0,0,2,11,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step179234 : Forces 13 101 12 [1,6,9,10,0,0,2,0,4,11,5,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step111715 : Forces 13 101 11 [1,6,9,10,0,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step179230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179231⟩, step179232⟩, True.intro⟩, step179233⟩, True.intro⟩, step179234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179235 : Forces 13 101 12 [1,6,9,0,10,0,2,0,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step267095 : Forces 13 101 13 [1,6,9,11,10,0,2,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267096 : Forces 13 101 13 [1,6,9,11,10,12,2,0,4,0,5,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step267097 : Forces 13 101 13 [1,6,9,11,10,0,2,12,4,0,5,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step267098 : Forces 13 101 13 [1,6,9,11,10,0,2,0,4,12,5,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step179236 : Forces 13 101 12 [1,6,9,11,10,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step267095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267096⟩, True.intro⟩, step267097⟩, True.intro⟩, step267098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267099 : Forces 13 101 13 [1,6,9,0,10,11,2,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step267100 : Forces 13 101 13 [1,6,9,12,10,11,2,0,4,0,5,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step267101 : Forces 13 101 13 [1,6,9,0,10,11,2,12,4,0,5,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step267102 : Forces 13 101 13 [1,6,9,0,10,11,2,0,4,12,5,3] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step179237 : Forces 13 101 12 [1,6,9,0,10,11,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step267099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267101⟩, True.intro⟩, step267102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179238 : Forces 13 101 12 [1,6,9,0,10,0,2,11,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step179239 : Forces 13 101 12 [1,6,9,0,10,0,2,0,4,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step111716 : Forces 13 101 11 [1,6,9,0,10,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step179235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179236⟩, True.intro⟩, step179237⟩, True.intro⟩, step179238⟩, True.intro⟩, step179239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179240 : Forces 13 101 12 [1,6,9,0,0,10,2,0,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step179241 : Forces 13 101 12 [1,6,9,11,0,10,2,0,4,0,5,3] [] Required := by
  refine priced 11 [(1,p 0x3262924c941c4a0c3c72902946),(1,p 0x192d49264a0e21061e2948)] ?_
  decide +kernel

theorem step356742 : Forces 13 101 14 [1,6,9,0,11,10,2,0,4,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407763 : Forces 13 101 15 [1,6,9,13,11,10,2,0,4,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407764 : Forces 13 101 15 [1,6,9,13,11,10,2,14,4,0,5,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step407765 : Forces 13 101 15 [1,6,9,13,11,10,2,0,4,14,5,3] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step356743 : Forces 13 101 14 [1,6,9,13,11,10,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step407763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407764⟩, True.intro⟩, step407765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356744 : Forces 13 101 14 [1,6,9,0,11,10,2,13,4,0,5,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step356745 : Forces 13 101 14 [1,6,9,0,11,10,2,0,4,13,5,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step267103 : Forces 13 101 13 [1,6,9,0,11,10,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step356742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356744⟩, True.intro⟩, step356745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179242 : Forces 13 101 12 [1,6,9,0,11,10,2,0,4,0,5,3] [] Required := by
  refine advance 5 7 ?_ step267103
  decide +kernel

theorem step179243 : Forces 13 101 12 [1,6,9,0,0,10,2,11,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step179244 : Forces 13 101 12 [1,6,9,0,0,10,2,0,4,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step111717 : Forces 13 101 11 [1,6,9,0,0,10,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step179240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179241⟩, step179242⟩, True.intro⟩, True.intro⟩, step179243⟩, True.intro⟩, step179244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111718 : Forces 13 101 11 [1,6,9,0,0,0,2,10,4,0,5,3] [] Required := by
  refine collision 0 3 6 9 16 ?_
  decide +kernel

theorem step111719 : Forces 13 101 11 [1,6,9,0,0,0,2,0,4,10,5,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step59314 : Forces 13 101 10 [1,6,9,0,0,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step111714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111715⟩, step111716⟩, step111717⟩, True.intro⟩, step111718⟩, True.intro⟩, step111719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111720 : Forces 13 101 11 [1,6,0,9,0,0,2,0,4,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step179245 : Forces 13 101 12 [1,6,10,9,0,0,2,0,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step267104 : Forces 13 101 13 [1,6,10,9,11,0,2,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267105 : Forces 13 101 13 [1,6,10,9,11,12,2,0,4,0,5,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step267106 : Forces 13 101 13 [1,6,10,9,11,0,2,12,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step267107 : Forces 13 101 13 [1,6,10,9,11,0,2,0,4,12,5,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step179246 : Forces 13 101 12 [1,6,10,9,11,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step267104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267105⟩, True.intro⟩, step267106⟩, True.intro⟩, step267107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179247 : Forces 13 101 12 [1,6,10,9,0,11,2,0,4,0,5,3] [] Required := by
  refine priced 11 [(1,p 0x3262924c941c4a0c3c72902946),(1,p 0x192d49264a0e21061e2948)] ?_
  decide +kernel

theorem step179248 : Forces 13 101 12 [1,6,10,9,0,0,2,11,4,0,5,3] [] Required := by
  refine collision 0 3 6 9 17 ?_
  decide +kernel

theorem step179249 : Forces 13 101 12 [1,6,10,9,0,0,2,0,4,11,5,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step111721 : Forces 13 101 11 [1,6,10,9,0,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step179245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179246⟩, step179247⟩, True.intro⟩, step179248⟩, True.intro⟩, step179249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179250 : Forces 13 101 12 [1,6,0,9,10,0,2,0,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267108 : Forces 13 101 13 [1,6,11,9,10,0,2,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267109 : Forces 13 101 13 [1,6,11,9,10,12,2,0,4,0,5,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step267110 : Forces 13 101 13 [1,6,11,9,10,0,2,12,4,0,5,3] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step267111 : Forces 13 101 13 [1,6,11,9,10,0,2,0,4,12,5,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step179251 : Forces 13 101 12 [1,6,11,9,10,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step267108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267109⟩, True.intro⟩, step267110⟩, True.intro⟩, step267111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267112 : Forces 13 101 13 [1,6,0,9,10,11,2,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step267113 : Forces 13 101 13 [1,6,12,9,10,11,2,0,4,0,5,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step267114 : Forces 13 101 13 [1,6,0,9,10,11,2,12,4,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e34518828c2),(527,p 0xc98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step267115 : Forces 13 101 13 [1,6,0,9,10,11,2,0,4,12,5,3] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step179252 : Forces 13 101 12 [1,6,0,9,10,11,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step267112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267114⟩, True.intro⟩, step267115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179253 : Forces 13 101 12 [1,6,0,9,10,0,2,11,4,0,5,3] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520628e4c931441883c518828c2),(208,p 0xc98a48c520628e4c831439882c518828c2)] ?_
  decide +kernel

theorem step179254 : Forces 13 101 12 [1,6,0,9,10,0,2,0,4,11,5,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step111722 : Forces 13 101 11 [1,6,0,9,10,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step179250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179251⟩, True.intro⟩, True.intro⟩, step179252⟩, True.intro⟩, step179253⟩, True.intro⟩, step179254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111723 : Forces 13 101 11 [1,6,0,9,0,10,2,0,4,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step111724 : Forces 13 101 11 [1,6,0,9,0,0,2,10,4,0,5,3] [] Required := by
  refine priced 9999 [(833,p 0x19314918a40c51c9a639482c518828c2),(834,p 0x1e294a1c318818c2)] ?_
  decide +kernel

theorem step111725 : Forces 13 101 11 [1,6,0,9,0,0,2,0,4,10,5,3] [] Required := by
  refine priced 4 [(1,p 0x4c941c79e294824318818c2)] ?_
  decide +kernel

theorem step59315 : Forces 13 101 10 [1,6,0,9,0,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step111720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111721⟩, True.intro⟩, step111722⟩, step111723⟩, True.intro⟩, step111724⟩, True.intro⟩, step111725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111726 : Forces 13 101 11 [1,6,0,0,9,0,2,0,4,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step179255 : Forces 13 101 12 [1,6,10,0,9,0,2,0,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step267116 : Forces 13 101 13 [1,6,10,11,9,0,2,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267117 : Forces 13 101 13 [1,6,10,11,9,12,2,0,4,0,5,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step267118 : Forces 13 101 13 [1,6,10,11,9,0,2,12,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step267119 : Forces 13 101 13 [1,6,10,11,9,0,2,0,4,12,5,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step179256 : Forces 13 101 12 [1,6,10,11,9,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step267116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267117⟩, True.intro⟩, step267118⟩, True.intro⟩, step267119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267120 : Forces 13 101 13 [1,6,10,0,9,11,2,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step267121 : Forces 13 101 13 [1,6,10,12,9,11,2,0,4,0,5,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step267122 : Forces 13 101 13 [1,6,10,0,9,11,2,12,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step267123 : Forces 13 101 13 [1,6,10,0,9,11,2,0,4,12,5,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step179257 : Forces 13 101 12 [1,6,10,0,9,11,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step267120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267122⟩, True.intro⟩, step267123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179258 : Forces 13 101 12 [1,6,10,0,9,0,2,11,4,0,5,3] [] Required := by
  refine collision 0 3 6 9 17 ?_
  decide +kernel

theorem step179259 : Forces 13 101 12 [1,6,10,0,9,0,2,0,4,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step111727 : Forces 13 101 11 [1,6,10,0,9,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step179255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179256⟩, True.intro⟩, step179257⟩, True.intro⟩, step179258⟩, True.intro⟩, step179259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179260 : Forces 13 101 12 [1,6,0,10,9,0,2,0,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267124 : Forces 13 101 13 [1,6,11,10,9,0,2,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267125 : Forces 13 101 13 [1,6,11,10,9,12,2,0,4,0,5,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step267126 : Forces 13 101 13 [1,6,11,10,9,0,2,12,4,0,5,3] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step267127 : Forces 13 101 13 [1,6,11,10,9,0,2,0,4,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step179261 : Forces 13 101 12 [1,6,11,10,9,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step267124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267125⟩, True.intro⟩, step267126⟩, True.intro⟩, step267127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267128 : Forces 13 101 13 [1,6,0,10,9,11,2,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step267129 : Forces 13 101 13 [1,6,12,10,9,11,2,0,4,0,5,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step267130 : Forces 13 101 13 [1,6,0,10,9,11,2,12,4,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e34518828c2),(527,p 0xc98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step267131 : Forces 13 101 13 [1,6,0,10,9,11,2,0,4,12,5,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step179262 : Forces 13 101 12 [1,6,0,10,9,11,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step267128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267130⟩, True.intro⟩, step267131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179263 : Forces 13 101 12 [1,6,0,10,9,0,2,11,4,0,5,3] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520628e4c931441883c518828c2),(208,p 0xc98a48c520628e4c831439882c518828c2)] ?_
  decide +kernel

theorem step179264 : Forces 13 101 12 [1,6,0,10,9,0,2,0,4,11,5,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step111728 : Forces 13 101 11 [1,6,0,10,9,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step179260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179261⟩, True.intro⟩, True.intro⟩, step179262⟩, True.intro⟩, step179263⟩, True.intro⟩, step179264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179265 : Forces 13 101 12 [1,6,0,0,9,10,2,0,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step356746 : Forces 13 101 14 [1,6,11,0,9,10,2,0,4,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407766 : Forces 13 101 15 [1,6,11,13,9,10,2,0,4,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407767 : Forces 13 101 15 [1,6,11,13,9,10,2,14,4,0,5,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step407768 : Forces 13 101 15 [1,6,11,13,9,10,2,0,4,14,5,3] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step356747 : Forces 13 101 14 [1,6,11,13,9,10,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step407766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407767⟩, True.intro⟩, step407768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356748 : Forces 13 101 14 [1,6,11,0,9,10,2,13,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step356749 : Forces 13 101 14 [1,6,11,0,9,10,2,0,4,13,5,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step267132 : Forces 13 101 13 [1,6,11,0,9,10,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step356746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356748⟩, True.intro⟩, step356749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179266 : Forces 13 101 12 [1,6,11,0,9,10,2,0,4,0,5,3] [] Required := by
  refine advance 5 7 ?_ step267132
  decide +kernel

theorem step356750 : Forces 13 101 14 [1,6,0,11,9,10,2,0,4,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356751 : Forces 13 101 14 [1,6,13,11,9,10,2,0,4,0,5,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step356752 : Forces 13 101 14 [1,6,0,11,9,10,2,13,4,0,5,3] [] Required := by
  refine collision 4 6 6 9 19 ?_
  decide +kernel

theorem step356753 : Forces 13 101 14 [1,6,0,11,9,10,2,0,4,13,5,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step267133 : Forces 13 101 13 [1,6,0,11,9,10,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step356750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356752⟩, True.intro⟩, step356753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179267 : Forces 13 101 12 [1,6,0,11,9,10,2,0,4,0,5,3] [] Required := by
  refine advance 5 7 ?_ step267133
  decide +kernel

theorem step179268 : Forces 13 101 12 [1,6,0,0,9,10,2,11,4,0,5,3] [] Required := by
  refine priced 25 [(2,p 0x326292294814a38f24418820c2),(1,p 0xc96a48b24418820c2),(1,p 0xc94a48b24318818c2),(3,p 0x1218c6)] ?_
  decide +kernel

theorem step179269 : Forces 13 101 12 [1,6,0,0,9,10,2,0,4,11,5,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step111729 : Forces 13 101 11 [1,6,0,0,9,10,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step179265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179266⟩, step179267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179268⟩, True.intro⟩, step179269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111730 : Forces 13 101 11 [1,6,0,0,9,0,2,10,4,0,5,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step111731 : Forces 13 101 11 [1,6,0,0,9,0,2,0,4,10,5,3] [] Required := by
  refine priced 10000 [(588,p 0x5ca41c890628f2c518828c2),(588,p 0x4c941c78e628d24318818c2),(589,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step59316 : Forces 13 101 10 [1,6,0,0,9,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step111726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111727⟩, step111728⟩, True.intro⟩, step111729⟩, True.intro⟩, step111730⟩, True.intro⟩, step111731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111732 : Forces 13 101 11 [1,6,0,0,0,9,2,0,4,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step267134 : Forces 13 101 13 [1,6,10,0,0,9,2,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step267135 : Forces 13 101 13 [1,6,10,12,0,9,2,0,4,0,5,3] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c3c72902946),(834,p 0x193149264a0e25061e3148)] ?_
  decide +kernel

theorem step356754 : Forces 13 101 14 [1,6,10,0,12,9,2,0,4,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step356755 : Forces 13 101 14 [1,6,10,13,12,9,2,0,4,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step356756 : Forces 13 101 14 [1,6,10,0,12,9,2,13,4,0,5,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step356757 : Forces 13 101 14 [1,6,10,0,12,9,2,0,4,13,5,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step267136 : Forces 13 101 13 [1,6,10,0,12,9,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step356754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356756⟩, True.intro⟩, step356757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267137 : Forces 13 101 13 [1,6,10,0,0,9,2,12,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step267138 : Forces 13 101 13 [1,6,10,0,0,9,2,0,4,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step179270 : Forces 13 101 12 [1,6,10,0,0,9,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step267134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267135⟩, step267136⟩, True.intro⟩, True.intro⟩, step267137⟩, True.intro⟩, step267138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111733 : Forces 13 101 11 [1,6,10,0,0,9,2,0,4,0,5,3] [] Required := by
  refine advance 5 7 ?_ step179270
  decide +kernel

theorem step111734 : Forces 13 101 11 [1,6,0,10,0,9,2,0,4,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step267139 : Forces 13 101 13 [1,6,0,0,10,9,2,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step267140 : Forces 13 101 13 [1,6,12,0,10,9,2,0,4,0,5,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step356758 : Forces 13 101 14 [1,6,0,12,10,9,2,0,4,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356759 : Forces 13 101 14 [1,6,13,12,10,9,2,0,4,0,5,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step356760 : Forces 13 101 14 [1,6,0,12,10,9,2,13,4,0,5,3] [] Required := by
  refine collision 4 6 6 9 19 ?_
  decide +kernel

theorem step356761 : Forces 13 101 14 [1,6,0,12,10,9,2,0,4,13,5,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step267141 : Forces 13 101 13 [1,6,0,12,10,9,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step356758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356760⟩, True.intro⟩, step356761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267142 : Forces 13 101 13 [1,6,0,0,10,9,2,12,4,0,5,3] [] Required := by
  refine priced 9999 [(238,p 0x64c5246290314718a3133c718838c2),(714,p 0x19314914a40f24418820c2),(715,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step267143 : Forces 13 101 13 [1,6,0,0,10,9,2,0,4,12,5,3] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step179271 : Forces 13 101 12 [1,6,0,0,10,9,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step267139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267140⟩, step267141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267142⟩, True.intro⟩, step267143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111735 : Forces 13 101 11 [1,6,0,0,10,9,2,0,4,0,5,3] [] Required := by
  refine advance 5 7 ?_ step179271
  decide +kernel

theorem step111736 : Forces 13 101 11 [1,6,0,0,0,9,2,10,4,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x325a923cb24418820c2),(1,p 0x325a923cb24318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step111737 : Forces 13 101 11 [1,6,0,0,0,9,2,0,4,10,5,3] [] Required := by
  refine priced 10000 [(667,p 0x54a41c4a0c3cf24418820c2),(666,p 0x4c941c420c3cd24418820c2),(667,p 0x22420e3cb1c318818c2)] ?_
  decide +kernel

theorem step59317 : Forces 13 101 10 [1,6,0,0,0,9,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step111732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111733⟩, step111734⟩, step111735⟩, True.intro⟩, True.intro⟩, step111736⟩, True.intro⟩, step111737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59318 : Forces 13 101 10 [1,6,0,0,0,0,2,9,4,0,5,3] [] Required := by
  refine priced 9999 [(714,p 0x326292314818a3954d12c518828c2),(476,p 0x14a5112c91c318818c2),(239,p 0x52942c91c318818c2),(1428,p 0x1218c6)] ?_
  decide +kernel

theorem step59319 : Forces 13 101 10 [1,6,0,0,0,0,2,0,4,9,5,3] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step27519 : Forces 13 101 9 [1,6,0,0,0,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step59313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59314⟩, step59315⟩, step59316⟩, step59317⟩, True.intro⟩, step59318⟩, True.intro⟩, step59319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12593 : Forces 13 101 8 [1,6,0,0,0,0,2,0,4,0,5,3] [] Required := by
  refine advance 10 12 ?_ step27519
  decide +kernel

theorem step5650 : Forces 13 101 7 [1,6,0,0,0,0,2,0,4,0,5,3] [] Required := by
  refine advance 0 2 ?_ step12593
  decide +kernel

theorem step12594 : Forces 13 101 8 [1,0,6,0,0,0,2,0,4,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step12595 : Forces 13 101 8 [1,7,6,0,0,0,2,0,4,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12596 : Forces 13 101 8 [1,0,6,7,0,0,2,0,4,0,5,3] [] Required := by
  refine priced 10000 [(169,p 0x32629264c41c9a639481ca31e3882),(170,p 0x32629264b41c9a239481ca3162882),(1017,p 0x3262924c941c89e294814a3122082),(127,p 0x264a0e18c60e1882)] ?_
  decide +kernel

theorem step59320 : Forces 13 101 10 [1,0,6,0,7,0,2,0,4,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step179272 : Forces 13 101 12 [1,9,6,0,7,0,2,0,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179273 : Forces 13 101 12 [1,9,6,11,7,0,2,0,4,0,5,3] [] Required := by
  refine priced 8 [(1,p 0x1931492a520e4c73143988)] ?_
  decide +kernel

theorem step267144 : Forces 13 101 13 [1,9,6,0,7,11,2,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step267145 : Forces 13 101 13 [1,9,6,12,7,11,2,0,4,0,5,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step267146 : Forces 13 101 13 [1,9,6,0,7,11,2,12,4,0,5,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step267147 : Forces 13 101 13 [1,9,6,0,7,11,2,0,4,12,5,3] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step179274 : Forces 13 101 12 [1,9,6,0,7,11,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step267144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267146⟩, True.intro⟩, step267147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179275 : Forces 13 101 12 [1,9,6,0,7,0,2,11,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step179276 : Forces 13 101 12 [1,9,6,0,7,0,2,0,4,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step111738 : Forces 13 101 11 [1,9,6,0,7,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step179272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179273⟩, True.intro⟩, step179274⟩, True.intro⟩, step179275⟩, True.intro⟩, step179276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59321 : Forces 13 101 10 [1,9,6,0,7,0,2,0,4,0,5,3] [] Required := by
  refine advance 0 2 ?_ step111738
  decide +kernel

theorem step59322 : Forces 13 101 10 [1,0,6,9,7,0,2,0,4,0,5,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step59323 : Forces 13 101 10 [1,0,6,0,7,9,2,0,4,0,5,3] [] Required := by
  refine priced 10002 [(313,p 0x193149325a0e250612828f1c83162882),(234,p 0x193149264a0e250610828f1c83162882),(859,p 0xc98a493250710830b14830e1882),(1094,p 0xa1082)] ?_
  decide +kernel

theorem step59324 : Forces 13 101 10 [1,0,6,0,7,0,2,9,4,0,5,3] [] Required := by
  refine priced 196 [(13,p 0x19314918a40c51c99262911c83162882),(3,p 0x19314918a40c51c990628b1483162882),(1,p 0x64a524890628b10830e1882)] ?_
  decide +kernel

theorem step59325 : Forces 13 101 10 [1,0,6,0,7,0,2,0,4,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step27520 : Forces 13 101 9 [1,0,6,0,7,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step59320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59321⟩, True.intro⟩, step59322⟩, True.intro⟩, step59323⟩, True.intro⟩, step59324⟩, True.intro⟩, step59325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12597 : Forces 13 101 8 [1,0,6,0,7,0,2,0,4,0,5,3] [] Required := by
  refine advance 10 12 ?_ step27520
  decide +kernel

theorem step12598 : Forces 13 101 8 [1,0,6,0,0,7,2,0,4,0,5,3] [] Required := by
  refine priced 10001 [(714,p 0x3262924c941c4a0c3cf1483122082),(357,p 0x3262924c941c4a0c3cb1483122082),(715,p 0x325a924c941c420c3cb10830e1882),(357,p 0x14a50a1082)] ?_
  decide +kernel

theorem step12599 : Forces 13 101 8 [1,0,6,0,0,0,2,7,4,0,5,3] [] Required := by
  refine priced 5000 [(254,p 0x326292314818a3954cf1c83162882),(117,p 0x326292314818a39344b1483162882),(293,p 0x14a5112c910830e1882),(215,p 0x2c910830e1882)] ?_
  decide +kernel

theorem step12600 : Forces 13 101 8 [1,0,6,0,0,0,2,0,4,7,5,3] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step5651 : Forces 13 101 7 [1,0,6,0,0,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step12594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12595⟩, True.intro⟩, step12596⟩, step12597⟩, step12598⟩, True.intro⟩, step12599⟩, True.intro⟩, step12600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5652 : Forces 13 101 7 [1,0,0,6,0,0,2,0,4,0,5,3] [] Required := by
  refine priced 16 [(1,p 0x64c524a9483933c72905962882),(1,p 0x64c524a9483933c72905922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step12601 : Forces 13 101 8 [1,0,0,0,6,0,2,0,4,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step12602 : Forces 13 101 8 [1,7,0,0,6,0,2,0,4,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step59326 : Forces 13 101 10 [1,0,7,0,6,0,2,0,4,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step179277 : Forces 13 101 12 [1,9,7,0,6,0,2,0,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179278 : Forces 13 101 12 [1,9,7,11,6,0,2,0,4,0,5,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step179279 : Forces 13 101 12 [1,9,7,0,6,11,2,0,4,0,5,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step179280 : Forces 13 101 12 [1,9,7,0,6,0,2,11,4,0,5,3] [] Required := by
  refine collision 0 3 6 9 17 ?_
  decide +kernel

theorem step179281 : Forces 13 101 12 [1,9,7,0,6,0,2,0,4,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step111739 : Forces 13 101 11 [1,9,7,0,6,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step179277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179278⟩, True.intro⟩, step179279⟩, True.intro⟩, step179280⟩, True.intro⟩, step179281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59327 : Forces 13 101 10 [1,9,7,0,6,0,2,0,4,0,5,3] [] Required := by
  refine advance 0 2 ?_ step111739
  decide +kernel

theorem step59328 : Forces 13 101 10 [1,0,7,9,6,0,2,0,4,0,5,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step59329 : Forces 13 101 10 [1,0,7,0,6,9,2,0,4,0,5,3] [] Required := by
  refine priced 10002 [(313,p 0x193149325a0e250612828f1c83162882),(234,p 0x193149264a0e250610828f1c83162882),(859,p 0xc98a493250710830b14830e1882),(1094,p 0xa1082)] ?_
  decide +kernel

theorem step59330 : Forces 13 101 10 [1,0,7,0,6,0,2,9,4,0,5,3] [] Required := by
  refine priced 196 [(13,p 0x19314918a40c51c99262911c83162882),(3,p 0x19314918a40c51c990628b1483162882),(1,p 0x64a524890628b10830e1882)] ?_
  decide +kernel

theorem step59331 : Forces 13 101 10 [1,0,7,0,6,0,2,0,4,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step27521 : Forces 13 101 9 [1,0,7,0,6,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step59326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59327⟩, True.intro⟩, step59328⟩, True.intro⟩, step59329⟩, True.intro⟩, step59330⟩, True.intro⟩, step59331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12603 : Forces 13 101 8 [1,0,7,0,6,0,2,0,4,0,5,3] [] Required := by
  refine advance 10 12 ?_ step27521
  decide +kernel

theorem step12604 : Forces 13 101 8 [1,0,0,7,6,0,2,0,4,0,5,3] [] Required := by
  refine priced 10003 [(37,p 0x32629264c41ca92628931079e3882),(406,p 0x32629264c41c99262883105962882),(184,p 0x3262924c941c88e62873105962882),(591,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step12605 : Forces 13 101 8 [1,0,0,0,6,7,2,0,4,0,5,3] [] Required := by
  refine priced 10002 [(185,p 0x3262925ca41c4a0c25051e7962882),(834,p 0x3262924c941c4a0c25051e5922082),(370,p 0xc98a49321071638e1882),(185,p 0x32629221081638a1082),(833,p 0x38a1082)] ?_
  decide +kernel

theorem step12606 : Forces 13 101 8 [1,0,0,0,6,0,2,7,4,0,5,3] [] Required := by
  refine priced 9999 [(667,p 0x326292314818a39324c5227962882),(166,p 0x326292314818a39324c5165962882),(1167,p 0x38a1082)] ?_
  decide +kernel

theorem step12607 : Forces 13 101 8 [1,0,0,0,6,0,2,0,4,7,5,3] [] Required := by
  refine priced 10002 [(387,p 0xc98839320c51e7962882),(331,p 0xa92838f1cc51e5922082),(111,p 0x990838f1cc51638e1882),(994,p 0x990838f18c51638e1882),(111,p 0xf18c51638a1082),(138,p 0x14840a1082)] ?_
  decide +kernel

theorem step5653 : Forces 13 101 7 [1,0,0,0,6,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step12601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12602⟩, step12603⟩, step12604⟩, True.intro⟩, step12605⟩, True.intro⟩, step12606⟩, True.intro⟩, step12607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5654 : Forces 13 101 7 [1,0,0,0,0,6,2,0,4,0,5,3] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step5655 : Forces 13 101 7 [1,0,0,0,0,0,2,6,4,0,5,3] [] Required := by
  refine collision 6 8 10 12 8 ?_
  decide +kernel

theorem step5656 : Forces 13 101 7 [1,0,0,0,0,0,2,0,4,6,5,3] [] Required := by
  refine priced 10000 [(294,p 0x1931072a79e5922082),(235,p 0x1525071e79658e1882),(353,p 0x1325071e79658e1882),(236,p 0x1325071e69648e1882),(647,p 0x1321071e69648e1882),(235,p 0x1321071e59648a1082),(59,p 0x1e59648a1082),(882,p 0x1e59638a1082)] ?_
  decide +kernel

theorem step2143 : Forces 13 101 6 [1,0,0,0,0,0,2,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step5649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5650⟩, step5651⟩, step5652⟩, step5653⟩, step5654⟩, True.intro⟩, step5655⟩, True.intro⟩, step5656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2144 : Forces 13 101 6 [1,0,0,0,0,0,2,0,0,4,0,3] [5] Required := by
  refine priced 18 [(1,p 0x3262d465925072689e5962882),(1,p 0x3262d465325072279a4922082),(1,p 0x3262d44d321071e69638e1882)] ?_
  decide +kernel

end Pure13L101
