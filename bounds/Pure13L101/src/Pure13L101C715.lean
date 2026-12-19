import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step65887 : Forces 13 101 10 [1,6,0,0,0,0,4,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step121016 : Forces 13 101 11 [1,6,9,0,0,0,4,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step192948 : Forces 13 101 12 [1,6,9,10,0,0,4,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step281255 : Forces 13 101 13 [1,6,9,10,11,0,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281256 : Forces 13 101 13 [1,6,9,10,11,12,4,0,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step281257 : Forces 13 101 13 [1,6,9,10,11,0,4,12,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step281258 : Forces 13 101 13 [1,6,9,10,11,0,4,0,8,12,2,3] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step192949 : Forces 13 101 12 [1,6,9,10,11,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281256⟩, True.intro⟩, step281257⟩, True.intro⟩, step281258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192950 : Forces 13 101 12 [1,6,9,10,0,11,4,0,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step192951 : Forces 13 101 12 [1,6,9,10,0,0,4,11,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step192952 : Forces 13 101 12 [1,6,9,10,0,0,4,0,8,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121017 : Forces 13 101 11 [1,6,9,10,0,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step192948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192949⟩, step192950⟩, True.intro⟩, step192951⟩, True.intro⟩, step192952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192953 : Forces 13 101 12 [1,6,9,0,10,0,4,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step281259 : Forces 13 101 13 [1,6,9,11,10,0,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281260 : Forces 13 101 13 [1,6,9,11,10,12,4,0,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step281261 : Forces 13 101 13 [1,6,9,11,10,0,4,12,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step281262 : Forces 13 101 13 [1,6,9,11,10,0,4,0,8,12,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step192954 : Forces 13 101 12 [1,6,9,11,10,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281260⟩, True.intro⟩, step281261⟩, True.intro⟩, step281262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192955 : Forces 13 101 12 [1,6,9,0,10,11,4,0,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step192956 : Forces 13 101 12 [1,6,9,0,10,0,4,11,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step192957 : Forces 13 101 12 [1,6,9,0,10,0,4,0,8,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121018 : Forces 13 101 11 [1,6,9,0,10,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step192953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192954⟩, True.intro⟩, step192955⟩, True.intro⟩, step192956⟩, True.intro⟩, step192957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192958 : Forces 13 101 12 [1,6,9,0,0,10,4,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step281263 : Forces 13 101 13 [1,6,9,11,0,10,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step281264 : Forces 13 101 13 [1,6,9,11,12,10,4,0,8,0,2,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step281265 : Forces 13 101 13 [1,6,9,11,0,10,4,12,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step281266 : Forces 13 101 13 [1,6,9,11,0,10,4,0,8,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192959 : Forces 13 101 12 [1,6,9,11,0,10,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281264⟩, True.intro⟩, True.intro⟩, step281265⟩, True.intro⟩, step281266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281267 : Forces 13 101 13 [1,6,9,0,11,10,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step281268 : Forces 13 101 13 [1,6,9,12,11,10,4,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step281269 : Forces 13 101 13 [1,6,9,0,11,10,4,12,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step281270 : Forces 13 101 13 [1,6,9,0,11,10,4,0,8,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192960 : Forces 13 101 12 [1,6,9,0,11,10,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281269⟩, True.intro⟩, step281270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192961 : Forces 13 101 12 [1,6,9,0,0,10,4,11,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step192962 : Forces 13 101 12 [1,6,9,0,0,10,4,0,8,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121019 : Forces 13 101 11 [1,6,9,0,0,10,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step192958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192959⟩, step192960⟩, True.intro⟩, True.intro⟩, step192961⟩, True.intro⟩, step192962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192963 : Forces 13 101 12 [1,6,9,0,0,0,4,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step281271 : Forces 13 101 13 [1,6,9,11,0,0,4,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step364530 : Forces 13 101 14 [1,6,9,11,12,0,4,10,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step364531 : Forces 13 101 14 [1,6,9,11,12,13,4,10,8,0,2,3] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step364532 : Forces 13 101 14 [1,6,9,11,12,0,4,10,8,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step281272 : Forces 13 101 13 [1,6,9,11,12,0,4,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step364530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281273 : Forces 13 101 13 [1,6,9,11,0,12,4,10,8,0,2,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step281274 : Forces 13 101 13 [1,6,9,11,0,0,4,10,8,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step192964 : Forces 13 101 12 [1,6,9,11,0,0,4,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step281271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281272⟩, step281273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281275 : Forces 13 101 13 [1,6,9,0,11,0,4,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step364533 : Forces 13 101 14 [1,6,9,12,11,0,4,10,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step364534 : Forces 13 101 14 [1,6,9,12,11,13,4,10,8,0,2,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step364535 : Forces 13 101 14 [1,6,9,12,11,0,4,10,8,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step281276 : Forces 13 101 13 [1,6,9,12,11,0,4,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step364533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281277 : Forces 13 101 13 [1,6,9,0,11,12,4,10,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step281278 : Forces 13 101 13 [1,6,9,0,11,0,4,10,8,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step192965 : Forces 13 101 12 [1,6,9,0,11,0,4,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step281275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281276⟩, True.intro⟩, step281277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192966 : Forces 13 101 12 [1,6,9,0,0,11,4,10,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step192967 : Forces 13 101 12 [1,6,9,0,0,0,4,10,8,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121020 : Forces 13 101 11 [1,6,9,0,0,0,4,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step192963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192964⟩, step192965⟩, step192966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121021 : Forces 13 101 11 [1,6,9,0,0,0,4,0,8,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step65888 : Forces 13 101 10 [1,6,9,0,0,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step121016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121017⟩, step121018⟩, step121019⟩, True.intro⟩, step121020⟩, True.intro⟩, step121021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121022 : Forces 13 101 11 [1,6,0,9,0,0,4,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step192968 : Forces 13 101 12 [1,6,10,9,0,0,4,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step281279 : Forces 13 101 13 [1,6,10,9,11,0,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281280 : Forces 13 101 13 [1,6,10,9,11,12,4,0,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step281281 : Forces 13 101 13 [1,6,10,9,11,0,4,12,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step281282 : Forces 13 101 13 [1,6,10,9,11,0,4,0,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192969 : Forces 13 101 12 [1,6,10,9,11,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281280⟩, True.intro⟩, step281281⟩, True.intro⟩, step281282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281283 : Forces 13 101 13 [1,6,10,9,0,11,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364536 : Forces 13 101 14 [1,6,10,9,12,11,4,0,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step364537 : Forces 13 101 14 [1,6,10,9,12,11,4,13,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step364538 : Forces 13 101 14 [1,6,10,9,12,11,4,0,8,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step281284 : Forces 13 101 13 [1,6,10,9,12,11,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step364536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364537⟩, True.intro⟩, step364538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281285 : Forces 13 101 13 [1,6,10,9,0,11,4,12,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step281286 : Forces 13 101 13 [1,6,10,9,0,11,4,0,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192970 : Forces 13 101 12 [1,6,10,9,0,11,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281284⟩, True.intro⟩, True.intro⟩, step281285⟩, True.intro⟩, step281286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192971 : Forces 13 101 12 [1,6,10,9,0,0,4,11,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step192972 : Forces 13 101 12 [1,6,10,9,0,0,4,0,8,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121023 : Forces 13 101 11 [1,6,10,9,0,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step192968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192969⟩, step192970⟩, True.intro⟩, step192971⟩, True.intro⟩, step192972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192973 : Forces 13 101 12 [1,6,0,9,10,0,4,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step281287 : Forces 13 101 13 [1,6,11,9,10,0,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281288 : Forces 13 101 13 [1,6,11,9,10,12,4,0,8,0,2,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step281289 : Forces 13 101 13 [1,6,11,9,10,0,4,12,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step281290 : Forces 13 101 13 [1,6,11,9,10,0,4,0,8,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192974 : Forces 13 101 12 [1,6,11,9,10,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281288⟩, True.intro⟩, step281289⟩, True.intro⟩, step281290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281291 : Forces 13 101 13 [1,6,0,9,10,11,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281292 : Forces 13 101 13 [1,6,12,9,10,11,4,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step364539 : Forces 13 101 14 [1,6,0,9,10,11,4,12,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step364540 : Forces 13 101 14 [1,6,13,9,10,11,4,12,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step364541 : Forces 13 101 14 [1,6,0,9,10,11,4,12,8,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step281293 : Forces 13 101 13 [1,6,0,9,10,11,4,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step364539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281294 : Forces 13 101 13 [1,6,0,9,10,11,4,0,8,12,2,3] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step192975 : Forces 13 101 12 [1,6,0,9,10,11,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281293⟩, True.intro⟩, step281294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192976 : Forces 13 101 12 [1,6,0,9,10,0,4,11,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step192977 : Forces 13 101 12 [1,6,0,9,10,0,4,0,8,11,2,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step121024 : Forces 13 101 11 [1,6,0,9,10,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step192973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192974⟩, True.intro⟩, True.intro⟩, step192975⟩, True.intro⟩, step192976⟩, True.intro⟩, step192977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192978 : Forces 13 101 12 [1,6,0,9,0,10,4,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step281295 : Forces 13 101 13 [1,6,11,9,0,10,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step281296 : Forces 13 101 13 [1,6,11,9,12,10,4,0,8,0,2,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step281297 : Forces 13 101 13 [1,6,11,9,0,10,4,12,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step281298 : Forces 13 101 13 [1,6,11,9,0,10,4,0,8,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192979 : Forces 13 101 12 [1,6,11,9,0,10,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281296⟩, True.intro⟩, True.intro⟩, step281297⟩, True.intro⟩, step281298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281299 : Forces 13 101 13 [1,6,0,9,11,10,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281300 : Forces 13 101 13 [1,6,12,9,11,10,4,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step281301 : Forces 13 101 13 [1,6,0,9,11,10,4,12,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step281302 : Forces 13 101 13 [1,6,0,9,11,10,4,0,8,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192980 : Forces 13 101 12 [1,6,0,9,11,10,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281301⟩, True.intro⟩, step281302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281303 : Forces 13 101 13 [1,6,0,9,0,10,4,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step281304 : Forces 13 101 13 [1,6,12,9,0,10,4,11,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step364542 : Forces 13 101 14 [1,6,0,9,12,10,4,11,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step364543 : Forces 13 101 14 [1,6,13,9,12,10,4,11,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step364544 : Forces 13 101 14 [1,6,0,9,12,10,4,11,8,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step281305 : Forces 13 101 13 [1,6,0,9,12,10,4,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step364542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281306 : Forces 13 101 13 [1,6,0,9,0,10,4,11,8,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192981 : Forces 13 101 12 [1,6,0,9,0,10,4,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step281303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281304⟩, True.intro⟩, step281305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281307 : Forces 13 101 13 [1,6,0,9,0,10,4,0,8,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step281308 : Forces 13 101 13 [1,6,12,9,0,10,4,0,8,11,2,3] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step281309 : Forces 13 101 13 [1,6,0,9,12,10,4,0,8,11,2,3] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step281310 : Forces 13 101 13 [1,6,0,9,0,10,4,12,8,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step192982 : Forces 13 101 12 [1,6,0,9,0,10,4,0,8,11,2,3] [] Required := by
  refine splitGap ?_ step281307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281308⟩, True.intro⟩, step281309⟩, True.intro⟩, True.intro⟩, step281310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121025 : Forces 13 101 11 [1,6,0,9,0,10,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step192978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192979⟩, True.intro⟩, step192980⟩, True.intro⟩, True.intro⟩, step192981⟩, True.intro⟩, step192982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192983 : Forces 13 101 12 [1,6,0,9,0,0,4,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step192984 : Forces 13 101 12 [1,6,11,9,0,0,4,10,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step281311 : Forces 13 101 13 [1,6,0,9,11,0,4,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281312 : Forces 13 101 13 [1,6,12,9,11,0,4,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step364545 : Forces 13 101 14 [1,6,0,9,11,12,4,10,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step364546 : Forces 13 101 14 [1,6,13,9,11,12,4,10,8,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step364547 : Forces 13 101 14 [1,6,0,9,11,12,4,10,8,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step281313 : Forces 13 101 13 [1,6,0,9,11,12,4,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step364545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281314 : Forces 13 101 13 [1,6,0,9,11,0,4,10,8,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step192985 : Forces 13 101 12 [1,6,0,9,11,0,4,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step281311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281312⟩, True.intro⟩, True.intro⟩, step281313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281315 : Forces 13 101 13 [1,6,0,9,0,11,4,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step281316 : Forces 13 101 13 [1,6,12,9,0,11,4,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step364548 : Forces 13 101 14 [1,6,0,9,12,11,4,10,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step364549 : Forces 13 101 14 [1,6,13,9,12,11,4,10,8,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step364550 : Forces 13 101 14 [1,6,0,9,12,11,4,10,8,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step281317 : Forces 13 101 13 [1,6,0,9,12,11,4,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step364548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281318 : Forces 13 101 13 [1,6,0,9,0,11,4,10,8,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step192986 : Forces 13 101 12 [1,6,0,9,0,11,4,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step281315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281316⟩, True.intro⟩, step281317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192987 : Forces 13 101 12 [1,6,0,9,0,0,4,10,8,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step121026 : Forces 13 101 11 [1,6,0,9,0,0,4,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step192983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192984⟩, True.intro⟩, step192985⟩, step192986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121027 : Forces 13 101 11 [1,6,0,9,0,0,4,0,8,10,2,3] [] Required := by
  refine priced 4 [(1,p 0x4c941c79e294824318818c2)] ?_
  decide +kernel

theorem step65889 : Forces 13 101 10 [1,6,0,9,0,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step121022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121023⟩, True.intro⟩, step121024⟩, step121025⟩, True.intro⟩, step121026⟩, True.intro⟩, step121027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121028 : Forces 13 101 11 [1,6,0,0,9,0,4,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step192988 : Forces 13 101 12 [1,6,10,0,9,0,4,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step281319 : Forces 13 101 13 [1,6,10,11,9,0,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281320 : Forces 13 101 13 [1,6,10,11,9,12,4,0,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step281321 : Forces 13 101 13 [1,6,10,11,9,0,4,12,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step281322 : Forces 13 101 13 [1,6,10,11,9,0,4,0,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192989 : Forces 13 101 12 [1,6,10,11,9,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281320⟩, True.intro⟩, step281321⟩, True.intro⟩, step281322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281323 : Forces 13 101 13 [1,6,10,0,9,11,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step364551 : Forces 13 101 14 [1,6,10,12,9,11,4,0,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step364552 : Forces 13 101 14 [1,6,10,12,9,11,4,13,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step364553 : Forces 13 101 14 [1,6,10,12,9,11,4,0,8,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step281324 : Forces 13 101 13 [1,6,10,12,9,11,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step364551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364552⟩, True.intro⟩, step364553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281325 : Forces 13 101 13 [1,6,10,0,9,11,4,12,8,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step281326 : Forces 13 101 13 [1,6,10,0,9,11,4,0,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192990 : Forces 13 101 12 [1,6,10,0,9,11,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281325⟩, True.intro⟩, step281326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281327 : Forces 13 101 13 [1,6,10,0,9,0,4,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step364554 : Forces 13 101 14 [1,6,10,12,9,0,4,11,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step364555 : Forces 13 101 14 [1,6,10,12,9,13,4,11,8,0,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step364556 : Forces 13 101 14 [1,6,10,12,9,0,4,11,8,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step281328 : Forces 13 101 13 [1,6,10,12,9,0,4,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step364554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281329 : Forces 13 101 13 [1,6,10,0,9,12,4,11,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step281330 : Forces 13 101 13 [1,6,10,0,9,0,4,11,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192991 : Forces 13 101 12 [1,6,10,0,9,0,4,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step281327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281328⟩, True.intro⟩, step281329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192992 : Forces 13 101 12 [1,6,10,0,9,0,4,0,8,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121029 : Forces 13 101 11 [1,6,10,0,9,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step192988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192989⟩, True.intro⟩, step192990⟩, True.intro⟩, step192991⟩, True.intro⟩, step192992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192993 : Forces 13 101 12 [1,6,0,10,9,0,4,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step281331 : Forces 13 101 13 [1,6,11,10,9,0,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281332 : Forces 13 101 13 [1,6,11,10,9,12,4,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step364557 : Forces 13 101 14 [1,6,11,10,9,0,4,12,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step364558 : Forces 13 101 14 [1,6,11,10,9,13,4,12,8,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step364559 : Forces 13 101 14 [1,6,11,10,9,0,4,12,8,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step281333 : Forces 13 101 13 [1,6,11,10,9,0,4,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step364557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281334 : Forces 13 101 13 [1,6,11,10,9,0,4,0,8,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192994 : Forces 13 101 12 [1,6,11,10,9,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281332⟩, True.intro⟩, step281333⟩, True.intro⟩, step281334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281335 : Forces 13 101 13 [1,6,0,10,9,11,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281336 : Forces 13 101 13 [1,6,12,10,9,11,4,0,8,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step281337 : Forces 13 101 13 [1,6,0,10,9,11,4,12,8,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step281338 : Forces 13 101 13 [1,6,0,10,9,11,4,0,8,12,2,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step192995 : Forces 13 101 12 [1,6,0,10,9,11,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281337⟩, True.intro⟩, step281338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192996 : Forces 13 101 12 [1,6,0,10,9,0,4,11,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step192997 : Forces 13 101 12 [1,6,0,10,9,0,4,0,8,11,2,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step121030 : Forces 13 101 11 [1,6,0,10,9,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step192993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192994⟩, True.intro⟩, True.intro⟩, step192995⟩, True.intro⟩, step192996⟩, True.intro⟩, step192997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192998 : Forces 13 101 12 [1,6,0,0,9,10,4,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step281339 : Forces 13 101 13 [1,6,11,0,9,10,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step281340 : Forces 13 101 13 [1,6,11,12,9,10,4,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step364560 : Forces 13 101 14 [1,6,11,0,9,10,4,12,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step364561 : Forces 13 101 14 [1,6,11,13,9,10,4,12,8,0,2,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step364562 : Forces 13 101 14 [1,6,11,0,9,10,4,12,8,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step281341 : Forces 13 101 13 [1,6,11,0,9,10,4,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step364560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281342 : Forces 13 101 13 [1,6,11,0,9,10,4,0,8,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192999 : Forces 13 101 12 [1,6,11,0,9,10,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281341⟩, True.intro⟩, step281342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281343 : Forces 13 101 13 [1,6,0,11,9,10,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281344 : Forces 13 101 13 [1,6,12,11,9,10,4,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step281345 : Forces 13 101 13 [1,6,0,11,9,10,4,12,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step281346 : Forces 13 101 13 [1,6,0,11,9,10,4,0,8,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step193000 : Forces 13 101 12 [1,6,0,11,9,10,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281345⟩, True.intro⟩, step281346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193001 : Forces 13 101 12 [1,6,0,0,9,10,4,11,8,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step193002 : Forces 13 101 12 [1,6,0,0,9,10,4,0,8,11,2,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step121031 : Forces 13 101 11 [1,6,0,0,9,10,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step192998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192999⟩, step193000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193001⟩, True.intro⟩, step193002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193003 : Forces 13 101 12 [1,6,0,0,9,0,4,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step193004 : Forces 13 101 12 [1,6,11,0,9,0,4,10,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step281347 : Forces 13 101 13 [1,6,0,11,9,0,4,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281348 : Forces 13 101 13 [1,6,12,11,9,0,4,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step364563 : Forces 13 101 14 [1,6,0,11,9,12,4,10,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step364564 : Forces 13 101 14 [1,6,13,11,9,12,4,10,8,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step364565 : Forces 13 101 14 [1,6,0,11,9,12,4,10,8,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step281349 : Forces 13 101 13 [1,6,0,11,9,12,4,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step364563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281350 : Forces 13 101 13 [1,6,0,11,9,0,4,10,8,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193005 : Forces 13 101 12 [1,6,0,11,9,0,4,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step281347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281348⟩, True.intro⟩, True.intro⟩, step281349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281351 : Forces 13 101 13 [1,6,0,0,9,11,4,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step281352 : Forces 13 101 13 [1,6,12,0,9,11,4,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step364566 : Forces 13 101 14 [1,6,0,12,9,11,4,10,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step364567 : Forces 13 101 14 [1,6,13,12,9,11,4,10,8,0,2,3] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step364568 : Forces 13 101 14 [1,6,0,12,9,11,4,10,8,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step281353 : Forces 13 101 13 [1,6,0,12,9,11,4,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step364566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281354 : Forces 13 101 13 [1,6,0,0,9,11,4,10,8,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193006 : Forces 13 101 12 [1,6,0,0,9,11,4,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step281351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281352⟩, step281353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193007 : Forces 13 101 12 [1,6,0,0,9,0,4,10,8,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step121032 : Forces 13 101 11 [1,6,0,0,9,0,4,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step193003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193004⟩, step193005⟩, True.intro⟩, step193006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121033 : Forces 13 101 11 [1,6,0,0,9,0,4,0,8,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step65890 : Forces 13 101 10 [1,6,0,0,9,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step121028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121029⟩, step121030⟩, True.intro⟩, step121031⟩, True.intro⟩, step121032⟩, True.intro⟩, step121033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121034 : Forces 13 101 11 [1,6,0,0,0,9,4,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step193008 : Forces 13 101 12 [1,6,10,0,0,9,4,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step281355 : Forces 13 101 13 [1,6,10,11,0,9,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step281356 : Forces 13 101 13 [1,6,10,11,12,9,4,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step281357 : Forces 13 101 13 [1,6,10,11,0,9,4,12,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step281358 : Forces 13 101 13 [1,6,10,11,0,9,4,0,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193009 : Forces 13 101 12 [1,6,10,11,0,9,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281356⟩, True.intro⟩, True.intro⟩, step281357⟩, True.intro⟩, step281358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281359 : Forces 13 101 13 [1,6,10,0,11,9,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411894 : Forces 13 101 15 [1,6,10,12,11,9,4,0,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411895 : Forces 13 101 15 [1,6,10,12,11,9,4,14,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step411896 : Forces 13 101 15 [1,6,10,12,11,9,4,0,8,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step364569 : Forces 13 101 14 [1,6,10,12,11,9,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step411894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411895⟩, True.intro⟩, step411896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281360 : Forces 13 101 13 [1,6,10,12,11,9,4,0,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364569
  decide +kernel

theorem step281361 : Forces 13 101 13 [1,6,10,0,11,9,4,12,8,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step281362 : Forces 13 101 13 [1,6,10,0,11,9,4,0,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193010 : Forces 13 101 12 [1,6,10,0,11,9,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281361⟩, True.intro⟩, step281362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281363 : Forces 13 101 13 [1,6,10,0,0,9,4,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step411897 : Forces 13 101 15 [1,6,10,12,0,9,4,11,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step411898 : Forces 13 101 15 [1,6,10,12,14,9,4,11,8,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step411899 : Forces 13 101 15 [1,6,10,12,0,9,4,11,8,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step364570 : Forces 13 101 14 [1,6,10,12,0,9,4,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step411897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281364 : Forces 13 101 13 [1,6,10,12,0,9,4,11,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364570
  decide +kernel

theorem step411900 : Forces 13 101 15 [1,6,10,0,12,9,4,11,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411901 : Forces 13 101 15 [1,6,10,14,12,9,4,11,8,0,2,3] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step411902 : Forces 13 101 15 [1,6,10,0,12,9,4,11,8,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step364571 : Forces 13 101 14 [1,6,10,0,12,9,4,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step411900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281365 : Forces 13 101 13 [1,6,10,0,12,9,4,11,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364571
  decide +kernel

theorem step281366 : Forces 13 101 13 [1,6,10,0,0,9,4,11,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193011 : Forces 13 101 12 [1,6,10,0,0,9,4,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step281363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281364⟩, step281365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193012 : Forces 13 101 12 [1,6,10,0,0,9,4,0,8,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121035 : Forces 13 101 11 [1,6,10,0,0,9,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step193008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193009⟩, step193010⟩, True.intro⟩, True.intro⟩, step193011⟩, True.intro⟩, step193012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193013 : Forces 13 101 12 [1,6,0,10,0,9,4,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step281367 : Forces 13 101 13 [1,6,11,10,0,9,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step281368 : Forces 13 101 13 [1,6,11,10,12,9,4,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step411903 : Forces 13 101 15 [1,6,11,10,0,9,4,12,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step411904 : Forces 13 101 15 [1,6,11,10,14,9,4,12,8,0,2,3] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step411905 : Forces 13 101 15 [1,6,11,10,0,9,4,12,8,14,2,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step364572 : Forces 13 101 14 [1,6,11,10,0,9,4,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step411903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281369 : Forces 13 101 13 [1,6,11,10,0,9,4,12,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364572
  decide +kernel

theorem step281370 : Forces 13 101 13 [1,6,11,10,0,9,4,0,8,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193014 : Forces 13 101 12 [1,6,11,10,0,9,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281368⟩, True.intro⟩, True.intro⟩, step281369⟩, True.intro⟩, step281370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281371 : Forces 13 101 13 [1,6,0,10,11,9,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step411906 : Forces 13 101 15 [1,6,12,10,11,9,4,0,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411907 : Forces 13 101 15 [1,6,12,10,11,9,4,14,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step411908 : Forces 13 101 15 [1,6,12,10,11,9,4,0,8,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step364573 : Forces 13 101 14 [1,6,12,10,11,9,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step411906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411907⟩, True.intro⟩, step411908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281372 : Forces 13 101 13 [1,6,12,10,11,9,4,0,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364573
  decide +kernel

theorem step281373 : Forces 13 101 13 [1,6,0,10,11,9,4,12,8,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step281374 : Forces 13 101 13 [1,6,0,10,11,9,4,0,8,12,2,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step193015 : Forces 13 101 12 [1,6,0,10,11,9,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281373⟩, True.intro⟩, step281374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281375 : Forces 13 101 13 [1,6,0,10,0,9,4,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step281376 : Forces 13 101 13 [1,6,12,10,0,9,4,11,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step411909 : Forces 13 101 15 [1,6,0,10,12,9,4,11,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411910 : Forces 13 101 15 [1,6,14,10,12,9,4,11,8,0,2,3] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step411911 : Forces 13 101 15 [1,6,0,10,12,9,4,11,8,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step364574 : Forces 13 101 14 [1,6,0,10,12,9,4,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step411909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281377 : Forces 13 101 13 [1,6,0,10,12,9,4,11,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364574
  decide +kernel

theorem step281378 : Forces 13 101 13 [1,6,0,10,0,9,4,11,8,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step193016 : Forces 13 101 12 [1,6,0,10,0,9,4,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step281375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281376⟩, True.intro⟩, step281377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193017 : Forces 13 101 12 [1,6,0,10,0,9,4,0,8,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step121036 : Forces 13 101 11 [1,6,0,10,0,9,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step193013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193014⟩, True.intro⟩, step193015⟩, True.intro⟩, True.intro⟩, step193016⟩, True.intro⟩, step193017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193018 : Forces 13 101 12 [1,6,0,0,10,9,4,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step281379 : Forces 13 101 13 [1,6,11,0,10,9,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step281380 : Forces 13 101 13 [1,6,11,12,10,9,4,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step411912 : Forces 13 101 15 [1,6,11,0,10,9,4,12,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411913 : Forces 13 101 15 [1,6,11,14,10,9,4,12,8,0,2,3] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step411914 : Forces 13 101 15 [1,6,11,0,10,9,4,12,8,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step364575 : Forces 13 101 14 [1,6,11,0,10,9,4,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step411912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281381 : Forces 13 101 13 [1,6,11,0,10,9,4,12,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364575
  decide +kernel

theorem step281382 : Forces 13 101 13 [1,6,11,0,10,9,4,0,8,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193019 : Forces 13 101 12 [1,6,11,0,10,9,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281381⟩, True.intro⟩, step281382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281383 : Forces 13 101 13 [1,6,0,11,10,9,4,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281384 : Forces 13 101 13 [1,6,12,11,10,9,4,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step411915 : Forces 13 101 15 [1,6,0,11,10,9,4,12,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411916 : Forces 13 101 15 [1,6,14,11,10,9,4,12,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step411917 : Forces 13 101 15 [1,6,0,11,10,9,4,12,8,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step364576 : Forces 13 101 14 [1,6,0,11,10,9,4,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step411915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281385 : Forces 13 101 13 [1,6,0,11,10,9,4,12,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364576
  decide +kernel

theorem step435717 : Forces 13 101 16 [1,6,0,11,10,9,4,0,8,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step435718 : Forces 13 101 16 [1,6,15,11,10,9,4,0,8,12,2,3] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step435719 : Forces 13 101 16 [1,6,0,11,10,9,4,15,8,12,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step411918 : Forces 13 101 15 [1,6,0,11,10,9,4,0,8,12,2,3] [] Required := by
  refine splitGap ?_ step435717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364577 : Forces 13 101 14 [1,6,0,11,10,9,4,0,8,12,2,3] [] Required := by
  refine advance 9 11 ?_ step411918
  decide +kernel

theorem step281386 : Forces 13 101 13 [1,6,0,11,10,9,4,0,8,12,2,3] [] Required := by
  refine advance 5 7 ?_ step364577
  decide +kernel

theorem step193020 : Forces 13 101 12 [1,6,0,11,10,9,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step281383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281385⟩, True.intro⟩, step281386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193021 : Forces 13 101 12 [1,6,0,0,10,9,4,11,8,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step193022 : Forces 13 101 12 [1,6,0,0,10,9,4,0,8,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step121037 : Forces 13 101 11 [1,6,0,0,10,9,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step193018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193019⟩, step193020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193021⟩, True.intro⟩, step193022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193023 : Forces 13 101 12 [1,6,0,0,0,9,4,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step193024 : Forces 13 101 12 [1,6,11,0,0,9,4,10,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step281387 : Forces 13 101 13 [1,6,0,11,0,9,4,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step281388 : Forces 13 101 13 [1,6,12,11,0,9,4,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step281389 : Forces 13 101 13 [1,6,0,11,12,9,4,10,8,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step281390 : Forces 13 101 13 [1,6,0,11,0,9,4,10,8,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193025 : Forces 13 101 12 [1,6,0,11,0,9,4,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step281387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281388⟩, True.intro⟩, step281389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281391 : Forces 13 101 13 [1,6,0,0,11,9,4,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step281392 : Forces 13 101 13 [1,6,12,0,11,9,4,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step281393 : Forces 13 101 13 [1,6,0,12,11,9,4,10,8,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step281394 : Forces 13 101 13 [1,6,0,0,11,9,4,10,8,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193026 : Forces 13 101 12 [1,6,0,0,11,9,4,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step281391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281392⟩, step281393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193027 : Forces 13 101 12 [1,6,0,0,0,9,4,10,8,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step121038 : Forces 13 101 11 [1,6,0,0,0,9,4,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step193023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193024⟩, step193025⟩, step193026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121039 : Forces 13 101 11 [1,6,0,0,0,9,4,0,8,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step65891 : Forces 13 101 10 [1,6,0,0,0,9,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step121034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121035⟩, step121036⟩, step121037⟩, True.intro⟩, True.intro⟩, step121038⟩, True.intro⟩, step121039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121040 : Forces 13 101 11 [1,6,0,0,0,0,4,9,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step121041 : Forces 13 101 11 [1,6,10,0,0,0,4,9,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step193028 : Forces 13 101 12 [1,6,0,10,0,0,4,9,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step193029 : Forces 13 101 12 [1,6,11,10,0,0,4,9,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step193030 : Forces 13 101 12 [1,6,0,10,11,0,4,9,8,0,2,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step281395 : Forces 13 101 13 [1,6,0,10,0,11,4,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step411919 : Forces 13 101 15 [1,6,12,10,0,11,4,9,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step411920 : Forces 13 101 15 [1,6,12,10,14,11,4,9,8,0,2,3] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step411921 : Forces 13 101 15 [1,6,12,10,0,11,4,9,8,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step364578 : Forces 13 101 14 [1,6,12,10,0,11,4,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step411919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281396 : Forces 13 101 13 [1,6,12,10,0,11,4,9,8,0,2,3] [] Required := by
  refine advance 6 8 ?_ step364578
  decide +kernel

theorem step411922 : Forces 13 101 15 [1,6,0,10,12,11,4,9,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411923 : Forces 13 101 15 [1,6,14,10,12,11,4,9,8,0,2,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step411924 : Forces 13 101 15 [1,6,0,10,12,11,4,9,8,14,2,3] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step364579 : Forces 13 101 14 [1,6,0,10,12,11,4,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step411922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281397 : Forces 13 101 13 [1,6,0,10,12,11,4,9,8,0,2,3] [] Required := by
  refine advance 6 8 ?_ step364579
  decide +kernel

theorem step281398 : Forces 13 101 13 [1,6,0,10,0,11,4,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step193031 : Forces 13 101 12 [1,6,0,10,0,11,4,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step281395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281396⟩, True.intro⟩, step281397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193032 : Forces 13 101 12 [1,6,0,10,0,0,4,9,8,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121042 : Forces 13 101 11 [1,6,0,10,0,0,4,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step193028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193029⟩, True.intro⟩, step193030⟩, step193031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193033 : Forces 13 101 12 [1,6,0,0,10,0,4,9,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step193034 : Forces 13 101 12 [1,6,11,0,10,0,4,9,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step193035 : Forces 13 101 12 [1,6,0,11,10,0,4,9,8,0,2,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step193036 : Forces 13 101 12 [1,6,0,0,10,11,4,9,8,0,2,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step193037 : Forces 13 101 12 [1,6,0,0,10,0,4,9,8,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121043 : Forces 13 101 11 [1,6,0,0,10,0,4,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step193033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193034⟩, step193035⟩, True.intro⟩, step193036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193038 : Forces 13 101 12 [1,6,0,0,0,10,4,9,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step193039 : Forces 13 101 12 [1,6,11,0,0,10,4,9,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step281399 : Forces 13 101 13 [1,6,0,11,0,10,4,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step281400 : Forces 13 101 13 [1,6,12,11,0,10,4,9,8,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step281401 : Forces 13 101 13 [1,6,0,11,12,10,4,9,8,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step281402 : Forces 13 101 13 [1,6,0,11,0,10,4,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step193040 : Forces 13 101 12 [1,6,0,11,0,10,4,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step281399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281400⟩, True.intro⟩, step281401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193041 : Forces 13 101 12 [1,6,0,0,11,10,4,9,8,0,2,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step193042 : Forces 13 101 12 [1,6,0,0,0,10,4,9,8,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121044 : Forces 13 101 11 [1,6,0,0,0,10,4,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step193038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193039⟩, step193040⟩, step193041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121045 : Forces 13 101 11 [1,6,0,0,0,0,4,9,8,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step65892 : Forces 13 101 10 [1,6,0,0,0,0,4,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step121040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121041⟩, step121042⟩, step121043⟩, step121044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65893 : Forces 13 101 10 [1,6,0,0,0,0,4,0,8,9,2,3] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step31107 : Forces 13 101 9 [1,6,0,0,0,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step65887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65888⟩, step65889⟩, step65890⟩, step65891⟩, True.intro⟩, step65892⟩, True.intro⟩, step65893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31108 : Forces 13 101 9 [1,6,0,0,0,0,4,0,0,8,2,3] [] Required := by
  refine priced 1 [(1,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step14161 : Forces 13 101 8 [1,0,6,0,0,0,4,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f1483162882),(1,p 0xcb299283913cd1083122082),(1,p 0x329a6420e3cd14840e1882)] ?_
  decide +kernel

end Pure13L101
