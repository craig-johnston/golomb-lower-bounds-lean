import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step61492 : Forces 13 101 10 [1,5,0,0,0,0,8,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step114276 : Forces 13 101 11 [1,5,9,0,0,0,8,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step182437 : Forces 13 101 12 [1,5,9,10,0,0,8,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step270200 : Forces 13 101 13 [1,5,9,10,11,0,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step358878 : Forces 13 101 14 [1,5,9,10,11,12,8,0,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step358879 : Forces 13 101 14 [1,5,9,10,11,12,8,13,2,0,4,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step358880 : Forces 13 101 14 [1,5,9,10,11,12,8,0,2,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step270201 : Forces 13 101 13 [1,5,9,10,11,12,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step358878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358879⟩, True.intro⟩, step358880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270202 : Forces 13 101 13 [1,5,9,10,11,0,8,12,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step270203 : Forces 13 101 13 [1,5,9,10,11,0,8,0,2,12,4,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step182438 : Forces 13 101 12 [1,5,9,10,11,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270201⟩, True.intro⟩, step270202⟩, True.intro⟩, step270203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182439 : Forces 13 101 12 [1,5,9,10,0,11,8,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step182440 : Forces 13 101 12 [1,5,9,10,0,0,8,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step182441 : Forces 13 101 12 [1,5,9,10,0,0,8,0,2,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step114277 : Forces 13 101 11 [1,5,9,10,0,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182438⟩, step182439⟩, True.intro⟩, step182440⟩, True.intro⟩, step182441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182442 : Forces 13 101 12 [1,5,9,0,10,0,8,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step270204 : Forces 13 101 13 [1,5,9,11,10,0,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step270205 : Forces 13 101 13 [1,5,9,11,10,12,8,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step270206 : Forces 13 101 13 [1,5,9,11,10,0,8,12,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step270207 : Forces 13 101 13 [1,5,9,11,10,0,8,0,2,12,4,3] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step182443 : Forces 13 101 12 [1,5,9,11,10,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270205⟩, True.intro⟩, step270206⟩, True.intro⟩, step270207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270208 : Forces 13 101 13 [1,5,9,0,10,11,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270209 : Forces 13 101 13 [1,5,9,12,10,11,8,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step270210 : Forces 13 101 13 [1,5,9,0,10,11,8,12,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step270211 : Forces 13 101 13 [1,5,9,0,10,11,8,0,2,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step182444 : Forces 13 101 12 [1,5,9,0,10,11,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270210⟩, True.intro⟩, step270211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270212 : Forces 13 101 13 [1,5,9,0,10,0,8,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step270213 : Forces 13 101 13 [1,5,9,12,10,0,8,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step445204 : Forces 13 101 17 [1,5,9,0,10,12,8,11,2,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445205 : Forces 13 101 17 [1,5,9,16,10,12,8,11,2,0,4,3] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step445206 : Forces 13 101 17 [1,5,9,0,10,12,8,11,2,16,4,3] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step434198 : Forces 13 101 16 [1,5,9,0,10,12,8,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step445204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408933 : Forces 13 101 15 [1,5,9,0,10,12,8,11,2,0,4,3] [] Required := by
  refine advance 0 3 ?_ step434198
  decide +kernel

theorem step358881 : Forces 13 101 14 [1,5,9,0,10,12,8,11,2,0,4,3] [] Required := by
  refine advance 1 3 ?_ step408933
  decide +kernel

theorem step270214 : Forces 13 101 13 [1,5,9,0,10,12,8,11,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358881
  decide +kernel

theorem step270215 : Forces 13 101 13 [1,5,9,0,10,0,8,11,2,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step182445 : Forces 13 101 12 [1,5,9,0,10,0,8,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270213⟩, True.intro⟩, step270214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182446 : Forces 13 101 12 [1,5,9,0,10,0,8,0,2,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step114278 : Forces 13 101 11 [1,5,9,0,10,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182443⟩, True.intro⟩, step182444⟩, True.intro⟩, step182445⟩, True.intro⟩, step182446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182447 : Forces 13 101 12 [1,5,9,0,0,10,8,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step270216 : Forces 13 101 13 [1,5,9,11,0,10,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step358882 : Forces 13 101 14 [1,5,9,11,12,10,8,0,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step358883 : Forces 13 101 14 [1,5,9,11,12,10,8,13,2,0,4,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step358884 : Forces 13 101 14 [1,5,9,11,12,10,8,0,2,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step270217 : Forces 13 101 13 [1,5,9,11,12,10,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step358882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358883⟩, True.intro⟩, step358884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270218 : Forces 13 101 13 [1,5,9,11,0,10,8,12,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step270219 : Forces 13 101 13 [1,5,9,11,0,10,8,0,2,12,4,3] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step182448 : Forces 13 101 12 [1,5,9,11,0,10,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270217⟩, True.intro⟩, True.intro⟩, step270218⟩, True.intro⟩, step270219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270220 : Forces 13 101 13 [1,5,9,0,11,10,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270221 : Forces 13 101 13 [1,5,9,12,11,10,8,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step270222 : Forces 13 101 13 [1,5,9,0,11,10,8,12,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step270223 : Forces 13 101 13 [1,5,9,0,11,10,8,0,2,12,4,3] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step182449 : Forces 13 101 12 [1,5,9,0,11,10,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270222⟩, True.intro⟩, step270223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182450 : Forces 13 101 12 [1,5,9,0,0,10,8,11,2,0,4,3] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e58841842082102),(2857,p 0x162108)] ?_
  decide +kernel

theorem step182451 : Forces 13 101 12 [1,5,9,0,0,10,8,0,2,11,4,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step114279 : Forces 13 101 11 [1,5,9,0,0,10,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182448⟩, step182449⟩, True.intro⟩, True.intro⟩, step182450⟩, True.intro⟩, step182451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114280 : Forces 13 101 11 [1,5,9,0,0,0,8,10,2,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c99e68a41842082102),(3,p 0x6962108)] ?_
  decide +kernel

theorem step114281 : Forces 13 101 11 [1,5,9,0,0,0,8,0,2,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step61493 : Forces 13 101 10 [1,5,9,0,0,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114277⟩, step114278⟩, step114279⟩, True.intro⟩, step114280⟩, True.intro⟩, step114281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114282 : Forces 13 101 11 [1,5,0,9,0,0,8,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step182452 : Forces 13 101 12 [1,5,10,9,0,0,8,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step270224 : Forces 13 101 13 [1,5,10,9,11,0,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step270225 : Forces 13 101 13 [1,5,10,9,11,12,8,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step270226 : Forces 13 101 13 [1,5,10,9,11,0,8,12,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step270227 : Forces 13 101 13 [1,5,10,9,11,0,8,0,2,12,4,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step182453 : Forces 13 101 12 [1,5,10,9,11,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270225⟩, True.intro⟩, step270226⟩, True.intro⟩, step270227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182454 : Forces 13 101 12 [1,5,10,9,0,11,8,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step182455 : Forces 13 101 12 [1,5,10,9,0,0,8,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step182456 : Forces 13 101 12 [1,5,10,9,0,0,8,0,2,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step114283 : Forces 13 101 11 [1,5,10,9,0,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182453⟩, step182454⟩, True.intro⟩, step182455⟩, True.intro⟩, step182456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182457 : Forces 13 101 12 [1,5,0,9,10,0,8,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step270228 : Forces 13 101 13 [1,5,11,9,10,0,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step270229 : Forces 13 101 13 [1,5,11,9,10,12,8,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step270230 : Forces 13 101 13 [1,5,11,9,10,0,8,12,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step270231 : Forces 13 101 13 [1,5,11,9,10,0,8,0,2,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step182458 : Forces 13 101 12 [1,5,11,9,10,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270229⟩, True.intro⟩, step270230⟩, True.intro⟩, step270231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182459 : Forces 13 101 12 [1,5,0,9,10,11,8,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step182460 : Forces 13 101 12 [1,5,0,9,10,0,8,11,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step182461 : Forces 13 101 12 [1,5,0,9,10,0,8,0,2,11,4,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a24318818c2)] ?_
  decide +kernel

theorem step114284 : Forces 13 101 11 [1,5,0,9,10,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182458⟩, True.intro⟩, True.intro⟩, step182459⟩, True.intro⟩, step182460⟩, True.intro⟩, step182461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182462 : Forces 13 101 12 [1,5,0,9,0,10,8,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step270232 : Forces 13 101 13 [1,5,11,9,0,10,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step358885 : Forces 13 101 14 [1,5,11,9,12,10,8,0,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step358886 : Forces 13 101 14 [1,5,11,9,12,10,8,13,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step358887 : Forces 13 101 14 [1,5,11,9,12,10,8,0,2,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step270233 : Forces 13 101 13 [1,5,11,9,12,10,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step358885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358886⟩, True.intro⟩, step358887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270234 : Forces 13 101 13 [1,5,11,9,0,10,8,12,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step270235 : Forces 13 101 13 [1,5,11,9,0,10,8,0,2,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step182463 : Forces 13 101 12 [1,5,11,9,0,10,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270233⟩, True.intro⟩, True.intro⟩, step270234⟩, True.intro⟩, step270235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270236 : Forces 13 101 13 [1,5,0,9,11,10,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270237 : Forces 13 101 13 [1,5,12,9,11,10,8,0,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step270238 : Forces 13 101 13 [1,5,0,9,11,10,8,12,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step270239 : Forces 13 101 13 [1,5,0,9,11,10,8,0,2,12,4,3] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step182464 : Forces 13 101 12 [1,5,0,9,11,10,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270238⟩, True.intro⟩, step270239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270240 : Forces 13 101 13 [1,5,0,9,0,10,8,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270241 : Forces 13 101 13 [1,5,12,9,0,10,8,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step270242 : Forces 13 101 13 [1,5,0,9,12,10,8,11,2,0,4,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step270243 : Forces 13 101 13 [1,5,0,9,0,10,8,11,2,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step182465 : Forces 13 101 12 [1,5,0,9,0,10,8,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270241⟩, True.intro⟩, step270242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182466 : Forces 13 101 12 [1,5,0,9,0,10,8,0,2,11,4,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step114285 : Forces 13 101 11 [1,5,0,9,0,10,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182463⟩, True.intro⟩, step182464⟩, True.intro⟩, True.intro⟩, step182465⟩, True.intro⟩, step182466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182467 : Forces 13 101 12 [1,5,0,9,0,0,8,10,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step182468 : Forces 13 101 12 [1,5,11,9,0,0,8,10,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step182469 : Forces 13 101 12 [1,5,0,9,11,0,8,10,2,0,4,3] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step358888 : Forces 13 101 14 [1,5,0,9,0,11,8,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step358889 : Forces 13 101 14 [1,5,13,9,0,11,8,10,2,0,4,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step408934 : Forces 13 101 15 [1,5,0,9,13,11,8,10,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408935 : Forces 13 101 15 [1,5,14,9,13,11,8,10,2,0,4,3] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step408936 : Forces 13 101 15 [1,5,0,9,13,11,8,10,2,14,4,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step358890 : Forces 13 101 14 [1,5,0,9,13,11,8,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step408934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358891 : Forces 13 101 14 [1,5,0,9,0,11,8,10,2,13,4,3] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step270244 : Forces 13 101 13 [1,5,0,9,0,11,8,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358889⟩, True.intro⟩, step358890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182470 : Forces 13 101 12 [1,5,0,9,0,11,8,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step270244
  decide +kernel

theorem step182471 : Forces 13 101 12 [1,5,0,9,0,0,8,10,2,11,4,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step114286 : Forces 13 101 11 [1,5,0,9,0,0,8,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step182467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182468⟩, True.intro⟩, step182469⟩, step182470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114287 : Forces 13 101 11 [1,5,0,9,0,0,8,0,2,10,4,3] [] Required := by
  refine priced 3 [(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step61494 : Forces 13 101 10 [1,5,0,9,0,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114283⟩, True.intro⟩, step114284⟩, step114285⟩, True.intro⟩, step114286⟩, True.intro⟩, step114287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114288 : Forces 13 101 11 [1,5,0,0,9,0,8,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step182472 : Forces 13 101 12 [1,5,10,0,9,0,8,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step270245 : Forces 13 101 13 [1,5,10,11,9,0,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step270246 : Forces 13 101 13 [1,5,10,11,9,12,8,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step270247 : Forces 13 101 13 [1,5,10,11,9,0,8,12,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step270248 : Forces 13 101 13 [1,5,10,11,9,0,8,0,2,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step182473 : Forces 13 101 12 [1,5,10,11,9,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270246⟩, True.intro⟩, step270247⟩, True.intro⟩, step270248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270249 : Forces 13 101 13 [1,5,10,0,9,11,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270250 : Forces 13 101 13 [1,5,10,12,9,11,8,0,2,0,4,3] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step270251 : Forces 13 101 13 [1,5,10,0,9,11,8,12,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step270252 : Forces 13 101 13 [1,5,10,0,9,11,8,0,2,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step182474 : Forces 13 101 12 [1,5,10,0,9,11,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270251⟩, True.intro⟩, step270252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270253 : Forces 13 101 13 [1,5,10,0,9,0,8,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step270254 : Forces 13 101 13 [1,5,10,12,9,0,8,11,2,0,4,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step270255 : Forces 13 101 13 [1,5,10,0,9,12,8,11,2,0,4,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step270256 : Forces 13 101 13 [1,5,10,0,9,0,8,11,2,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step182475 : Forces 13 101 12 [1,5,10,0,9,0,8,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270254⟩, True.intro⟩, step270255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182476 : Forces 13 101 12 [1,5,10,0,9,0,8,0,2,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step114289 : Forces 13 101 11 [1,5,10,0,9,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182473⟩, True.intro⟩, step182474⟩, True.intro⟩, step182475⟩, True.intro⟩, step182476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182477 : Forces 13 101 12 [1,5,0,10,9,0,8,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step270257 : Forces 13 101 13 [1,5,11,10,9,0,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step270258 : Forces 13 101 13 [1,5,11,10,9,12,8,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step358892 : Forces 13 101 14 [1,5,11,10,9,0,8,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step358893 : Forces 13 101 14 [1,5,11,10,9,13,8,12,2,0,4,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step358894 : Forces 13 101 14 [1,5,11,10,9,0,8,12,2,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step270259 : Forces 13 101 13 [1,5,11,10,9,0,8,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270260 : Forces 13 101 13 [1,5,11,10,9,0,8,0,2,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step182478 : Forces 13 101 12 [1,5,11,10,9,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270258⟩, True.intro⟩, step270259⟩, True.intro⟩, step270260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182479 : Forces 13 101 12 [1,5,0,10,9,11,8,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step182480 : Forces 13 101 12 [1,5,0,10,9,0,8,11,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step182481 : Forces 13 101 12 [1,5,0,10,9,0,8,0,2,11,4,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a24318818c2)] ?_
  decide +kernel

theorem step114290 : Forces 13 101 11 [1,5,0,10,9,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182478⟩, True.intro⟩, True.intro⟩, step182479⟩, True.intro⟩, step182480⟩, True.intro⟩, step182481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182482 : Forces 13 101 12 [1,5,0,0,9,10,8,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step270261 : Forces 13 101 13 [1,5,11,0,9,10,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step358895 : Forces 13 101 14 [1,5,11,12,9,10,8,0,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step358896 : Forces 13 101 14 [1,5,11,12,9,10,8,13,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step358897 : Forces 13 101 14 [1,5,11,12,9,10,8,0,2,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step270262 : Forces 13 101 13 [1,5,11,12,9,10,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step358895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358896⟩, True.intro⟩, step358897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358898 : Forces 13 101 14 [1,5,11,0,9,10,8,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step358899 : Forces 13 101 14 [1,5,11,13,9,10,8,12,2,0,4,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step358900 : Forces 13 101 14 [1,5,11,0,9,10,8,12,2,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step270263 : Forces 13 101 13 [1,5,11,0,9,10,8,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270264 : Forces 13 101 13 [1,5,11,0,9,10,8,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step182483 : Forces 13 101 12 [1,5,11,0,9,10,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270263⟩, True.intro⟩, step270264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270265 : Forces 13 101 13 [1,5,0,11,9,10,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270266 : Forces 13 101 13 [1,5,12,11,9,10,8,0,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step270267 : Forces 13 101 13 [1,5,0,11,9,10,8,12,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step270268 : Forces 13 101 13 [1,5,0,11,9,10,8,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step182484 : Forces 13 101 12 [1,5,0,11,9,10,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270267⟩, True.intro⟩, step270268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182485 : Forces 13 101 12 [1,5,0,0,9,10,8,11,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step182486 : Forces 13 101 12 [1,5,0,0,9,10,8,0,2,11,4,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step114291 : Forces 13 101 11 [1,5,0,0,9,10,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182483⟩, step182484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182485⟩, True.intro⟩, step182486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182487 : Forces 13 101 12 [1,5,0,0,9,0,8,10,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step358901 : Forces 13 101 14 [1,5,11,0,9,0,8,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step408937 : Forces 13 101 15 [1,5,11,13,9,0,8,10,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step408938 : Forces 13 101 15 [1,5,11,13,9,14,8,10,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step408939 : Forces 13 101 15 [1,5,11,13,9,0,8,10,2,14,4,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step358902 : Forces 13 101 14 [1,5,11,13,9,0,8,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step408937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408940 : Forces 13 101 15 [1,5,11,0,9,13,8,10,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step408941 : Forces 13 101 15 [1,5,11,14,9,13,8,10,2,0,4,3] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step408942 : Forces 13 101 15 [1,5,11,0,9,13,8,10,2,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step358903 : Forces 13 101 14 [1,5,11,0,9,13,8,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step408940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358904 : Forces 13 101 14 [1,5,11,0,9,0,8,10,2,13,4,3] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step270269 : Forces 13 101 13 [1,5,11,0,9,0,8,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358902⟩, True.intro⟩, step358903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182488 : Forces 13 101 12 [1,5,11,0,9,0,8,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step270269
  decide +kernel

theorem step182489 : Forces 13 101 12 [1,5,0,11,9,0,8,10,2,0,4,3] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step182490 : Forces 13 101 12 [1,5,0,0,9,11,8,10,2,0,4,3] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step182491 : Forces 13 101 12 [1,5,0,0,9,0,8,10,2,11,4,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step114292 : Forces 13 101 11 [1,5,0,0,9,0,8,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step182487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182488⟩, step182489⟩, True.intro⟩, step182490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114293 : Forces 13 101 11 [1,5,0,0,9,0,8,0,2,10,4,3] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628b2c318818c2),(1,p 0x63182108)] ?_
  decide +kernel

theorem step61495 : Forces 13 101 10 [1,5,0,0,9,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114289⟩, step114290⟩, True.intro⟩, step114291⟩, True.intro⟩, step114292⟩, True.intro⟩, step114293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114294 : Forces 13 101 11 [1,5,0,0,0,9,8,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step182492 : Forces 13 101 12 [1,5,10,0,0,9,8,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step270270 : Forces 13 101 13 [1,5,10,11,0,9,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step270271 : Forces 13 101 13 [1,5,10,11,12,9,8,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step358905 : Forces 13 101 14 [1,5,10,11,0,9,8,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step358906 : Forces 13 101 14 [1,5,10,11,13,9,8,12,2,0,4,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step358907 : Forces 13 101 14 [1,5,10,11,0,9,8,12,2,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step270272 : Forces 13 101 13 [1,5,10,11,0,9,8,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270273 : Forces 13 101 13 [1,5,10,11,0,9,8,0,2,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step182493 : Forces 13 101 12 [1,5,10,11,0,9,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270271⟩, True.intro⟩, True.intro⟩, step270272⟩, True.intro⟩, step270273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270274 : Forces 13 101 13 [1,5,10,0,11,9,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270275 : Forces 13 101 13 [1,5,10,12,11,9,8,0,2,0,4,3] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step270276 : Forces 13 101 13 [1,5,10,0,11,9,8,12,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step270277 : Forces 13 101 13 [1,5,10,0,11,9,8,0,2,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step182494 : Forces 13 101 12 [1,5,10,0,11,9,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270276⟩, True.intro⟩, step270277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270278 : Forces 13 101 13 [1,5,10,0,0,9,8,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step270279 : Forces 13 101 13 [1,5,10,12,0,9,8,11,2,0,4,3] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step270280 : Forces 13 101 13 [1,5,10,0,12,9,8,11,2,0,4,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step270281 : Forces 13 101 13 [1,5,10,0,0,9,8,11,2,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step182495 : Forces 13 101 12 [1,5,10,0,0,9,8,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270279⟩, step270280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182496 : Forces 13 101 12 [1,5,10,0,0,9,8,0,2,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step114295 : Forces 13 101 11 [1,5,10,0,0,9,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182493⟩, step182494⟩, True.intro⟩, True.intro⟩, step182495⟩, True.intro⟩, step182496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182497 : Forces 13 101 12 [1,5,0,10,0,9,8,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step182498 : Forces 13 101 12 [1,5,11,10,0,9,8,0,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step270282 : Forces 13 101 13 [1,5,0,10,11,9,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270283 : Forces 13 101 13 [1,5,12,10,11,9,8,0,2,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step270284 : Forces 13 101 13 [1,5,0,10,11,9,8,12,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step270285 : Forces 13 101 13 [1,5,0,10,11,9,8,0,2,12,4,3] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step182499 : Forces 13 101 12 [1,5,0,10,11,9,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270284⟩, True.intro⟩, step270285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270286 : Forces 13 101 13 [1,5,0,10,0,9,8,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270287 : Forces 13 101 13 [1,5,12,10,0,9,8,11,2,0,4,3] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step270288 : Forces 13 101 13 [1,5,0,10,12,9,8,11,2,0,4,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step270289 : Forces 13 101 13 [1,5,0,10,0,9,8,11,2,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step182500 : Forces 13 101 12 [1,5,0,10,0,9,8,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270287⟩, True.intro⟩, step270288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182501 : Forces 13 101 12 [1,5,0,10,0,9,8,0,2,11,4,3] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step114296 : Forces 13 101 11 [1,5,0,10,0,9,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182498⟩, True.intro⟩, step182499⟩, True.intro⟩, True.intro⟩, step182500⟩, True.intro⟩, step182501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182502 : Forces 13 101 12 [1,5,0,0,10,9,8,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step182503 : Forces 13 101 12 [1,5,11,0,10,9,8,0,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step270290 : Forces 13 101 13 [1,5,0,11,10,9,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270291 : Forces 13 101 13 [1,5,12,11,10,9,8,0,2,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step358908 : Forces 13 101 14 [1,5,0,11,10,9,8,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step358909 : Forces 13 101 14 [1,5,13,11,10,9,8,12,2,0,4,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step358910 : Forces 13 101 14 [1,5,0,11,10,9,8,12,2,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step270292 : Forces 13 101 13 [1,5,0,11,10,9,8,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270293 : Forces 13 101 13 [1,5,0,11,10,9,8,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step182504 : Forces 13 101 12 [1,5,0,11,10,9,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270292⟩, True.intro⟩, step270293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182505 : Forces 13 101 12 [1,5,0,0,10,9,8,11,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step182506 : Forces 13 101 12 [1,5,0,0,10,9,8,0,2,11,4,3] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step114297 : Forces 13 101 11 [1,5,0,0,10,9,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182503⟩, step182504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182505⟩, True.intro⟩, step182506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182507 : Forces 13 101 12 [1,5,0,0,0,9,8,10,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step182508 : Forces 13 101 12 [1,5,11,0,0,9,8,10,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step358911 : Forces 13 101 14 [1,5,0,11,0,9,8,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step358912 : Forces 13 101 14 [1,5,13,11,0,9,8,10,2,0,4,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step408943 : Forces 13 101 15 [1,5,0,11,13,9,8,10,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408944 : Forces 13 101 15 [1,5,14,11,13,9,8,10,2,0,4,3] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step408945 : Forces 13 101 15 [1,5,0,11,13,9,8,10,2,14,4,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step358913 : Forces 13 101 14 [1,5,0,11,13,9,8,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step408943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358914 : Forces 13 101 14 [1,5,0,11,0,9,8,10,2,13,4,3] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step270294 : Forces 13 101 13 [1,5,0,11,0,9,8,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358912⟩, True.intro⟩, step358913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182509 : Forces 13 101 12 [1,5,0,11,0,9,8,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step270294
  decide +kernel

theorem step182510 : Forces 13 101 12 [1,5,0,0,11,9,8,10,2,0,4,3] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step182511 : Forces 13 101 12 [1,5,0,0,0,9,8,10,2,11,4,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step114298 : Forces 13 101 11 [1,5,0,0,0,9,8,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step182507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182508⟩, step182509⟩, step182510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114299 : Forces 13 101 11 [1,5,0,0,0,9,8,0,2,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step61496 : Forces 13 101 10 [1,5,0,0,0,9,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114295⟩, step114296⟩, step114297⟩, True.intro⟩, True.intro⟩, step114298⟩, True.intro⟩, step114299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61497 : Forces 13 101 10 [1,5,0,0,0,0,8,9,2,0,4,3] [] Required := by
  refine priced 10001 [(455,p 0x326292314818a3934cd2c518828c2),(454,p 0x326292314814a3933cd2c418820c2),(2727,p 0x1a59218c6)] ?_
  decide +kernel

theorem step61498 : Forces 13 101 10 [1,5,0,0,0,0,8,0,2,9,4,3] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step28858 : Forces 13 101 9 [1,5,0,0,0,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61493⟩, step61494⟩, step61495⟩, step61496⟩, True.intro⟩, step61497⟩, True.intro⟩, step61498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28859 : Forces 13 101 9 [1,5,0,0,0,0,0,8,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904d33cd2c418820c2),(2,p 0x79a59218c6)] ?_
  decide +kernel

theorem step28860 : Forces 13 101 9 [1,5,0,0,0,0,0,0,2,8,4,3] [] Required := by
  refine priced 3 [(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
