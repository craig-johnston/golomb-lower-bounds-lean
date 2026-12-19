import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step64099 : Forces 13 101 10 [1,7,0,0,0,0,5,0,3,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step118231 : Forces 13 101 11 [1,7,9,0,0,0,5,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step188437 : Forces 13 101 12 [1,7,9,10,0,0,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step276120 : Forces 13 101 13 [1,7,9,10,11,0,5,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step276121 : Forces 13 101 13 [1,7,9,10,11,12,5,0,3,0,2,4] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step276122 : Forces 13 101 13 [1,7,9,10,11,0,5,12,3,0,2,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step276123 : Forces 13 101 13 [1,7,9,10,11,0,5,0,3,12,2,4] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step188438 : Forces 13 101 12 [1,7,9,10,11,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276121⟩, True.intro⟩, step276122⟩, True.intro⟩, step276123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188439 : Forces 13 101 12 [1,7,9,10,0,11,5,0,3,0,2,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step188440 : Forces 13 101 12 [1,7,9,10,0,0,5,11,3,0,2,4] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step188441 : Forces 13 101 12 [1,7,9,10,0,0,5,0,3,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step118232 : Forces 13 101 11 [1,7,9,10,0,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188438⟩, step188439⟩, True.intro⟩, step188440⟩, True.intro⟩, step188441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188442 : Forces 13 101 12 [1,7,9,0,10,0,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step276124 : Forces 13 101 13 [1,7,9,11,10,0,5,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step276125 : Forces 13 101 13 [1,7,9,11,10,12,5,0,3,0,2,4] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step276126 : Forces 13 101 13 [1,7,9,11,10,0,5,12,3,0,2,4] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step276127 : Forces 13 101 13 [1,7,9,11,10,0,5,0,3,12,2,4] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step188443 : Forces 13 101 12 [1,7,9,11,10,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276125⟩, True.intro⟩, step276126⟩, True.intro⟩, step276127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188444 : Forces 13 101 12 [1,7,9,0,10,11,5,0,3,0,2,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step188445 : Forces 13 101 12 [1,7,9,0,10,0,5,11,3,0,2,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step188446 : Forces 13 101 12 [1,7,9,0,10,0,5,0,3,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step118233 : Forces 13 101 11 [1,7,9,0,10,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188443⟩, True.intro⟩, step188444⟩, True.intro⟩, step188445⟩, True.intro⟩, step188446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188447 : Forces 13 101 12 [1,7,9,0,0,10,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step188448 : Forces 13 101 12 [1,7,9,11,0,10,5,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step276128 : Forces 13 101 13 [1,7,9,0,11,10,5,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276129 : Forces 13 101 13 [1,7,9,12,11,10,5,0,3,0,2,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step276130 : Forces 13 101 13 [1,7,9,0,11,10,5,12,3,0,2,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step276131 : Forces 13 101 13 [1,7,9,0,11,10,5,0,3,12,2,4] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step188449 : Forces 13 101 12 [1,7,9,0,11,10,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276130⟩, True.intro⟩, step276131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188450 : Forces 13 101 12 [1,7,9,0,0,10,5,11,3,0,2,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step188451 : Forces 13 101 12 [1,7,9,0,0,10,5,0,3,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step118234 : Forces 13 101 11 [1,7,9,0,0,10,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188448⟩, step188449⟩, True.intro⟩, True.intro⟩, step188450⟩, True.intro⟩, step188451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118235 : Forces 13 101 11 [1,7,9,0,0,0,5,10,3,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c9a678a41852082902),(834,p 0x7962108)] ?_
  decide +kernel

theorem step118236 : Forces 13 101 11 [1,7,9,0,0,0,5,0,3,10,2,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step64100 : Forces 13 101 10 [1,7,9,0,0,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118232⟩, step118233⟩, step118234⟩, True.intro⟩, step118235⟩, True.intro⟩, step118236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118237 : Forces 13 101 11 [1,7,0,9,0,0,5,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step188452 : Forces 13 101 12 [1,7,10,9,0,0,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step276132 : Forces 13 101 13 [1,7,10,9,11,0,5,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step276133 : Forces 13 101 13 [1,7,10,9,11,12,5,0,3,0,2,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step276134 : Forces 13 101 13 [1,7,10,9,11,0,5,12,3,0,2,4] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step276135 : Forces 13 101 13 [1,7,10,9,11,0,5,0,3,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step188453 : Forces 13 101 12 [1,7,10,9,11,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276133⟩, True.intro⟩, step276134⟩, True.intro⟩, step276135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188454 : Forces 13 101 12 [1,7,10,9,0,11,5,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step188455 : Forces 13 101 12 [1,7,10,9,0,0,5,11,3,0,2,4] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step188456 : Forces 13 101 12 [1,7,10,9,0,0,5,0,3,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step118238 : Forces 13 101 11 [1,7,10,9,0,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188453⟩, step188454⟩, True.intro⟩, step188455⟩, True.intro⟩, step188456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188457 : Forces 13 101 12 [1,7,0,9,10,0,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step188458 : Forces 13 101 12 [1,7,11,9,10,0,5,0,3,0,2,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step276136 : Forces 13 101 13 [1,7,0,9,10,11,5,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276137 : Forces 13 101 13 [1,7,12,9,10,11,5,0,3,0,2,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step276138 : Forces 13 101 13 [1,7,0,9,10,11,5,12,3,0,2,4] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step276139 : Forces 13 101 13 [1,7,0,9,10,11,5,0,3,12,2,4] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step188459 : Forces 13 101 12 [1,7,0,9,10,11,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276138⟩, True.intro⟩, step276139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188460 : Forces 13 101 12 [1,7,0,9,10,0,5,11,3,0,2,4] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step188461 : Forces 13 101 12 [1,7,0,9,10,0,5,0,3,11,2,4] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step118239 : Forces 13 101 11 [1,7,0,9,10,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188458⟩, True.intro⟩, True.intro⟩, step188459⟩, True.intro⟩, step188460⟩, True.intro⟩, step188461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188462 : Forces 13 101 12 [1,7,0,9,0,10,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step188463 : Forces 13 101 12 [1,7,11,9,0,10,5,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step276140 : Forces 13 101 13 [1,7,0,9,11,10,5,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276141 : Forces 13 101 13 [1,7,12,9,11,10,5,0,3,0,2,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step276142 : Forces 13 101 13 [1,7,0,9,11,10,5,12,3,0,2,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step276143 : Forces 13 101 13 [1,7,0,9,11,10,5,0,3,12,2,4] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step188464 : Forces 13 101 12 [1,7,0,9,11,10,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276142⟩, True.intro⟩, step276143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188465 : Forces 13 101 12 [1,7,0,9,0,10,5,11,3,0,2,4] [] Required := by
  refine priced 10000 [(435,p 0x64c52462902d4726394834518828c2),(435,p 0x1931491e31482c418820c2),(434,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step188466 : Forces 13 101 12 [1,7,0,9,0,10,5,0,3,11,2,4] [] Required := by
  refine priced 10001 [(526,p 0x2e4a0e21061e39482c418820c2),(527,p 0x2e4a0e21061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step118240 : Forces 13 101 11 [1,7,0,9,0,10,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188463⟩, True.intro⟩, step188464⟩, True.intro⟩, True.intro⟩, step188465⟩, True.intro⟩, step188466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118241 : Forces 13 101 11 [1,7,0,9,0,0,5,10,3,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c9a639482c518828c2),(834,p 0x3c529418c6)] ?_
  decide +kernel

theorem step118242 : Forces 13 101 11 [1,7,0,9,0,0,5,0,3,10,2,4] [] Required := by
  refine priced 10002 [(278,p 0x64c41c9a239482c518828c2),(833,p 0x54941c89e39482c418820c2),(278,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step64101 : Forces 13 101 10 [1,7,0,9,0,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118238⟩, True.intro⟩, step118239⟩, step118240⟩, True.intro⟩, step118241⟩, True.intro⟩, step118242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118243 : Forces 13 101 11 [1,7,0,0,9,0,5,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step188467 : Forces 13 101 12 [1,7,10,0,9,0,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step276144 : Forces 13 101 13 [1,7,10,11,9,0,5,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step276145 : Forces 13 101 13 [1,7,10,11,9,12,5,0,3,0,2,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step276146 : Forces 13 101 13 [1,7,10,11,9,0,5,12,3,0,2,4] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step276147 : Forces 13 101 13 [1,7,10,11,9,0,5,0,3,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step188468 : Forces 13 101 12 [1,7,10,11,9,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276145⟩, True.intro⟩, step276146⟩, True.intro⟩, step276147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276148 : Forces 13 101 13 [1,7,10,0,9,11,5,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361522 : Forces 13 101 14 [1,7,10,12,9,11,5,0,3,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step361523 : Forces 13 101 14 [1,7,10,12,9,11,5,13,3,0,2,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step361524 : Forces 13 101 14 [1,7,10,12,9,11,5,0,3,13,2,4] [] Required := by
  refine collision 2 4 8 12 22 ?_
  decide +kernel

theorem step276149 : Forces 13 101 13 [1,7,10,12,9,11,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step361522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361523⟩, True.intro⟩, step361524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276150 : Forces 13 101 13 [1,7,10,0,9,11,5,12,3,0,2,4] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step276151 : Forces 13 101 13 [1,7,10,0,9,11,5,0,3,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step188469 : Forces 13 101 12 [1,7,10,0,9,11,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276150⟩, True.intro⟩, step276151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188470 : Forces 13 101 12 [1,7,10,0,9,0,5,11,3,0,2,4] [] Required := by
  refine priced 9996 [(104,p 0xc98a48c520628e4c931499041872083902),(729,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step188471 : Forces 13 101 12 [1,7,10,0,9,0,5,0,3,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step118244 : Forces 13 101 11 [1,7,10,0,9,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188468⟩, True.intro⟩, step188469⟩, True.intro⟩, step188470⟩, True.intro⟩, step188471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188472 : Forces 13 101 12 [1,7,0,10,9,0,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step188473 : Forces 13 101 12 [1,7,11,10,9,0,5,0,3,0,2,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step276152 : Forces 13 101 13 [1,7,0,10,9,11,5,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276153 : Forces 13 101 13 [1,7,12,10,9,11,5,0,3,0,2,4] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step276154 : Forces 13 101 13 [1,7,0,10,9,11,5,12,3,0,2,4] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step276155 : Forces 13 101 13 [1,7,0,10,9,11,5,0,3,12,2,4] [] Required := by
  refine priced 10004 [(385,p 0xc988388418420a2c518828c2),(1538,p 0x26420e24318818c2),(385,p 0x44841c18c6)] ?_
  decide +kernel

theorem step188474 : Forces 13 101 12 [1,7,0,10,9,11,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276154⟩, True.intro⟩, step276155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188475 : Forces 13 101 12 [1,7,0,10,9,0,5,11,3,0,2,4] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step188476 : Forces 13 101 12 [1,7,0,10,9,0,5,0,3,11,2,4] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step118245 : Forces 13 101 11 [1,7,0,10,9,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188473⟩, True.intro⟩, True.intro⟩, step188474⟩, True.intro⟩, step188475⟩, True.intro⟩, step188476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188477 : Forces 13 101 12 [1,7,0,0,9,10,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step188478 : Forces 13 101 12 [1,7,11,0,9,10,5,0,3,0,2,4] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step276156 : Forces 13 101 13 [1,7,0,11,9,10,5,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276157 : Forces 13 101 13 [1,7,12,11,9,10,5,0,3,0,2,4] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step276158 : Forces 13 101 13 [1,7,0,11,9,10,5,12,3,0,2,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step276159 : Forces 13 101 13 [1,7,0,11,9,10,5,0,3,12,2,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step188479 : Forces 13 101 12 [1,7,0,11,9,10,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276158⟩, True.intro⟩, step276159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188480 : Forces 13 101 12 [1,7,0,0,9,10,5,11,3,0,2,4] [] Required := by
  refine collision 4 6 6 9 19 ?_
  decide +kernel

theorem step188481 : Forces 13 101 12 [1,7,0,0,9,10,5,0,3,11,2,4] [] Required := by
  refine priced 16 [(1,p 0x324a0e250610828f34518828c2),(1,p 0x990838d1c318818c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step118246 : Forces 13 101 11 [1,7,0,0,9,10,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188478⟩, step188479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188480⟩, True.intro⟩, step188481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118247 : Forces 13 101 11 [1,7,0,0,9,0,5,10,3,0,2,4] [] Required := by
  refine priced 33 [(2,p 0x19314918a40c51c992628f34518828c2),(1,p 0xc98a48c520992628f34518828c2)] ?_
  decide +kernel

theorem step118248 : Forces 13 101 11 [1,7,0,0,9,0,5,0,3,10,2,4] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step64102 : Forces 13 101 10 [1,7,0,0,9,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118244⟩, step118245⟩, True.intro⟩, step118246⟩, True.intro⟩, step118247⟩, True.intro⟩, step118248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118249 : Forces 13 101 11 [1,7,0,0,0,9,5,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step188482 : Forces 13 101 12 [1,7,10,0,0,9,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step188483 : Forces 13 101 12 [1,7,10,11,0,9,5,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step276160 : Forces 13 101 13 [1,7,10,0,11,9,5,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276161 : Forces 13 101 13 [1,7,10,12,11,9,5,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step276162 : Forces 13 101 13 [1,7,10,0,11,9,5,12,3,0,2,4] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step276163 : Forces 13 101 13 [1,7,10,0,11,9,5,0,3,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step188484 : Forces 13 101 12 [1,7,10,0,11,9,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276162⟩, True.intro⟩, step276163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188485 : Forces 13 101 12 [1,7,10,0,0,9,5,11,3,0,2,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step188486 : Forces 13 101 12 [1,7,10,0,0,9,5,0,3,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step118250 : Forces 13 101 11 [1,7,10,0,0,9,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188483⟩, step188484⟩, True.intro⟩, True.intro⟩, step188485⟩, True.intro⟩, step188486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188487 : Forces 13 101 12 [1,7,0,10,0,9,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step188488 : Forces 13 101 12 [1,7,11,10,0,9,5,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step276164 : Forces 13 101 13 [1,7,0,10,11,9,5,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276165 : Forces 13 101 13 [1,7,12,10,11,9,5,0,3,0,2,4] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step276166 : Forces 13 101 13 [1,7,0,10,11,9,5,12,3,0,2,4] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step276167 : Forces 13 101 13 [1,7,0,10,11,9,5,0,3,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step188489 : Forces 13 101 12 [1,7,0,10,11,9,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276166⟩, True.intro⟩, step276167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188490 : Forces 13 101 12 [1,7,0,10,0,9,5,11,3,0,2,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step188491 : Forces 13 101 12 [1,7,0,10,0,9,5,0,3,11,2,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step118251 : Forces 13 101 11 [1,7,0,10,0,9,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188488⟩, True.intro⟩, step188489⟩, True.intro⟩, True.intro⟩, step188490⟩, True.intro⟩, step188491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188492 : Forces 13 101 12 [1,7,0,0,10,9,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step188493 : Forces 13 101 12 [1,7,11,0,10,9,5,0,3,0,2,4] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step276168 : Forces 13 101 13 [1,7,0,11,10,9,5,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276169 : Forces 13 101 13 [1,7,12,11,10,9,5,0,3,0,2,4] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step276170 : Forces 13 101 13 [1,7,0,11,10,9,5,12,3,0,2,4] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step276171 : Forces 13 101 13 [1,7,0,11,10,9,5,0,3,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step188494 : Forces 13 101 12 [1,7,0,11,10,9,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276170⟩, True.intro⟩, step276171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188495 : Forces 13 101 12 [1,7,0,0,10,9,5,11,3,0,2,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step188496 : Forces 13 101 12 [1,7,0,0,10,9,5,0,3,11,2,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step118252 : Forces 13 101 11 [1,7,0,0,10,9,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188493⟩, step188494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188495⟩, True.intro⟩, step188496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118253 : Forces 13 101 11 [1,7,0,0,0,9,5,10,3,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x64c5245a9044d24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step118254 : Forces 13 101 11 [1,7,0,0,0,9,5,0,3,10,2,4] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step64103 : Forces 13 101 10 [1,7,0,0,0,9,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118250⟩, step118251⟩, step118252⟩, True.intro⟩, True.intro⟩, step118253⟩, True.intro⟩, step118254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64104 : Forces 13 101 10 [1,7,0,0,0,0,5,9,3,0,2,4] [] Required := by
  refine priced 10001 [(741,p 0x326292314816a3934cf2c518828c2),(370,p 0xc96a4913cb24418820c2),(370,p 0xf2c91c318818c2)] ?_
  decide +kernel

theorem step64105 : Forces 13 101 10 [1,7,0,0,0,0,5,0,3,9,2,4] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step30271 : Forces 13 101 9 [1,7,0,0,0,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step64099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64100⟩, step64101⟩, step64102⟩, step64103⟩, True.intro⟩, step64104⟩, True.intro⟩, step64105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13934 : Forces 13 101 8 [1,7,0,0,0,0,5,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step30271
  decide +kernel

theorem step30272 : Forces 13 101 9 [1,0,7,0,0,0,5,0,3,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step118255 : Forces 13 101 11 [1,8,7,0,0,0,5,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step118256 : Forces 13 101 11 [1,8,7,10,0,0,5,0,3,0,2,4] [] Required := by
  refine priced 10003 [(714,p 0x1931492e4a0e4cf18a40a51852882942),(715,p 0x64c52499283933c62902946)] ?_
  decide +kernel

theorem step188497 : Forces 13 101 12 [1,8,7,0,10,0,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188498 : Forces 13 101 12 [1,8,7,11,10,0,5,0,3,0,2,4] [] Required := by
  refine priced 10000 [(345,p 0x32629264b41c99262873103986),(345,p 0x193149264a0e4c73143188),(689,p 0xc98a493250722398a)] ?_
  decide +kernel

theorem step188499 : Forces 13 101 12 [1,8,7,0,10,11,5,0,3,0,2,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step188500 : Forces 13 101 12 [1,8,7,0,10,0,5,11,3,0,2,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step188501 : Forces 13 101 12 [1,8,7,0,10,0,5,0,3,11,2,4] [] Required := by
  refine collision 0 3 8 11 16 ?_
  decide +kernel

theorem step118257 : Forces 13 101 11 [1,8,7,0,10,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188498⟩, True.intro⟩, step188499⟩, True.intro⟩, step188500⟩, True.intro⟩, step188501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118258 : Forces 13 101 11 [1,8,7,0,0,10,5,0,3,0,2,4] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step118259 : Forces 13 101 11 [1,8,7,0,0,0,5,10,3,0,2,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step118260 : Forces 13 101 11 [1,8,7,0,0,0,5,0,3,10,2,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step64106 : Forces 13 101 10 [1,8,7,0,0,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118256⟩, step118257⟩, step118258⟩, True.intro⟩, step118259⟩, True.intro⟩, step118260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30273 : Forces 13 101 9 [1,8,7,0,0,0,5,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step64106
  decide +kernel

theorem step30274 : Forces 13 101 9 [1,0,7,8,0,0,5,0,3,0,2,4] [] Required := by
  refine priced 9996 [(312,p 0x32629264b41c9a239481ca3162882),(313,p 0x3262924c941c89e314814a3122082),(625,p 0x325a924c941c89e294814a3122082),(312,p 0x192d49264a0e44f14a4122082)] ?_
  decide +kernel

theorem step64107 : Forces 13 101 10 [1,0,7,0,8,0,5,0,3,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step188502 : Forces 13 101 12 [1,9,7,0,8,0,5,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188503 : Forces 13 101 12 [1,9,7,11,8,0,5,0,3,0,2,4] [] Required := by
  refine priced 10000 [(345,p 0x32629264b41c99262873103986),(345,p 0x193149264a0e4c73143188),(689,p 0xc98a493250722398a)] ?_
  decide +kernel

theorem step188504 : Forces 13 101 12 [1,9,7,0,8,11,5,0,3,0,2,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step188505 : Forces 13 101 12 [1,9,7,0,8,0,5,11,3,0,2,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step188506 : Forces 13 101 12 [1,9,7,0,8,0,5,0,3,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step118261 : Forces 13 101 11 [1,9,7,0,8,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188503⟩, True.intro⟩, step188504⟩, True.intro⟩, step188505⟩, True.intro⟩, step188506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64108 : Forces 13 101 10 [1,9,7,0,8,0,5,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step118261
  decide +kernel

theorem step64109 : Forces 13 101 10 [1,0,7,9,8,0,5,0,3,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step64110 : Forces 13 101 10 [1,0,7,0,8,9,5,0,3,0,2,4] [] Required := by
  refine priced 9999 [(345,p 0x193149325a0e250612828f1c83162882),(689,p 0xc98a493250712830d1483122082),(345,p 0x64c524992838b10830e1882)] ?_
  decide +kernel

theorem step64111 : Forces 13 101 10 [1,0,7,0,8,0,5,9,3,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step64112 : Forces 13 101 10 [1,0,7,0,8,0,5,0,3,9,2,4] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f1483162882),(1,p 0x4c941c88e628d1083122082),(1,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step30275 : Forces 13 101 9 [1,0,7,0,8,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step64107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64108⟩, True.intro⟩, step64109⟩, True.intro⟩, step64110⟩, True.intro⟩, step64111⟩, True.intro⟩, step64112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30276 : Forces 13 101 9 [1,0,7,0,0,8,5,0,3,0,2,4] [] Required := by
  refine priced 10002 [(1250,p 0x3262924c941c4a0c3cd1483122082),(417,p 0x3262924c941c4a0c3cb10830e1882),(416,p 0x14a50a1082)] ?_
  decide +kernel

theorem step30277 : Forces 13 101 9 [1,0,7,0,0,0,5,8,3,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x326292314818a3934cd1883162882),(834,p 0xf2c910830e1882)] ?_
  decide +kernel

theorem step30278 : Forces 13 101 9 [1,0,7,0,0,0,5,0,3,8,2,4] [] Required := by
  refine priced 18 [(1,p 0xc92839344f1483162882),(1,p 0x99283913cd1083122082),(1,p 0x26420e3cd14840e1882)] ?_
  decide +kernel

theorem step13935 : Forces 13 101 8 [1,0,7,0,0,0,5,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step30272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30273⟩, True.intro⟩, step30274⟩, step30275⟩, step30276⟩, True.intro⟩, step30277⟩, True.intro⟩, step30278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13936 : Forces 13 101 8 [1,0,0,7,0,0,5,0,3,0,2,4] [] Required := by
  refine priced 10001 [(417,p 0x64c524c9683934472906962882),(416,p 0x64c524a9283933c72905922082),(417,p 0x64c52499283913c62905922082)] ?_
  decide +kernel

end Pure13L101
