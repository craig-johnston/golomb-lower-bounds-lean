import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88751 : Forces 13 101 10 [1,6,0,0,0,0,4,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step151257 : Forces 13 101 11 [1,6,9,0,0,0,4,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step231205 : Forces 13 101 12 [1,6,9,10,0,0,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step325461 : Forces 13 101 13 [1,6,9,10,11,0,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325462 : Forces 13 101 13 [1,6,9,10,11,12,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step325463 : Forces 13 101 13 [1,6,9,10,11,0,4,12,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step325464 : Forces 13 101 13 [1,6,9,10,11,0,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step231206 : Forces 13 101 12 [1,6,9,10,11,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325462⟩, True.intro⟩, step325463⟩, True.intro⟩, step325464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231207 : Forces 13 101 12 [1,6,9,10,0,11,4,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step231208 : Forces 13 101 12 [1,6,9,10,0,0,4,11,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step231209 : Forces 13 101 12 [1,6,9,10,0,0,4,0,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151258 : Forces 13 101 11 [1,6,9,10,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231206⟩, step231207⟩, True.intro⟩, step231208⟩, True.intro⟩, step231209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231210 : Forces 13 101 12 [1,6,9,0,10,0,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step325465 : Forces 13 101 13 [1,6,9,11,10,0,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325466 : Forces 13 101 13 [1,6,9,11,10,12,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step325467 : Forces 13 101 13 [1,6,9,11,10,0,4,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step325468 : Forces 13 101 13 [1,6,9,11,10,0,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step231211 : Forces 13 101 12 [1,6,9,11,10,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325466⟩, True.intro⟩, step325467⟩, True.intro⟩, step325468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231212 : Forces 13 101 12 [1,6,9,0,10,11,4,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step231213 : Forces 13 101 12 [1,6,9,0,10,0,4,11,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step231214 : Forces 13 101 12 [1,6,9,0,10,0,4,0,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151259 : Forces 13 101 11 [1,6,9,0,10,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231211⟩, True.intro⟩, step231212⟩, True.intro⟩, step231213⟩, True.intro⟩, step231214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231215 : Forces 13 101 12 [1,6,9,0,0,10,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step325469 : Forces 13 101 13 [1,6,9,11,0,10,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325470 : Forces 13 101 13 [1,6,9,11,12,10,4,0,8,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step325471 : Forces 13 101 13 [1,6,9,11,0,10,4,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step325472 : Forces 13 101 13 [1,6,9,11,0,10,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step231216 : Forces 13 101 12 [1,6,9,11,0,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325470⟩, True.intro⟩, True.intro⟩, step325471⟩, True.intro⟩, step325472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325473 : Forces 13 101 13 [1,6,9,0,11,10,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step325474 : Forces 13 101 13 [1,6,9,12,11,10,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step325475 : Forces 13 101 13 [1,6,9,0,11,10,4,12,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step325476 : Forces 13 101 13 [1,6,9,0,11,10,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step231217 : Forces 13 101 12 [1,6,9,0,11,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325475⟩, True.intro⟩, step325476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231218 : Forces 13 101 12 [1,6,9,0,0,10,4,11,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step231219 : Forces 13 101 12 [1,6,9,0,0,10,4,0,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151260 : Forces 13 101 11 [1,6,9,0,0,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231216⟩, step231217⟩, True.intro⟩, True.intro⟩, step231218⟩, True.intro⟩, step231219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231220 : Forces 13 101 12 [1,6,9,0,0,0,4,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step325477 : Forces 13 101 13 [1,6,9,11,0,0,4,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step392041 : Forces 13 101 14 [1,6,9,11,12,0,4,10,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step392042 : Forces 13 101 14 [1,6,9,11,12,13,4,10,8,0,3,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step392043 : Forces 13 101 14 [1,6,9,11,12,0,4,10,8,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step325478 : Forces 13 101 13 [1,6,9,11,12,0,4,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step392041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325479 : Forces 13 101 13 [1,6,9,11,0,12,4,10,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step325480 : Forces 13 101 13 [1,6,9,11,0,0,4,10,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step231221 : Forces 13 101 12 [1,6,9,11,0,0,4,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step325477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325478⟩, step325479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325481 : Forces 13 101 13 [1,6,9,0,11,0,4,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step392044 : Forces 13 101 14 [1,6,9,12,11,0,4,10,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step392045 : Forces 13 101 14 [1,6,9,12,11,13,4,10,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step392046 : Forces 13 101 14 [1,6,9,12,11,0,4,10,8,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step325482 : Forces 13 101 13 [1,6,9,12,11,0,4,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step392044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325483 : Forces 13 101 13 [1,6,9,0,11,12,4,10,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step325484 : Forces 13 101 13 [1,6,9,0,11,0,4,10,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step231222 : Forces 13 101 12 [1,6,9,0,11,0,4,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step325481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325482⟩, True.intro⟩, step325483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231223 : Forces 13 101 12 [1,6,9,0,0,11,4,10,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step231224 : Forces 13 101 12 [1,6,9,0,0,0,4,10,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151261 : Forces 13 101 11 [1,6,9,0,0,0,4,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step231220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231221⟩, step231222⟩, step231223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151262 : Forces 13 101 11 [1,6,9,0,0,0,4,0,8,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step88752 : Forces 13 101 10 [1,6,9,0,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step151257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151258⟩, step151259⟩, step151260⟩, True.intro⟩, step151261⟩, True.intro⟩, step151262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151263 : Forces 13 101 11 [1,6,0,9,0,0,4,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step231225 : Forces 13 101 12 [1,6,10,9,0,0,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step325485 : Forces 13 101 13 [1,6,10,9,11,0,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325486 : Forces 13 101 13 [1,6,10,9,11,12,4,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step325487 : Forces 13 101 13 [1,6,10,9,11,0,4,12,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step325488 : Forces 13 101 13 [1,6,10,9,11,0,4,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step231226 : Forces 13 101 12 [1,6,10,9,11,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325486⟩, True.intro⟩, step325487⟩, True.intro⟩, step325488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325489 : Forces 13 101 13 [1,6,10,9,0,11,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step392047 : Forces 13 101 14 [1,6,10,9,12,11,4,0,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step392048 : Forces 13 101 14 [1,6,10,9,12,11,4,13,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step392049 : Forces 13 101 14 [1,6,10,9,12,11,4,0,8,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step325490 : Forces 13 101 13 [1,6,10,9,12,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step392047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392048⟩, True.intro⟩, step392049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325491 : Forces 13 101 13 [1,6,10,9,0,11,4,12,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step325492 : Forces 13 101 13 [1,6,10,9,0,11,4,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step231227 : Forces 13 101 12 [1,6,10,9,0,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325490⟩, True.intro⟩, True.intro⟩, step325491⟩, True.intro⟩, step325492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231228 : Forces 13 101 12 [1,6,10,9,0,0,4,11,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step231229 : Forces 13 101 12 [1,6,10,9,0,0,4,0,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151264 : Forces 13 101 11 [1,6,10,9,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231226⟩, step231227⟩, True.intro⟩, step231228⟩, True.intro⟩, step231229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231230 : Forces 13 101 12 [1,6,0,9,10,0,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step325493 : Forces 13 101 13 [1,6,11,9,10,0,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325494 : Forces 13 101 13 [1,6,11,9,10,12,4,0,8,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step325495 : Forces 13 101 13 [1,6,11,9,10,0,4,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step325496 : Forces 13 101 13 [1,6,11,9,10,0,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step231231 : Forces 13 101 12 [1,6,11,9,10,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325494⟩, True.intro⟩, step325495⟩, True.intro⟩, step325496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325497 : Forces 13 101 13 [1,6,0,9,10,11,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325498 : Forces 13 101 13 [1,6,12,9,10,11,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step392050 : Forces 13 101 14 [1,6,0,9,10,11,4,12,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392051 : Forces 13 101 14 [1,6,13,9,10,11,4,12,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step392052 : Forces 13 101 14 [1,6,0,9,10,11,4,12,8,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step325499 : Forces 13 101 13 [1,6,0,9,10,11,4,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step392050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325500 : Forces 13 101 13 [1,6,0,9,10,11,4,0,8,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231232 : Forces 13 101 12 [1,6,0,9,10,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325499⟩, True.intro⟩, step325500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231233 : Forces 13 101 12 [1,6,0,9,10,0,4,11,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step231234 : Forces 13 101 12 [1,6,0,9,10,0,4,0,8,11,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step151265 : Forces 13 101 11 [1,6,0,9,10,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231231⟩, True.intro⟩, True.intro⟩, step231232⟩, True.intro⟩, step231233⟩, True.intro⟩, step231234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231235 : Forces 13 101 12 [1,6,0,9,0,10,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step325501 : Forces 13 101 13 [1,6,11,9,0,10,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325502 : Forces 13 101 13 [1,6,11,9,12,10,4,0,8,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step325503 : Forces 13 101 13 [1,6,11,9,0,10,4,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step325504 : Forces 13 101 13 [1,6,11,9,0,10,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step231236 : Forces 13 101 12 [1,6,11,9,0,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325502⟩, True.intro⟩, True.intro⟩, step325503⟩, True.intro⟩, step325504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325505 : Forces 13 101 13 [1,6,0,9,11,10,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325506 : Forces 13 101 13 [1,6,12,9,11,10,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step325507 : Forces 13 101 13 [1,6,0,9,11,10,4,12,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step325508 : Forces 13 101 13 [1,6,0,9,11,10,4,0,8,12,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step231237 : Forces 13 101 12 [1,6,0,9,11,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325507⟩, True.intro⟩, step325508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325509 : Forces 13 101 13 [1,6,0,9,0,10,4,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step325510 : Forces 13 101 13 [1,6,12,9,0,10,4,11,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step392053 : Forces 13 101 14 [1,6,0,9,12,10,4,11,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392054 : Forces 13 101 14 [1,6,13,9,12,10,4,11,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step392055 : Forces 13 101 14 [1,6,0,9,12,10,4,11,8,13,3,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step325511 : Forces 13 101 13 [1,6,0,9,12,10,4,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step392053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325512 : Forces 13 101 13 [1,6,0,9,0,10,4,11,8,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231238 : Forces 13 101 12 [1,6,0,9,0,10,4,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step325509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325510⟩, True.intro⟩, step325511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231239 : Forces 13 101 12 [1,6,0,9,0,10,4,0,8,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151266 : Forces 13 101 11 [1,6,0,9,0,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231236⟩, True.intro⟩, step231237⟩, True.intro⟩, True.intro⟩, step231238⟩, True.intro⟩, step231239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231240 : Forces 13 101 12 [1,6,0,9,0,0,4,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step231241 : Forces 13 101 12 [1,6,11,9,0,0,4,10,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step325513 : Forces 13 101 13 [1,6,0,9,11,0,4,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step325514 : Forces 13 101 13 [1,6,12,9,11,0,4,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step392056 : Forces 13 101 14 [1,6,0,9,11,12,4,10,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392057 : Forces 13 101 14 [1,6,13,9,11,12,4,10,8,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step392058 : Forces 13 101 14 [1,6,0,9,11,12,4,10,8,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step325515 : Forces 13 101 13 [1,6,0,9,11,12,4,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step392056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325516 : Forces 13 101 13 [1,6,0,9,11,0,4,10,8,12,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step231242 : Forces 13 101 12 [1,6,0,9,11,0,4,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step325513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325514⟩, True.intro⟩, True.intro⟩, step325515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325517 : Forces 13 101 13 [1,6,0,9,0,11,4,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step325518 : Forces 13 101 13 [1,6,12,9,0,11,4,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step392059 : Forces 13 101 14 [1,6,0,9,12,11,4,10,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392060 : Forces 13 101 14 [1,6,13,9,12,11,4,10,8,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step392061 : Forces 13 101 14 [1,6,0,9,12,11,4,10,8,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step325519 : Forces 13 101 13 [1,6,0,9,12,11,4,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step392059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325520 : Forces 13 101 13 [1,6,0,9,0,11,4,10,8,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231243 : Forces 13 101 12 [1,6,0,9,0,11,4,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step325517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325518⟩, True.intro⟩, step325519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231244 : Forces 13 101 12 [1,6,0,9,0,0,4,10,8,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151267 : Forces 13 101 11 [1,6,0,9,0,0,4,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step231240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231241⟩, True.intro⟩, step231242⟩, step231243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231245 : Forces 13 101 12 [1,6,0,9,0,0,4,0,8,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step231246 : Forces 13 101 12 [1,6,11,9,0,0,4,0,8,10,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step325521 : Forces 13 101 13 [1,6,0,9,11,0,4,0,8,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step325522 : Forces 13 101 13 [1,6,12,9,11,0,4,0,8,10,3,2] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step325523 : Forces 13 101 13 [1,6,0,9,11,12,4,0,8,10,3,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step325524 : Forces 13 101 13 [1,6,0,9,11,0,4,12,8,10,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step231247 : Forces 13 101 12 [1,6,0,9,11,0,4,0,8,10,3,2] [] Required := by
  refine splitGap ?_ step325521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325522⟩, True.intro⟩, True.intro⟩, step325523⟩, True.intro⟩, step325524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231248 : Forces 13 101 12 [1,6,0,9,0,11,4,0,8,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step231249 : Forces 13 101 12 [1,6,0,9,0,0,4,11,8,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step151268 : Forces 13 101 11 [1,6,0,9,0,0,4,0,8,10,3,2] [] Required := by
  refine splitGap ?_ step231245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231246⟩, True.intro⟩, step231247⟩, step231248⟩, True.intro⟩, step231249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88753 : Forces 13 101 10 [1,6,0,9,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step151263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151264⟩, True.intro⟩, step151265⟩, step151266⟩, True.intro⟩, step151267⟩, True.intro⟩, step151268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151269 : Forces 13 101 11 [1,6,0,0,9,0,4,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step231250 : Forces 13 101 12 [1,6,10,0,9,0,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step325525 : Forces 13 101 13 [1,6,10,11,9,0,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325526 : Forces 13 101 13 [1,6,10,11,9,12,4,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step325527 : Forces 13 101 13 [1,6,10,11,9,0,4,12,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step325528 : Forces 13 101 13 [1,6,10,11,9,0,4,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step231251 : Forces 13 101 12 [1,6,10,11,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325526⟩, True.intro⟩, step325527⟩, True.intro⟩, step325528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325529 : Forces 13 101 13 [1,6,10,0,9,11,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step392062 : Forces 13 101 14 [1,6,10,12,9,11,4,0,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step392063 : Forces 13 101 14 [1,6,10,12,9,11,4,13,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step392064 : Forces 13 101 14 [1,6,10,12,9,11,4,0,8,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step325530 : Forces 13 101 13 [1,6,10,12,9,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step392062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392063⟩, True.intro⟩, step392064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325531 : Forces 13 101 13 [1,6,10,0,9,11,4,12,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step325532 : Forces 13 101 13 [1,6,10,0,9,11,4,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step231252 : Forces 13 101 12 [1,6,10,0,9,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325531⟩, True.intro⟩, step325532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325533 : Forces 13 101 13 [1,6,10,0,9,0,4,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step392065 : Forces 13 101 14 [1,6,10,12,9,0,4,11,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step392066 : Forces 13 101 14 [1,6,10,12,9,13,4,11,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step392067 : Forces 13 101 14 [1,6,10,12,9,0,4,11,8,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step325534 : Forces 13 101 13 [1,6,10,12,9,0,4,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step392065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325535 : Forces 13 101 13 [1,6,10,0,9,12,4,11,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step325536 : Forces 13 101 13 [1,6,10,0,9,0,4,11,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step231253 : Forces 13 101 12 [1,6,10,0,9,0,4,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step325533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325534⟩, True.intro⟩, step325535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231254 : Forces 13 101 12 [1,6,10,0,9,0,4,0,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151270 : Forces 13 101 11 [1,6,10,0,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231251⟩, True.intro⟩, step231252⟩, True.intro⟩, step231253⟩, True.intro⟩, step231254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231255 : Forces 13 101 12 [1,6,0,10,9,0,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step325537 : Forces 13 101 13 [1,6,11,10,9,0,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325538 : Forces 13 101 13 [1,6,11,10,9,12,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step392068 : Forces 13 101 14 [1,6,11,10,9,0,4,12,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step392069 : Forces 13 101 14 [1,6,11,10,9,13,4,12,8,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step392070 : Forces 13 101 14 [1,6,11,10,9,0,4,12,8,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step325539 : Forces 13 101 13 [1,6,11,10,9,0,4,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step392068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325540 : Forces 13 101 13 [1,6,11,10,9,0,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step231256 : Forces 13 101 12 [1,6,11,10,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325538⟩, True.intro⟩, step325539⟩, True.intro⟩, step325540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325541 : Forces 13 101 13 [1,6,0,10,9,11,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325542 : Forces 13 101 13 [1,6,12,10,9,11,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step325543 : Forces 13 101 13 [1,6,0,10,9,11,4,12,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step325544 : Forces 13 101 13 [1,6,0,10,9,11,4,0,8,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231257 : Forces 13 101 12 [1,6,0,10,9,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325543⟩, True.intro⟩, step325544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231258 : Forces 13 101 12 [1,6,0,10,9,0,4,11,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step231259 : Forces 13 101 12 [1,6,0,10,9,0,4,0,8,11,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step151271 : Forces 13 101 11 [1,6,0,10,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231256⟩, True.intro⟩, True.intro⟩, step231257⟩, True.intro⟩, step231258⟩, True.intro⟩, step231259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231260 : Forces 13 101 12 [1,6,0,0,9,10,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step325545 : Forces 13 101 13 [1,6,11,0,9,10,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step325546 : Forces 13 101 13 [1,6,11,12,9,10,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step392071 : Forces 13 101 14 [1,6,11,0,9,10,4,12,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step392072 : Forces 13 101 14 [1,6,11,13,9,10,4,12,8,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step392073 : Forces 13 101 14 [1,6,11,0,9,10,4,12,8,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step325547 : Forces 13 101 13 [1,6,11,0,9,10,4,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step392071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325548 : Forces 13 101 13 [1,6,11,0,9,10,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step231261 : Forces 13 101 12 [1,6,11,0,9,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325547⟩, True.intro⟩, step325548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325549 : Forces 13 101 13 [1,6,0,11,9,10,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325550 : Forces 13 101 13 [1,6,12,11,9,10,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step325551 : Forces 13 101 13 [1,6,0,11,9,10,4,12,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step325552 : Forces 13 101 13 [1,6,0,11,9,10,4,0,8,12,3,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step231262 : Forces 13 101 12 [1,6,0,11,9,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325551⟩, True.intro⟩, step325552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231263 : Forces 13 101 12 [1,6,0,0,9,10,4,11,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step231264 : Forces 13 101 12 [1,6,0,0,9,10,4,0,8,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151272 : Forces 13 101 11 [1,6,0,0,9,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231261⟩, step231262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231263⟩, True.intro⟩, step231264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231265 : Forces 13 101 12 [1,6,0,0,9,0,4,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step231266 : Forces 13 101 12 [1,6,11,0,9,0,4,10,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step325553 : Forces 13 101 13 [1,6,0,11,9,0,4,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step325554 : Forces 13 101 13 [1,6,12,11,9,0,4,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step392074 : Forces 13 101 14 [1,6,0,11,9,12,4,10,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392075 : Forces 13 101 14 [1,6,13,11,9,12,4,10,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step392076 : Forces 13 101 14 [1,6,0,11,9,12,4,10,8,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step325555 : Forces 13 101 13 [1,6,0,11,9,12,4,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step392074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325556 : Forces 13 101 13 [1,6,0,11,9,0,4,10,8,12,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step231267 : Forces 13 101 12 [1,6,0,11,9,0,4,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step325553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325554⟩, True.intro⟩, True.intro⟩, step325555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325557 : Forces 13 101 13 [1,6,0,0,9,11,4,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step325558 : Forces 13 101 13 [1,6,12,0,9,11,4,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step392077 : Forces 13 101 14 [1,6,0,12,9,11,4,10,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392078 : Forces 13 101 14 [1,6,13,12,9,11,4,10,8,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step392079 : Forces 13 101 14 [1,6,0,12,9,11,4,10,8,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step325559 : Forces 13 101 13 [1,6,0,12,9,11,4,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step392077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325560 : Forces 13 101 13 [1,6,0,0,9,11,4,10,8,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231268 : Forces 13 101 12 [1,6,0,0,9,11,4,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step325557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325558⟩, step325559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231269 : Forces 13 101 12 [1,6,0,0,9,0,4,10,8,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151273 : Forces 13 101 11 [1,6,0,0,9,0,4,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step231265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231266⟩, step231267⟩, True.intro⟩, step231268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151274 : Forces 13 101 11 [1,6,0,0,9,0,4,0,8,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step88754 : Forces 13 101 10 [1,6,0,0,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step151269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151270⟩, step151271⟩, True.intro⟩, step151272⟩, True.intro⟩, step151273⟩, True.intro⟩, step151274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151275 : Forces 13 101 11 [1,6,0,0,0,9,4,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step231270 : Forces 13 101 12 [1,6,10,0,0,9,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step325561 : Forces 13 101 13 [1,6,10,11,0,9,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325562 : Forces 13 101 13 [1,6,10,11,12,9,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step325563 : Forces 13 101 13 [1,6,10,11,0,9,4,12,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step325564 : Forces 13 101 13 [1,6,10,11,0,9,4,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step231271 : Forces 13 101 12 [1,6,10,11,0,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325562⟩, True.intro⟩, True.intro⟩, step325563⟩, True.intro⟩, step325564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325565 : Forces 13 101 13 [1,6,10,0,11,9,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step427043 : Forces 13 101 15 [1,6,10,12,11,9,4,0,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427044 : Forces 13 101 15 [1,6,10,12,11,9,4,14,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step427045 : Forces 13 101 15 [1,6,10,12,11,9,4,0,8,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step392080 : Forces 13 101 14 [1,6,10,12,11,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step427043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427044⟩, True.intro⟩, step427045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325566 : Forces 13 101 13 [1,6,10,12,11,9,4,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392080
  decide +kernel

theorem step325567 : Forces 13 101 13 [1,6,10,0,11,9,4,12,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step325568 : Forces 13 101 13 [1,6,10,0,11,9,4,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step231272 : Forces 13 101 12 [1,6,10,0,11,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325567⟩, True.intro⟩, step325568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325569 : Forces 13 101 13 [1,6,10,0,0,9,4,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step427046 : Forces 13 101 15 [1,6,10,12,0,9,4,11,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427047 : Forces 13 101 15 [1,6,10,12,14,9,4,11,8,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step427048 : Forces 13 101 15 [1,6,10,12,0,9,4,11,8,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step392081 : Forces 13 101 14 [1,6,10,12,0,9,4,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step427046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325570 : Forces 13 101 13 [1,6,10,12,0,9,4,11,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392081
  decide +kernel

theorem step427049 : Forces 13 101 15 [1,6,10,0,12,9,4,11,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427050 : Forces 13 101 15 [1,6,10,14,12,9,4,11,8,0,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step427051 : Forces 13 101 15 [1,6,10,0,12,9,4,11,8,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step392082 : Forces 13 101 14 [1,6,10,0,12,9,4,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step427049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325571 : Forces 13 101 13 [1,6,10,0,12,9,4,11,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392082
  decide +kernel

theorem step325572 : Forces 13 101 13 [1,6,10,0,0,9,4,11,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step231273 : Forces 13 101 12 [1,6,10,0,0,9,4,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step325569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325570⟩, step325571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231274 : Forces 13 101 12 [1,6,10,0,0,9,4,0,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151276 : Forces 13 101 11 [1,6,10,0,0,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231271⟩, step231272⟩, True.intro⟩, True.intro⟩, step231273⟩, True.intro⟩, step231274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231275 : Forces 13 101 12 [1,6,0,10,0,9,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step325573 : Forces 13 101 13 [1,6,11,10,0,9,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325574 : Forces 13 101 13 [1,6,11,10,12,9,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step427052 : Forces 13 101 15 [1,6,11,10,0,9,4,12,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427053 : Forces 13 101 15 [1,6,11,10,14,9,4,12,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step427054 : Forces 13 101 15 [1,6,11,10,0,9,4,12,8,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step392083 : Forces 13 101 14 [1,6,11,10,0,9,4,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step427052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325575 : Forces 13 101 13 [1,6,11,10,0,9,4,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392083
  decide +kernel

theorem step325576 : Forces 13 101 13 [1,6,11,10,0,9,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step231276 : Forces 13 101 12 [1,6,11,10,0,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325574⟩, True.intro⟩, True.intro⟩, step325575⟩, True.intro⟩, step325576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325577 : Forces 13 101 13 [1,6,0,10,11,9,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step427055 : Forces 13 101 15 [1,6,12,10,11,9,4,0,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427056 : Forces 13 101 15 [1,6,12,10,11,9,4,14,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step427057 : Forces 13 101 15 [1,6,12,10,11,9,4,0,8,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step392084 : Forces 13 101 14 [1,6,12,10,11,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step427055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427056⟩, True.intro⟩, step427057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325578 : Forces 13 101 13 [1,6,12,10,11,9,4,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392084
  decide +kernel

theorem step325579 : Forces 13 101 13 [1,6,0,10,11,9,4,12,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step325580 : Forces 13 101 13 [1,6,0,10,11,9,4,0,8,12,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step231277 : Forces 13 101 12 [1,6,0,10,11,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325579⟩, True.intro⟩, step325580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325581 : Forces 13 101 13 [1,6,0,10,0,9,4,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step325582 : Forces 13 101 13 [1,6,12,10,0,9,4,11,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step427058 : Forces 13 101 15 [1,6,0,10,12,9,4,11,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427059 : Forces 13 101 15 [1,6,14,10,12,9,4,11,8,0,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step427060 : Forces 13 101 15 [1,6,0,10,12,9,4,11,8,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step392085 : Forces 13 101 14 [1,6,0,10,12,9,4,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step427058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325583 : Forces 13 101 13 [1,6,0,10,12,9,4,11,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392085
  decide +kernel

theorem step325584 : Forces 13 101 13 [1,6,0,10,0,9,4,11,8,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231278 : Forces 13 101 12 [1,6,0,10,0,9,4,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step325581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325582⟩, True.intro⟩, step325583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325585 : Forces 13 101 13 [1,6,0,10,0,9,4,0,8,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step325586 : Forces 13 101 13 [1,6,12,10,0,9,4,0,8,11,3,2] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step325587 : Forces 13 101 13 [1,6,0,10,12,9,4,0,8,11,3,2] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step325588 : Forces 13 101 13 [1,6,0,10,0,9,4,12,8,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step231279 : Forces 13 101 12 [1,6,0,10,0,9,4,0,8,11,3,2] [] Required := by
  refine splitGap ?_ step325585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325586⟩, True.intro⟩, step325587⟩, True.intro⟩, True.intro⟩, step325588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151277 : Forces 13 101 11 [1,6,0,10,0,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231276⟩, True.intro⟩, step231277⟩, True.intro⟩, True.intro⟩, step231278⟩, True.intro⟩, step231279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231280 : Forces 13 101 12 [1,6,0,0,10,9,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step325589 : Forces 13 101 13 [1,6,11,0,10,9,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step325590 : Forces 13 101 13 [1,6,11,12,10,9,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step427061 : Forces 13 101 15 [1,6,11,0,10,9,4,12,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427062 : Forces 13 101 15 [1,6,11,14,10,9,4,12,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step427063 : Forces 13 101 15 [1,6,11,0,10,9,4,12,8,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step392086 : Forces 13 101 14 [1,6,11,0,10,9,4,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step427061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325591 : Forces 13 101 13 [1,6,11,0,10,9,4,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392086
  decide +kernel

theorem step325592 : Forces 13 101 13 [1,6,11,0,10,9,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step231281 : Forces 13 101 12 [1,6,11,0,10,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325591⟩, True.intro⟩, step325592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325593 : Forces 13 101 13 [1,6,0,11,10,9,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325594 : Forces 13 101 13 [1,6,12,11,10,9,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step427064 : Forces 13 101 15 [1,6,0,11,10,9,4,12,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427065 : Forces 13 101 15 [1,6,14,11,10,9,4,12,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step427066 : Forces 13 101 15 [1,6,0,11,10,9,4,12,8,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step392087 : Forces 13 101 14 [1,6,0,11,10,9,4,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step427064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325595 : Forces 13 101 13 [1,6,0,11,10,9,4,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392087
  decide +kernel

theorem step325596 : Forces 13 101 13 [1,6,0,11,10,9,4,0,8,12,3,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step231282 : Forces 13 101 12 [1,6,0,11,10,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325595⟩, True.intro⟩, step325596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231283 : Forces 13 101 12 [1,6,0,0,10,9,4,11,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step231284 : Forces 13 101 12 [1,6,0,0,10,9,4,0,8,11,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step151278 : Forces 13 101 11 [1,6,0,0,10,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231281⟩, step231282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231283⟩, True.intro⟩, step231284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231285 : Forces 13 101 12 [1,6,0,0,0,9,4,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step231286 : Forces 13 101 12 [1,6,11,0,0,9,4,10,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step325597 : Forces 13 101 13 [1,6,0,11,0,9,4,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step325598 : Forces 13 101 13 [1,6,12,11,0,9,4,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step325599 : Forces 13 101 13 [1,6,0,11,12,9,4,10,8,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step325600 : Forces 13 101 13 [1,6,0,11,0,9,4,10,8,12,3,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step231287 : Forces 13 101 12 [1,6,0,11,0,9,4,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step325597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325598⟩, True.intro⟩, step325599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325601 : Forces 13 101 13 [1,6,0,0,11,9,4,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step325602 : Forces 13 101 13 [1,6,12,0,11,9,4,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step325603 : Forces 13 101 13 [1,6,0,12,11,9,4,10,8,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step325604 : Forces 13 101 13 [1,6,0,0,11,9,4,10,8,12,3,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step231288 : Forces 13 101 12 [1,6,0,0,11,9,4,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step325601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325602⟩, step325603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231289 : Forces 13 101 12 [1,6,0,0,0,9,4,10,8,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151279 : Forces 13 101 11 [1,6,0,0,0,9,4,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step231285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231286⟩, step231287⟩, step231288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151280 : Forces 13 101 11 [1,6,0,0,0,9,4,0,8,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88755 : Forces 13 101 10 [1,6,0,0,0,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step151275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151276⟩, step151277⟩, step151278⟩, True.intro⟩, True.intro⟩, step151279⟩, True.intro⟩, step151280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151281 : Forces 13 101 11 [1,6,0,0,0,0,4,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step151282 : Forces 13 101 11 [1,6,10,0,0,0,4,9,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step231290 : Forces 13 101 12 [1,6,0,10,0,0,4,9,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step231291 : Forces 13 101 12 [1,6,11,10,0,0,4,9,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step231292 : Forces 13 101 12 [1,6,0,10,11,0,4,9,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step325605 : Forces 13 101 13 [1,6,0,10,0,11,4,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step427067 : Forces 13 101 15 [1,6,12,10,0,11,4,9,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427068 : Forces 13 101 15 [1,6,12,10,14,11,4,9,8,0,3,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step427069 : Forces 13 101 15 [1,6,12,10,0,11,4,9,8,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step392088 : Forces 13 101 14 [1,6,12,10,0,11,4,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step427067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325606 : Forces 13 101 13 [1,6,12,10,0,11,4,9,8,0,3,2] [] Required := by
  refine advance 6 8 ?_ step392088
  decide +kernel

theorem step427070 : Forces 13 101 15 [1,6,0,10,12,11,4,9,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427071 : Forces 13 101 15 [1,6,14,10,12,11,4,9,8,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step427072 : Forces 13 101 15 [1,6,0,10,12,11,4,9,8,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step392089 : Forces 13 101 14 [1,6,0,10,12,11,4,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step427070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325607 : Forces 13 101 13 [1,6,0,10,12,11,4,9,8,0,3,2] [] Required := by
  refine advance 6 8 ?_ step392089
  decide +kernel

theorem step325608 : Forces 13 101 13 [1,6,0,10,0,11,4,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step231293 : Forces 13 101 12 [1,6,0,10,0,11,4,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step325605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325606⟩, True.intro⟩, step325607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231294 : Forces 13 101 12 [1,6,0,10,0,0,4,9,8,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step151283 : Forces 13 101 11 [1,6,0,10,0,0,4,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step231290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231291⟩, True.intro⟩, step231292⟩, step231293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231295 : Forces 13 101 12 [1,6,0,0,10,0,4,9,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step231296 : Forces 13 101 12 [1,6,11,0,10,0,4,9,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step231297 : Forces 13 101 12 [1,6,0,11,10,0,4,9,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step231298 : Forces 13 101 12 [1,6,0,0,10,11,4,9,8,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step231299 : Forces 13 101 12 [1,6,0,0,10,0,4,9,8,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step151284 : Forces 13 101 11 [1,6,0,0,10,0,4,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step231295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231296⟩, step231297⟩, True.intro⟩, step231298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231300 : Forces 13 101 12 [1,6,0,0,0,10,4,9,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step231301 : Forces 13 101 12 [1,6,11,0,0,10,4,9,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step325609 : Forces 13 101 13 [1,6,0,11,0,10,4,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step325610 : Forces 13 101 13 [1,6,12,11,0,10,4,9,8,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step325611 : Forces 13 101 13 [1,6,0,11,12,10,4,9,8,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step325612 : Forces 13 101 13 [1,6,0,11,0,10,4,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step231302 : Forces 13 101 12 [1,6,0,11,0,10,4,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step325609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325610⟩, True.intro⟩, step325611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231303 : Forces 13 101 12 [1,6,0,0,11,10,4,9,8,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step231304 : Forces 13 101 12 [1,6,0,0,0,10,4,9,8,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151285 : Forces 13 101 11 [1,6,0,0,0,10,4,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step231300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231301⟩, step231302⟩, step231303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151286 : Forces 13 101 11 [1,6,0,0,0,0,4,9,8,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step88756 : Forces 13 101 10 [1,6,0,0,0,0,4,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step151281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151282⟩, step151283⟩, step151284⟩, step151285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88757 : Forces 13 101 10 [1,6,0,0,0,0,4,0,8,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step42791 : Forces 13 101 9 [1,6,0,0,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step88751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88752⟩, step88753⟩, step88754⟩, step88755⟩, True.intro⟩, step88756⟩, True.intro⟩, step88757⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
