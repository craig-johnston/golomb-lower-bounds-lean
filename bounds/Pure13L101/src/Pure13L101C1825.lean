import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45389 : Forces 13 101 9 [2,1,0,6,0,0,0,0,7,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step45390 : Forces 13 101 9 [2,1,8,6,0,0,0,0,7,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step156661 : Forces 13 101 11 [2,1,0,6,8,0,0,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step156662 : Forces 13 101 11 [2,1,10,6,8,0,0,0,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step238397 : Forces 13 101 12 [2,1,0,6,8,10,0,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step238398 : Forces 13 101 12 [2,1,11,6,8,10,0,0,7,0,5,4] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step333783 : Forces 13 101 13 [2,1,0,6,8,10,11,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333784 : Forces 13 101 13 [2,1,12,6,8,10,11,0,7,0,5,4] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step396367 : Forces 13 101 14 [2,1,0,6,8,10,11,12,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396368 : Forces 13 101 14 [2,1,13,6,8,10,11,12,7,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step396369 : Forces 13 101 14 [2,1,0,6,8,10,11,12,7,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step333785 : Forces 13 101 13 [2,1,0,6,8,10,11,12,7,0,5,4] [] Required := by
  refine splitGap ?_ step396367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333786 : Forces 13 101 13 [2,1,0,6,8,10,11,0,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step238399 : Forces 13 101 12 [2,1,0,6,8,10,11,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step333783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333785⟩, True.intro⟩, step333786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238400 : Forces 13 101 12 [2,1,0,6,8,10,0,11,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step238401 : Forces 13 101 12 [2,1,0,6,8,10,0,0,7,11,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step156663 : Forces 13 101 11 [2,1,0,6,8,10,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step238397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238399⟩, step238400⟩, True.intro⟩, step238401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238402 : Forces 13 101 12 [2,1,0,6,8,0,10,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step238403 : Forces 13 101 12 [2,1,11,6,8,0,10,0,7,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step333787 : Forces 13 101 13 [2,1,0,6,8,11,10,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333788 : Forces 13 101 13 [2,1,12,6,8,11,10,0,7,0,5,4] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step333789 : Forces 13 101 13 [2,1,0,6,8,11,10,12,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step333790 : Forces 13 101 13 [2,1,0,6,8,11,10,0,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step238404 : Forces 13 101 12 [2,1,0,6,8,11,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step333787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333789⟩, True.intro⟩, step333790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238405 : Forces 13 101 12 [2,1,0,6,8,0,10,11,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step238406 : Forces 13 101 12 [2,1,0,6,8,0,10,0,7,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step156664 : Forces 13 101 11 [2,1,0,6,8,0,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step238402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238403⟩, True.intro⟩, True.intro⟩, step238404⟩, True.intro⟩, step238405⟩, True.intro⟩, step238406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156665 : Forces 13 101 11 [2,1,0,6,8,0,0,10,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step156666 : Forces 13 101 11 [2,1,0,6,8,0,0,0,7,10,5,4] [] Required := by
  refine priced 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step93626 : Forces 13 101 10 [2,1,0,6,8,0,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step156661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156662⟩, True.intro⟩, True.intro⟩, step156663⟩, step156664⟩, step156665⟩, True.intro⟩, step156666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45391 : Forces 13 101 9 [2,1,0,6,8,0,0,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93626
  decide +kernel

theorem step156667 : Forces 13 101 11 [2,1,0,6,0,8,0,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156668 : Forces 13 101 11 [2,1,10,6,0,8,0,0,7,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step238407 : Forces 13 101 12 [2,1,0,6,10,8,0,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step238408 : Forces 13 101 12 [2,1,11,6,10,8,0,0,7,0,5,4] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step333791 : Forces 13 101 13 [2,1,0,6,10,8,11,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333792 : Forces 13 101 13 [2,1,12,6,10,8,11,0,7,0,5,4] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step333793 : Forces 13 101 13 [2,1,0,6,10,8,11,12,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step333794 : Forces 13 101 13 [2,1,0,6,10,8,11,0,7,12,5,4] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step238409 : Forces 13 101 12 [2,1,0,6,10,8,11,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step333791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333793⟩, True.intro⟩, step333794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238410 : Forces 13 101 12 [2,1,0,6,10,8,0,11,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step238411 : Forces 13 101 12 [2,1,0,6,10,8,0,0,7,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156669 : Forces 13 101 11 [2,1,0,6,10,8,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step238407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238409⟩, step238410⟩, True.intro⟩, step238411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238412 : Forces 13 101 12 [2,1,0,6,0,8,10,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step238413 : Forces 13 101 12 [2,1,11,6,0,8,10,0,7,0,5,4] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step333795 : Forces 13 101 13 [2,1,0,6,11,8,10,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333796 : Forces 13 101 13 [2,1,12,6,11,8,10,0,7,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step333797 : Forces 13 101 13 [2,1,0,6,11,8,10,12,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step333798 : Forces 13 101 13 [2,1,0,6,11,8,10,0,7,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step238414 : Forces 13 101 12 [2,1,0,6,11,8,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step333795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333797⟩, True.intro⟩, step333798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238415 : Forces 13 101 12 [2,1,0,6,0,8,10,11,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step238416 : Forces 13 101 12 [2,1,0,6,0,8,10,0,7,11,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step156670 : Forces 13 101 11 [2,1,0,6,0,8,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step238412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238413⟩, True.intro⟩, step238414⟩, True.intro⟩, True.intro⟩, step238415⟩, True.intro⟩, step238416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238417 : Forces 13 101 12 [2,1,0,6,0,8,0,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238418 : Forces 13 101 12 [2,1,11,6,0,8,0,10,7,0,5,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step238419 : Forces 13 101 12 [2,1,0,6,11,8,0,10,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step333799 : Forces 13 101 13 [2,1,0,6,0,8,11,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333800 : Forces 13 101 13 [2,1,12,6,0,8,11,10,7,0,5,4] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step396370 : Forces 13 101 14 [2,1,0,6,12,8,11,10,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396371 : Forces 13 101 14 [2,1,13,6,12,8,11,10,7,0,5,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step396372 : Forces 13 101 14 [2,1,0,6,12,8,11,10,7,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step333801 : Forces 13 101 13 [2,1,0,6,12,8,11,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step396370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333802 : Forces 13 101 13 [2,1,0,6,0,8,11,10,7,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step238420 : Forces 13 101 12 [2,1,0,6,0,8,11,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step333799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333800⟩, True.intro⟩, step333801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238421 : Forces 13 101 12 [2,1,0,6,0,8,0,10,7,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step156671 : Forces 13 101 11 [2,1,0,6,0,8,0,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step238417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238418⟩, True.intro⟩, step238419⟩, True.intro⟩, step238420⟩, True.intro⟩, True.intro⟩, step238421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156672 : Forces 13 101 11 [2,1,0,6,0,8,0,0,7,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step93627 : Forces 13 101 10 [2,1,0,6,0,8,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step156667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156668⟩, True.intro⟩, step156669⟩, True.intro⟩, step156670⟩, step156671⟩, True.intro⟩, step156672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45392 : Forces 13 101 9 [2,1,0,6,0,8,0,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93627
  decide +kernel

theorem step156673 : Forces 13 101 11 [2,1,0,6,0,0,8,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step156674 : Forces 13 101 11 [2,1,10,6,0,0,8,0,7,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step238422 : Forces 13 101 12 [2,1,0,6,10,0,8,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step238423 : Forces 13 101 12 [2,1,11,6,10,0,8,0,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step333803 : Forces 13 101 13 [2,1,0,6,10,11,8,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333804 : Forces 13 101 13 [2,1,12,6,10,11,8,0,7,0,5,4] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step333805 : Forces 13 101 13 [2,1,0,6,10,11,8,12,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step333806 : Forces 13 101 13 [2,1,0,6,10,11,8,0,7,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step238424 : Forces 13 101 12 [2,1,0,6,10,11,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step333803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333805⟩, True.intro⟩, step333806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333807 : Forces 13 101 13 [2,1,0,6,10,0,8,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step333808 : Forces 13 101 13 [2,1,12,6,10,0,8,11,7,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step396373 : Forces 13 101 14 [2,1,0,6,10,12,8,11,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396374 : Forces 13 101 14 [2,1,13,6,10,12,8,11,7,0,5,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step396375 : Forces 13 101 14 [2,1,0,6,10,12,8,11,7,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step333809 : Forces 13 101 13 [2,1,0,6,10,12,8,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step396373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333810 : Forces 13 101 13 [2,1,0,6,10,0,8,11,7,12,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step238425 : Forces 13 101 12 [2,1,0,6,10,0,8,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step333807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333808⟩, True.intro⟩, True.intro⟩, step333809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238426 : Forces 13 101 12 [2,1,0,6,10,0,8,0,7,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156675 : Forces 13 101 11 [2,1,0,6,10,0,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step238422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238423⟩, True.intro⟩, True.intro⟩, step238424⟩, True.intro⟩, step238425⟩, True.intro⟩, step238426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238427 : Forces 13 101 12 [2,1,0,6,0,10,8,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step238428 : Forces 13 101 12 [2,1,11,6,0,10,8,0,7,0,5,4] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step333811 : Forces 13 101 13 [2,1,0,6,11,10,8,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333812 : Forces 13 101 13 [2,1,12,6,11,10,8,0,7,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step333813 : Forces 13 101 13 [2,1,0,6,11,10,8,12,7,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step333814 : Forces 13 101 13 [2,1,0,6,11,10,8,0,7,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step238429 : Forces 13 101 12 [2,1,0,6,11,10,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step333811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333813⟩, True.intro⟩, step333814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238430 : Forces 13 101 12 [2,1,0,6,0,10,8,11,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step238431 : Forces 13 101 12 [2,1,0,6,0,10,8,0,7,11,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step156676 : Forces 13 101 11 [2,1,0,6,0,10,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step238427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238428⟩, True.intro⟩, step238429⟩, True.intro⟩, True.intro⟩, step238430⟩, True.intro⟩, step238431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238432 : Forces 13 101 12 [2,1,0,6,0,0,8,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step238433 : Forces 13 101 12 [2,1,11,6,0,0,8,10,7,0,5,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step238434 : Forces 13 101 12 [2,1,0,6,11,0,8,10,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step333815 : Forces 13 101 13 [2,1,0,6,0,11,8,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333816 : Forces 13 101 13 [2,1,12,6,0,11,8,10,7,0,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step333817 : Forces 13 101 13 [2,1,0,6,12,11,8,10,7,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step333818 : Forces 13 101 13 [2,1,0,6,0,11,8,10,7,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step238435 : Forces 13 101 12 [2,1,0,6,0,11,8,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step333815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333816⟩, True.intro⟩, step333817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238436 : Forces 13 101 12 [2,1,0,6,0,0,8,10,7,11,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step156677 : Forces 13 101 11 [2,1,0,6,0,0,8,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step238432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238433⟩, True.intro⟩, step238434⟩, step238435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156678 : Forces 13 101 11 [2,1,0,6,0,0,8,0,7,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step93628 : Forces 13 101 10 [2,1,0,6,0,0,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step156673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156674⟩, True.intro⟩, step156675⟩, step156676⟩, True.intro⟩, step156677⟩, True.intro⟩, step156678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45393 : Forces 13 101 9 [2,1,0,6,0,0,8,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93628
  decide +kernel

theorem step156679 : Forces 13 101 11 [2,1,0,6,0,0,0,8,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step156680 : Forces 13 101 11 [2,1,10,6,0,0,0,8,7,0,5,4] [] Required := by
  refine priced 10000 [(1111,p 0x64c52462904d13462902946),(4445,p 0x79a294a)] ?_
  decide +kernel

theorem step156681 : Forces 13 101 11 [2,1,0,6,10,0,0,8,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step238437 : Forces 13 101 12 [2,1,0,6,0,10,0,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238438 : Forces 13 101 12 [2,1,11,6,0,10,0,8,7,0,5,4] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step238439 : Forces 13 101 12 [2,1,0,6,11,10,0,8,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step333819 : Forces 13 101 13 [2,1,0,6,0,10,11,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333820 : Forces 13 101 13 [2,1,12,6,0,10,11,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step396376 : Forces 13 101 14 [2,1,0,6,12,10,11,8,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396377 : Forces 13 101 14 [2,1,13,6,12,10,11,8,7,0,5,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step396378 : Forces 13 101 14 [2,1,0,6,12,10,11,8,7,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step333821 : Forces 13 101 13 [2,1,0,6,12,10,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step396376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333822 : Forces 13 101 13 [2,1,0,6,0,10,11,8,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step238440 : Forces 13 101 12 [2,1,0,6,0,10,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step333819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333820⟩, True.intro⟩, step333821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238441 : Forces 13 101 12 [2,1,0,6,0,10,0,8,7,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step156682 : Forces 13 101 11 [2,1,0,6,0,10,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step238437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238438⟩, True.intro⟩, step238439⟩, True.intro⟩, step238440⟩, True.intro⟩, True.intro⟩, step238441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238442 : Forces 13 101 12 [2,1,0,6,0,0,10,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step238443 : Forces 13 101 12 [2,1,11,6,0,0,10,8,7,0,5,4] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step238444 : Forces 13 101 12 [2,1,0,6,11,0,10,8,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step333823 : Forces 13 101 13 [2,1,0,6,0,11,10,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333824 : Forces 13 101 13 [2,1,12,6,0,11,10,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step333825 : Forces 13 101 13 [2,1,0,6,12,11,10,8,7,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step333826 : Forces 13 101 13 [2,1,0,6,0,11,10,8,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step238445 : Forces 13 101 12 [2,1,0,6,0,11,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step333823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333824⟩, True.intro⟩, step333825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238446 : Forces 13 101 12 [2,1,0,6,0,0,10,8,7,11,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step156683 : Forces 13 101 11 [2,1,0,6,0,0,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step238442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238443⟩, True.intro⟩, step238444⟩, step238445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156684 : Forces 13 101 11 [2,1,0,6,0,0,0,8,7,10,5,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step93629 : Forces 13 101 10 [2,1,0,6,0,0,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step156679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156680⟩, True.intro⟩, step156681⟩, step156682⟩, step156683⟩, True.intro⟩, True.intro⟩, step156684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45394 : Forces 13 101 9 [2,1,0,6,0,0,0,8,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93629
  decide +kernel

theorem step45395 : Forces 13 101 9 [2,1,0,6,0,0,0,0,7,8,5,4] [] Required := by
  refine priced 9998 [(370,p 0xcaa89e39482c518828c2),(741,p 0xba689e394824418820c2),(370,p 0xaa279a314824418820c2),(741,p 0x79a294a)] ?_
  decide +kernel

theorem step20038 : Forces 13 101 8 [2,1,0,6,0,0,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step45389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45390⟩, True.intro⟩, step45391⟩, step45392⟩, step45393⟩, step45394⟩, True.intro⟩, step45395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45396 : Forces 13 101 9 [2,1,0,6,0,0,0,0,0,7,5,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step45397 : Forces 13 101 9 [2,1,8,6,0,0,0,0,0,7,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step45398 : Forces 13 101 9 [2,1,0,6,8,0,0,0,0,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x195d344831439882c518828c2),(1,p 0x2689e318c)] ?_
  decide +kernel

theorem step156685 : Forces 13 101 11 [2,1,0,6,0,8,0,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156686 : Forces 13 101 11 [2,1,10,6,0,8,0,0,0,7,5,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step156687 : Forces 13 101 11 [2,1,0,6,10,8,0,0,0,7,5,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step238447 : Forces 13 101 12 [2,1,0,6,0,8,10,0,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step238448 : Forces 13 101 12 [2,1,11,6,0,8,10,0,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step238449 : Forces 13 101 12 [2,1,0,6,11,8,10,0,0,7,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x194c841c420c24418820c2),(1666,p 0x264210),(1667,p 0x4210)] ?_
  decide +kernel

theorem step396379 : Forces 13 101 14 [2,1,0,6,0,8,10,11,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396380 : Forces 13 101 14 [2,1,13,6,0,8,10,11,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396381 : Forces 13 101 14 [2,1,0,6,13,8,10,11,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step396382 : Forces 13 101 14 [2,1,0,6,0,8,10,11,13,7,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step333827 : Forces 13 101 13 [2,1,0,6,0,8,10,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step396379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396380⟩, True.intro⟩, step396381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238450 : Forces 13 101 12 [2,1,0,6,0,8,10,11,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step333827
  decide +kernel

theorem step238451 : Forces 13 101 12 [2,1,0,6,0,8,10,0,11,7,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step156688 : Forces 13 101 11 [2,1,0,6,0,8,10,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step238447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238448⟩, True.intro⟩, step238449⟩, True.intro⟩, True.intro⟩, step238450⟩, step238451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238452 : Forces 13 101 12 [2,1,0,6,0,8,0,10,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238453 : Forces 13 101 12 [2,1,11,6,0,8,0,10,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396383 : Forces 13 101 14 [2,1,0,6,11,8,0,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396384 : Forces 13 101 14 [2,1,13,6,11,8,0,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429215 : Forces 13 101 15 [2,1,0,6,11,8,13,10,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429216 : Forces 13 101 15 [2,1,14,6,11,8,13,10,0,7,5,4] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step429217 : Forces 13 101 15 [2,1,0,6,11,8,13,10,14,7,5,4] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step396385 : Forces 13 101 14 [2,1,0,6,11,8,13,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step429215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396386 : Forces 13 101 14 [2,1,0,6,11,8,0,10,13,7,5,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step333828 : Forces 13 101 13 [2,1,0,6,11,8,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step396383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396385⟩, True.intro⟩, step396386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238454 : Forces 13 101 12 [2,1,0,6,11,8,0,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step333828
  decide +kernel

theorem step396387 : Forces 13 101 14 [2,1,0,6,0,8,11,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396388 : Forces 13 101 14 [2,1,13,6,0,8,11,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396389 : Forces 13 101 14 [2,1,0,6,13,8,11,10,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step396390 : Forces 13 101 14 [2,1,0,6,0,8,11,10,13,7,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step333829 : Forces 13 101 13 [2,1,0,6,0,8,11,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step396387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396388⟩, True.intro⟩, step396389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238455 : Forces 13 101 12 [2,1,0,6,0,8,11,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step333829
  decide +kernel

theorem step238456 : Forces 13 101 12 [2,1,0,6,0,8,0,10,11,7,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step156689 : Forces 13 101 11 [2,1,0,6,0,8,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step238452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238453⟩, True.intro⟩, step238454⟩, True.intro⟩, step238455⟩, True.intro⟩, step238456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156690 : Forces 13 101 11 [2,1,0,6,0,8,0,0,10,7,5,4] [] Required := by
  refine priced 10002 [(556,p 0x5d320e61e314824418820c2),(1111,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step93630 : Forces 13 101 10 [2,1,0,6,0,8,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step156685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156686⟩, True.intro⟩, step156687⟩, True.intro⟩, step156688⟩, step156689⟩, step156690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45399 : Forces 13 101 9 [2,1,0,6,0,8,0,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step93630
  decide +kernel

theorem step156691 : Forces 13 101 11 [2,1,0,6,0,0,8,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step156692 : Forces 13 101 11 [2,1,10,6,0,0,8,0,0,7,5,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step156693 : Forces 13 101 11 [2,1,0,6,10,0,8,0,0,7,5,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step238457 : Forces 13 101 12 [2,1,0,6,0,10,8,0,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step238458 : Forces 13 101 12 [2,1,11,6,0,10,8,0,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396391 : Forces 13 101 14 [2,1,0,6,11,10,8,0,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step396392 : Forces 13 101 14 [2,1,13,6,11,10,8,0,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396393 : Forces 13 101 14 [2,1,0,6,11,10,8,13,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step396394 : Forces 13 101 14 [2,1,0,6,11,10,8,0,13,7,5,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step333830 : Forces 13 101 13 [2,1,0,6,11,10,8,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step396391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396393⟩, step396394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238459 : Forces 13 101 12 [2,1,0,6,11,10,8,0,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step333830
  decide +kernel

theorem step396395 : Forces 13 101 14 [2,1,0,6,0,10,8,11,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396396 : Forces 13 101 14 [2,1,13,6,0,10,8,11,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396397 : Forces 13 101 14 [2,1,0,6,13,10,8,11,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step396398 : Forces 13 101 14 [2,1,0,6,0,10,8,11,13,7,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step333831 : Forces 13 101 13 [2,1,0,6,0,10,8,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step396395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396396⟩, True.intro⟩, step396397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238460 : Forces 13 101 12 [2,1,0,6,0,10,8,11,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step333831
  decide +kernel

theorem step238461 : Forces 13 101 12 [2,1,0,6,0,10,8,0,11,7,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step156694 : Forces 13 101 11 [2,1,0,6,0,10,8,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step238457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238458⟩, True.intro⟩, step238459⟩, True.intro⟩, True.intro⟩, step238460⟩, step238461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238462 : Forces 13 101 12 [2,1,0,6,0,0,8,10,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step238463 : Forces 13 101 12 [2,1,11,6,0,0,8,10,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396399 : Forces 13 101 14 [2,1,0,6,11,0,8,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396400 : Forces 13 101 14 [2,1,13,6,11,0,8,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429218 : Forces 13 101 15 [2,1,0,6,11,13,8,10,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429219 : Forces 13 101 15 [2,1,14,6,11,13,8,10,0,7,5,4] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step429220 : Forces 13 101 15 [2,1,0,6,11,13,8,10,14,7,5,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step396401 : Forces 13 101 14 [2,1,0,6,11,13,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step429218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396402 : Forces 13 101 14 [2,1,0,6,11,0,8,10,13,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step333832 : Forces 13 101 13 [2,1,0,6,11,0,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step396399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396400⟩, True.intro⟩, True.intro⟩, step396401⟩, True.intro⟩, True.intro⟩, step396402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238464 : Forces 13 101 12 [2,1,0,6,11,0,8,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step333832
  decide +kernel

theorem step396403 : Forces 13 101 14 [2,1,0,6,0,11,8,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396404 : Forces 13 101 14 [2,1,13,6,0,11,8,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396405 : Forces 13 101 14 [2,1,0,6,13,11,8,10,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step396406 : Forces 13 101 14 [2,1,0,6,0,11,8,10,13,7,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step333833 : Forces 13 101 13 [2,1,0,6,0,11,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step396403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396404⟩, True.intro⟩, step396405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238465 : Forces 13 101 12 [2,1,0,6,0,11,8,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step333833
  decide +kernel

theorem step238466 : Forces 13 101 12 [2,1,0,6,0,0,8,10,11,7,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step156695 : Forces 13 101 11 [2,1,0,6,0,0,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step238462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238463⟩, True.intro⟩, step238464⟩, step238465⟩, True.intro⟩, True.intro⟩, step238466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156696 : Forces 13 101 11 [2,1,0,6,0,0,8,0,10,7,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c79e314824418820c2),(1666,p 0x21081a294a)] ?_
  decide +kernel

theorem step93631 : Forces 13 101 10 [2,1,0,6,0,0,8,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step156691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156692⟩, True.intro⟩, step156693⟩, step156694⟩, True.intro⟩, step156695⟩, step156696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45400 : Forces 13 101 9 [2,1,0,6,0,0,8,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step93631
  decide +kernel

theorem step156697 : Forces 13 101 11 [2,1,0,6,0,0,0,8,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step156698 : Forces 13 101 11 [2,1,10,6,0,0,0,8,0,7,5,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step156699 : Forces 13 101 11 [2,1,0,6,10,0,0,8,0,7,5,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step238467 : Forces 13 101 12 [2,1,0,6,0,10,0,8,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238468 : Forces 13 101 12 [2,1,11,6,0,10,0,8,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396407 : Forces 13 101 14 [2,1,0,6,11,10,0,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396408 : Forces 13 101 14 [2,1,13,6,11,10,0,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396409 : Forces 13 101 14 [2,1,0,6,11,10,13,8,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step396410 : Forces 13 101 14 [2,1,0,6,11,10,0,8,13,7,5,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step333834 : Forces 13 101 13 [2,1,0,6,11,10,0,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step396407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396409⟩, True.intro⟩, step396410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238469 : Forces 13 101 12 [2,1,0,6,11,10,0,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step333834
  decide +kernel

theorem step396411 : Forces 13 101 14 [2,1,0,6,0,10,11,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396412 : Forces 13 101 14 [2,1,13,6,0,10,11,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396413 : Forces 13 101 14 [2,1,0,6,13,10,11,8,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step396414 : Forces 13 101 14 [2,1,0,6,0,10,11,8,13,7,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step333835 : Forces 13 101 13 [2,1,0,6,0,10,11,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step396411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396412⟩, True.intro⟩, step396413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238470 : Forces 13 101 12 [2,1,0,6,0,10,11,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step333835
  decide +kernel

theorem step238471 : Forces 13 101 12 [2,1,0,6,0,10,0,8,11,7,5,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step156700 : Forces 13 101 11 [2,1,0,6,0,10,0,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step238467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238468⟩, True.intro⟩, step238469⟩, True.intro⟩, step238470⟩, True.intro⟩, step238471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238472 : Forces 13 101 12 [2,1,0,6,0,0,10,8,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step238473 : Forces 13 101 12 [2,1,11,6,0,0,10,8,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396415 : Forces 13 101 14 [2,1,0,6,11,0,10,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396416 : Forces 13 101 14 [2,1,13,6,11,0,10,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429221 : Forces 13 101 15 [2,1,0,6,11,13,10,8,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429222 : Forces 13 101 15 [2,1,14,6,11,13,10,8,0,7,5,4] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step429223 : Forces 13 101 15 [2,1,0,6,11,13,10,8,14,7,5,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step396417 : Forces 13 101 14 [2,1,0,6,11,13,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step429221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396418 : Forces 13 101 14 [2,1,0,6,11,0,10,8,13,7,5,4] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step333836 : Forces 13 101 13 [2,1,0,6,11,0,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step396415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396416⟩, True.intro⟩, True.intro⟩, step396417⟩, True.intro⟩, True.intro⟩, step396418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238474 : Forces 13 101 12 [2,1,0,6,11,0,10,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step333836
  decide +kernel

theorem step396419 : Forces 13 101 14 [2,1,0,6,0,11,10,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396420 : Forces 13 101 14 [2,1,13,6,0,11,10,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429224 : Forces 13 101 15 [2,1,0,6,13,11,10,8,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429225 : Forces 13 101 15 [2,1,14,6,13,11,10,8,0,7,5,4] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step429226 : Forces 13 101 15 [2,1,0,6,13,11,10,8,14,7,5,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step396421 : Forces 13 101 14 [2,1,0,6,13,11,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step429224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396422 : Forces 13 101 14 [2,1,0,6,0,11,10,8,13,7,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step333837 : Forces 13 101 13 [2,1,0,6,0,11,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step396419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396420⟩, True.intro⟩, step396421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238475 : Forces 13 101 12 [2,1,0,6,0,11,10,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step333837
  decide +kernel

theorem step238476 : Forces 13 101 12 [2,1,0,6,0,0,10,8,11,7,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step156701 : Forces 13 101 11 [2,1,0,6,0,0,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step238472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238473⟩, True.intro⟩, step238474⟩, step238475⟩, True.intro⟩, True.intro⟩, step238476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156702 : Forces 13 101 11 [2,1,0,6,0,0,0,8,10,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step93632 : Forces 13 101 10 [2,1,0,6,0,0,0,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step156697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156698⟩, True.intro⟩, step156699⟩, step156700⟩, step156701⟩, True.intro⟩, step156702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45401 : Forces 13 101 9 [2,1,0,6,0,0,0,8,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step93632
  decide +kernel

theorem step45402 : Forces 13 101 9 [2,1,0,6,0,0,0,0,8,7,5,4] [] Required := by
  refine priced 9998 [(370,p 0xcaa89e39482c518828c2),(741,p 0xba689e394824418820c2),(370,p 0xaa279a314824418820c2),(741,p 0x79a294a)] ?_
  decide +kernel

theorem step20039 : Forces 13 101 8 [2,1,0,6,0,0,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step45396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45397⟩, True.intro⟩, step45398⟩, step45399⟩, step45400⟩, step45401⟩, step45402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20040 : Forces 13 101 8 [2,1,0,0,6,0,0,0,0,0,5,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step20041 : Forces 13 101 8 [2,1,7,0,6,0,0,0,0,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x65955344831468a41852082902),(1,p 0x2a9a279a318a),(1,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step20042 : Forces 13 101 8 [2,1,0,7,6,0,0,0,0,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6595d344831439882c518828c2),(1,p 0xaa689e318c)] ?_
  decide +kernel

end Pure13L101
