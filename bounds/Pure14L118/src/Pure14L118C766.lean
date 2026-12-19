import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37611 : Forces 14 118 11 [1,6,0,4,0,0,0,0,8,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step37612 : Forces 14 118 11 [1,6,10,4,0,0,0,0,8,0,9,3,2] [] Required := by
  refine collision 2 4 10 13 14 ?_
  decide +kernel

theorem step37613 : Forces 14 118 11 [1,6,0,4,10,0,0,0,8,0,9,3,2] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step70858 : Forces 14 118 12 [1,6,0,4,0,10,0,0,8,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step70859 : Forces 14 118 12 [1,6,11,4,0,10,0,0,8,0,9,3,2] [] Required := by
  refine priced 9999 [(312,p 0x1b35492a992730f1ca40c51852882942),(625,p 0x6cd524aa649cc3c62902946),(782,p 0x2a52924d31ce61a3148)] ?_
  decide +kernel

theorem step70860 : Forces 14 118 12 [1,6,0,4,11,10,0,0,8,0,9,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b35492ea92730839439c834518828c2),(1,p 0x1b35492a992730839439c834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step70861 : Forces 14 118 12 [1,6,0,4,0,10,11,0,8,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step152428 : Forces 14 118 14 [1,6,0,4,0,10,0,11,8,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step152429 : Forces 14 118 14 [1,6,13,4,0,10,0,11,8,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step152430 : Forces 14 118 14 [1,6,0,4,13,10,0,11,8,0,9,3,2] [] Required := by
  refine priced 10003 [(526,p 0xd9aa48b520992730739439c834518828c2),(527,p 0xd9aa48a520992730739439c82c518828c2),(1579,p 0x39ce)] ?_
  decide +kernel

theorem step178535 : Forces 14 118 16 [1,6,0,4,0,10,13,11,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178536 : Forces 14 118 16 [1,6,15,4,0,10,13,11,8,0,9,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step178537 : Forces 14 118 16 [1,6,0,4,15,10,13,11,8,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step178538 : Forces 14 118 16 [1,6,0,4,0,10,13,11,8,15,9,3,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step169525 : Forces 14 118 15 [1,6,0,4,0,10,13,11,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step178535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178536⟩, True.intro⟩, step178537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152431 : Forces 14 118 14 [1,6,0,4,0,10,13,11,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169525
  decide +kernel

theorem step152432 : Forces 14 118 14 [1,6,0,4,0,10,0,11,8,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step117568 : Forces 14 118 13 [1,6,0,4,0,10,0,11,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step152428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152429⟩, True.intro⟩, step152430⟩, True.intro⟩, step152431⟩, True.intro⟩, True.intro⟩, step152432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70862 : Forces 14 118 12 [1,6,0,4,0,10,0,11,8,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117568
  decide +kernel

theorem step70863 : Forces 14 118 12 [1,6,0,4,0,10,0,0,8,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step37614 : Forces 14 118 11 [1,6,0,4,0,10,0,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step70858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70859⟩, True.intro⟩, step70860⟩, True.intro⟩, step70861⟩, step70862⟩, True.intro⟩, step70863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70864 : Forces 14 118 12 [1,6,0,4,0,0,10,0,8,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step70865 : Forces 14 118 12 [1,6,11,4,0,0,10,0,8,0,9,3,2] [] Required := by
  refine priced 10000 [(909,p 0x1b35492a4a0e4cf1ca40a51852882942),(455,p 0x2a52924c941c79a2948),(454,p 0xa94a49325071e294a)] ?_
  decide +kernel

theorem step70866 : Forces 14 118 12 [1,6,0,4,11,0,10,0,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a10840631818c6)] ?_
  decide +kernel

theorem step70867 : Forces 14 118 12 [1,6,0,4,0,11,10,0,8,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step152433 : Forces 14 118 14 [1,6,0,4,0,0,10,11,8,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step152434 : Forces 14 118 14 [1,6,13,4,0,0,10,11,8,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step152435 : Forces 14 118 14 [1,6,0,4,13,0,10,11,8,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c731439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step178539 : Forces 14 118 16 [1,6,0,4,0,13,10,11,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178540 : Forces 14 118 16 [1,6,15,4,0,13,10,11,8,0,9,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step178541 : Forces 14 118 16 [1,6,0,4,15,13,10,11,8,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step178542 : Forces 14 118 16 [1,6,0,4,0,13,10,11,8,15,9,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step169526 : Forces 14 118 15 [1,6,0,4,0,13,10,11,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step178539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178540⟩, True.intro⟩, step178541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152436 : Forces 14 118 14 [1,6,0,4,0,13,10,11,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169526
  decide +kernel

theorem step152437 : Forces 14 118 14 [1,6,0,4,0,0,10,11,8,13,9,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step117569 : Forces 14 118 13 [1,6,0,4,0,0,10,11,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step152433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152434⟩, True.intro⟩, step152435⟩, step152436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70868 : Forces 14 118 12 [1,6,0,4,0,0,10,11,8,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117569
  decide +kernel

theorem step70869 : Forces 14 118 12 [1,6,0,4,0,0,10,0,8,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37615 : Forces 14 118 11 [1,6,0,4,0,0,10,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step70864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70865⟩, True.intro⟩, step70866⟩, step70867⟩, True.intro⟩, step70868⟩, True.intro⟩, step70869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70870 : Forces 14 118 12 [1,6,0,4,0,0,0,10,8,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step70871 : Forces 14 118 12 [1,6,11,4,0,0,0,10,8,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step70872 : Forces 14 118 12 [1,6,0,4,11,0,0,10,8,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b354914a41344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step152438 : Forces 14 118 14 [1,6,0,4,0,11,0,10,8,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step152439 : Forces 14 118 14 [1,6,13,4,0,11,0,10,8,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x365a9229482641cc3462902946),(2,p 0x16a5111ce61a2948)] ?_
  decide +kernel

theorem step152440 : Forces 14 118 14 [1,6,0,4,13,11,0,10,8,0,9,3,2] [] Required := by
  refine priced 10003 [(526,p 0xd9aa48b520992730739439c834518828c2),(527,p 0xd9aa48a520992730739439c82c518828c2),(1579,p 0x39ce)] ?_
  decide +kernel

theorem step178543 : Forces 14 118 16 [1,6,0,4,0,11,13,10,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step183802 : Forces 14 118 17 [1,6,15,4,0,11,13,10,8,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x366a922d4814a3911ca40c51852882942),(2,p 0x36529229481e3148),(2,p 0xa528314a)] ?_
  decide +kernel

theorem step183803 : Forces 14 118 17 [1,6,15,4,16,11,13,10,8,0,9,3,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step183804 : Forces 14 118 17 [1,6,15,4,0,11,13,10,8,16,9,3,2] [] Required := by
  refine collision 1 4 9 11 25 ?_
  decide +kernel

theorem step178544 : Forces 14 118 16 [1,6,15,4,0,11,13,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step183802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183805 : Forces 14 118 17 [1,6,0,4,15,11,13,10,8,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183806 : Forces 14 118 17 [1,6,16,4,15,11,13,10,8,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step183807 : Forces 14 118 17 [1,6,0,4,15,11,13,10,8,16,9,3,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step178545 : Forces 14 118 16 [1,6,0,4,15,11,13,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step183805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178546 : Forces 14 118 16 [1,6,0,4,0,11,13,10,8,15,9,3,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step169527 : Forces 14 118 15 [1,6,0,4,0,11,13,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step178543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178544⟩, True.intro⟩, step178545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152441 : Forces 14 118 14 [1,6,0,4,0,11,13,10,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169527
  decide +kernel

theorem step152442 : Forces 14 118 14 [1,6,0,4,0,11,0,10,8,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step117570 : Forces 14 118 13 [1,6,0,4,0,11,0,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step152438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152439⟩, True.intro⟩, step152440⟩, True.intro⟩, step152441⟩, True.intro⟩, True.intro⟩, step152442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70873 : Forces 14 118 12 [1,6,0,4,0,11,0,10,8,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117570
  decide +kernel

theorem step152443 : Forces 14 118 14 [1,6,0,4,0,0,11,10,8,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step152444 : Forces 14 118 14 [1,6,13,4,0,0,11,10,8,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0xa5287962948)] ?_
  decide +kernel

theorem step178547 : Forces 14 118 16 [1,6,0,4,13,0,11,10,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step178548 : Forces 14 118 16 [1,6,15,4,13,0,11,10,8,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step183808 : Forces 14 118 17 [1,6,0,4,13,15,11,10,8,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183809 : Forces 14 118 17 [1,6,16,4,13,15,11,10,8,0,9,3,2] [] Required := by
  refine collision 1 4 5 7 26 ?_
  decide +kernel

theorem step183810 : Forces 14 118 17 [1,6,0,4,13,15,11,10,8,16,9,3,2] [] Required := by
  refine collision 4 6 9 12 28 ?_
  decide +kernel

theorem step178549 : Forces 14 118 16 [1,6,0,4,13,15,11,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step183808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178550 : Forces 14 118 16 [1,6,0,4,13,0,11,10,8,15,9,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step169528 : Forces 14 118 15 [1,6,0,4,13,0,11,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step178547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178548⟩, True.intro⟩, True.intro⟩, step178549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152445 : Forces 14 118 14 [1,6,0,4,13,0,11,10,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169528
  decide +kernel

theorem step178551 : Forces 14 118 16 [1,6,0,4,0,13,11,10,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178552 : Forces 14 118 16 [1,6,15,4,0,13,11,10,8,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step183811 : Forces 14 118 17 [1,6,0,4,15,13,11,10,8,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183812 : Forces 14 118 17 [1,6,16,4,15,13,11,10,8,0,9,3,2] [] Required := by
  refine collision 0 5 5 9 42 ?_
  decide +kernel

theorem step183813 : Forces 14 118 17 [1,6,0,4,15,13,11,10,8,16,9,3,2] [] Required := by
  refine collision 4 6 9 12 28 ?_
  decide +kernel

theorem step178553 : Forces 14 118 16 [1,6,0,4,15,13,11,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step183811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178554 : Forces 14 118 16 [1,6,0,4,0,13,11,10,8,15,9,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step169529 : Forces 14 118 15 [1,6,0,4,0,13,11,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step178551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178552⟩, True.intro⟩, step178553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152446 : Forces 14 118 14 [1,6,0,4,0,13,11,10,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169529
  decide +kernel

theorem step152447 : Forces 14 118 14 [1,6,0,4,0,0,11,10,8,13,9,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step117571 : Forces 14 118 13 [1,6,0,4,0,0,11,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step152443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152444⟩, True.intro⟩, step152445⟩, step152446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70874 : Forces 14 118 12 [1,6,0,4,0,0,11,10,8,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117571
  decide +kernel

theorem step70875 : Forces 14 118 12 [1,6,0,4,0,0,0,10,8,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step37616 : Forces 14 118 11 [1,6,0,4,0,0,0,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step70870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70871⟩, True.intro⟩, step70872⟩, step70873⟩, step70874⟩, True.intro⟩, True.intro⟩, step70875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37617 : Forces 14 118 11 [1,6,0,4,0,0,0,0,8,10,9,3,2] [] Required := by
  refine priced 58 [(4,p 0xbaa9a2394834518828c2),(2,p 0xaa689e314824418820c2),(2,p 0x2689e314a1c318818c2)] ?_
  decide +kernel

theorem step20280 : Forces 14 118 10 [1,6,0,4,0,0,0,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step37611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37612⟩, True.intro⟩, step37613⟩, step37614⟩, step37615⟩, step37616⟩, True.intro⟩, step37617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
