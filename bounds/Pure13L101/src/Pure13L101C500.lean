import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29071 : Forces 13 101 9 [1,4,0,0,6,0,0,7,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step61787 : Forces 13 101 10 [1,4,8,0,6,0,0,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step61788 : Forces 13 101 10 [1,4,8,9,6,0,0,7,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step114536 : Forces 13 101 11 [1,4,8,0,6,9,0,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step114537 : Forces 13 101 11 [1,4,8,10,6,9,0,7,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step182708 : Forces 13 101 12 [1,4,8,0,6,9,10,7,0,2,0,3] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step182709 : Forces 13 101 12 [1,4,8,11,6,9,10,7,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step182710 : Forces 13 101 12 [1,4,8,0,6,9,10,7,11,2,0,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step182711 : Forces 13 101 12 [1,4,8,0,6,9,10,7,0,2,11,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step114538 : Forces 13 101 11 [1,4,8,0,6,9,10,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step182708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182710⟩, True.intro⟩, step182711⟩, True.intro⟩
  decide +kernel

theorem step114539 : Forces 13 101 11 [1,4,8,0,6,9,0,7,10,2,0,3] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step114540 : Forces 13 101 11 [1,4,8,0,6,9,0,7,0,2,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step61789 : Forces 13 101 10 [1,4,8,0,6,9,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step114536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114537⟩, True.intro⟩, True.intro⟩, step114538⟩, True.intro⟩, step114539⟩, True.intro⟩, step114540⟩, True.intro⟩
  decide +kernel

theorem step61790 : Forces 13 101 10 [1,4,8,0,6,0,9,7,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x64c5a852523c63142108)] ?_
  decide +kernel

theorem step61791 : Forces 13 101 10 [1,4,8,0,6,0,0,7,9,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41754931489041862083102),(104,p 0x3262d4316918b41754931478e41862083102),(48,p 0x3262d4316918b41754831478e41862083102),(19,p 0x3262d4316918b41744831478e41852082902),(200,p 0x3262d4316918b41744831468c41852082902),(200,p 0x3262d4316918b41544831468c41852082902),(19,p 0x3262d4316916b41544831468c41852082902),(19,p 0x3262d4316916b41144731468a41852082902),(57,p 0x3262d4316916b41144731458a41842082102),(38,p 0x19316a18b49144731458a41842082102),(19,p 0xc98b51144631458a41842082102),(915,p 0x3262d444f18c5122106)] ?_
  decide +kernel

theorem step61792 : Forces 13 101 10 [1,4,8,0,6,0,0,7,0,2,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step29072 : Forces 13 101 9 [1,4,8,0,6,0,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step61787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61788⟩, True.intro⟩, step61789⟩, step61790⟩, True.intro⟩, step61791⟩, True.intro⟩, step61792⟩, True.intro⟩
  decide +kernel

theorem step29073 : Forces 13 101 9 [1,4,0,8,6,0,0,7,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c989415448314418834518828c2)] ?_
  decide +kernel

theorem step61793 : Forces 13 101 10 [1,4,0,0,6,8,0,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step61794 : Forces 13 101 10 [1,4,9,0,6,8,0,7,0,2,0,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step61795 : Forces 13 101 10 [1,4,0,9,6,8,0,7,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step114541 : Forces 13 101 11 [1,4,0,0,6,8,9,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step114542 : Forces 13 101 11 [1,4,10,0,6,8,9,7,0,2,0,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step114543 : Forces 13 101 11 [1,4,0,10,6,8,9,7,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step114544 : Forces 13 101 11 [1,4,0,0,6,8,9,7,10,2,0,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step114545 : Forces 13 101 11 [1,4,0,0,6,8,9,7,0,2,10,3] [] Required := by
  refine priced 10000 [(1667,p 0xa94940d1c318818c2),(1666,p 0x14948d1c318818c2)] ?_
  decide +kernel

theorem step61796 : Forces 13 101 10 [1,4,0,0,6,8,9,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step114541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114542⟩, step114543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114544⟩, True.intro⟩, step114545⟩, True.intro⟩
  decide +kernel

theorem step61797 : Forces 13 101 10 [1,4,0,0,6,8,0,7,9,2,0,3] [] Required := by
  refine priced 17 [(1,p 0x3262d4316918b41524e610728d34518828c2),(1,p 0x3262d4316918b41324e610728d2c418820c2)] ?_
  decide +kernel

theorem step61798 : Forces 13 101 10 [1,4,0,0,6,8,0,7,0,2,9,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step29074 : Forces 13 101 9 [1,4,0,0,6,8,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step61793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61794⟩, step61795⟩, True.intro⟩, True.intro⟩, step61796⟩, True.intro⟩, step61797⟩, True.intro⟩, step61798⟩, True.intro⟩
  decide +kernel

theorem step61799 : Forces 13 101 10 [1,4,0,0,6,0,8,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step114546 : Forces 13 101 11 [1,4,9,0,6,0,8,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step114547 : Forces 13 101 11 [1,4,9,10,6,0,8,7,0,2,0,3] [] Required := by
  refine priced 10000 [(385,p 0x3262d464c4a0524e4c83143188),(1153,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step114548 : Forces 13 101 11 [1,4,9,0,6,10,8,7,0,2,0,3] [] Required := by
  refine priced 10002 [(556,p 0x64c5a8c94940a49c68a41852082902),(555,p 0xc98b5152928162106),(1111,p 0xc98b5152528162106)] ?_
  decide +kernel

theorem step114549 : Forces 13 101 11 [1,4,9,0,6,0,8,7,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step114550 : Forces 13 101 11 [1,4,9,0,6,0,8,7,0,2,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step61800 : Forces 13 101 10 [1,4,9,0,6,0,8,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step114546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114547⟩, True.intro⟩, step114548⟩, True.intro⟩, True.intro⟩, step114549⟩, True.intro⟩, step114550⟩, True.intro⟩
  decide +kernel

theorem step61801 : Forces 13 101 10 [1,4,0,9,6,0,8,7,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step61802 : Forces 13 101 10 [1,4,0,0,6,9,8,7,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step61803 : Forces 13 101 10 [1,4,0,0,6,0,8,7,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step114551 : Forces 13 101 11 [1,4,0,0,6,0,8,7,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step114552 : Forces 13 101 11 [1,4,10,0,6,0,8,7,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step359001 : Forces 13 101 14 [1,4,0,10,6,0,8,7,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step359002 : Forces 13 101 14 [1,4,13,10,6,0,8,7,0,2,9,3] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e4483143988),(1,p 0x318c)] ?_
  decide +kernel

theorem step449427 : Forces 13 101 18 [1,4,0,10,6,13,8,7,0,2,9,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449428 : Forces 13 101 18 [1,4,17,10,6,13,8,7,0,2,9,3] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step449429 : Forces 13 101 18 [1,4,0,10,6,13,8,7,17,2,9,3] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step445231 : Forces 13 101 17 [1,4,0,10,6,13,8,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step449427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434248 : Forces 13 101 16 [1,4,0,10,6,13,8,7,0,2,9,3] [] Required := by
  refine advance 3 5 ?_ step445231
  decide +kernel

theorem step409008 : Forces 13 101 15 [1,4,0,10,6,13,8,7,0,2,9,3] [] Required := by
  refine advance 6 8 ?_ step434248
  decide +kernel

theorem step359003 : Forces 13 101 14 [1,4,0,10,6,13,8,7,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409008
  decide +kernel

theorem step359004 : Forces 13 101 14 [1,4,0,10,6,0,8,7,13,2,9,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step270466 : Forces 13 101 13 [1,4,0,10,6,0,8,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step359001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359002⟩, True.intro⟩, True.intro⟩, step359003⟩, True.intro⟩, True.intro⟩, step359004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182712 : Forces 13 101 12 [1,4,0,10,6,0,8,7,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270466
  decide +kernel

theorem step114553 : Forces 13 101 11 [1,4,0,10,6,0,8,7,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182712
  decide +kernel

theorem step359005 : Forces 13 101 14 [1,4,0,0,6,10,8,7,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step359006 : Forces 13 101 14 [1,4,13,0,6,10,8,7,0,2,9,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step449430 : Forces 13 101 18 [1,4,0,13,6,10,8,7,0,2,9,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449431 : Forces 13 101 18 [1,4,17,13,6,10,8,7,0,2,9,3] [] Required := by
  refine priced 10000 [(3333,p 0x5252),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step449432 : Forces 13 101 18 [1,4,0,13,6,10,8,7,17,2,9,3] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step445232 : Forces 13 101 17 [1,4,0,13,6,10,8,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step449430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434249 : Forces 13 101 16 [1,4,0,13,6,10,8,7,0,2,9,3] [] Required := by
  refine advance 4 6 ?_ step445232
  decide +kernel

theorem step409009 : Forces 13 101 15 [1,4,0,13,6,10,8,7,0,2,9,3] [] Required := by
  refine advance 6 8 ?_ step434249
  decide +kernel

theorem step359007 : Forces 13 101 14 [1,4,0,13,6,10,8,7,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409009
  decide +kernel

theorem step359008 : Forces 13 101 14 [1,4,0,0,6,10,8,7,13,2,9,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step270467 : Forces 13 101 13 [1,4,0,0,6,10,8,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step359005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359006⟩, step359007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182713 : Forces 13 101 12 [1,4,0,0,6,10,8,7,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270467
  decide +kernel

theorem step114554 : Forces 13 101 11 [1,4,0,0,6,10,8,7,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182713
  decide +kernel

theorem step114555 : Forces 13 101 11 [1,4,0,0,6,0,8,7,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61804 : Forces 13 101 10 [1,4,0,0,6,0,8,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step114551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114552⟩, step114553⟩, True.intro⟩, step114554⟩, True.intro⟩, True.intro⟩, step114555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29075 : Forces 13 101 9 [1,4,0,0,6,0,8,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step61799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61800⟩, step61801⟩, True.intro⟩, step61802⟩, True.intro⟩, True.intro⟩, step61803⟩, True.intro⟩, step61804⟩, True.intro⟩
  decide +kernel

theorem step29076 : Forces 13 101 9 [1,4,0,0,6,0,0,7,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step61805 : Forces 13 101 10 [1,4,0,0,6,0,0,7,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step61806 : Forces 13 101 10 [1,4,9,0,6,0,0,7,0,2,8,3] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step61807 : Forces 13 101 10 [1,4,0,9,6,0,0,7,0,2,8,3] [] Required := by
  refine priced 10001 [(741,p 0xc98941544831439882c518828c2),(370,p 0xc96941144731431882c518828c2),(1482,p 0x1e318c),(370,p 0x318c)] ?_
  decide +kernel

theorem step270468 : Forces 13 101 13 [1,4,0,0,6,9,0,7,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step270469 : Forces 13 101 13 [1,4,12,0,6,9,0,7,0,2,8,3] [] Required := by
  refine priced 2 [(1,p 0x14948839c2908)] ?_
  decide +kernel

theorem step409010 : Forces 13 101 15 [1,4,0,12,6,9,0,7,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step409011 : Forces 13 101 15 [1,4,14,12,6,9,0,7,0,2,8,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step445233 : Forces 13 101 17 [1,4,0,12,6,9,14,7,0,2,8,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445234 : Forces 13 101 17 [1,4,16,12,6,9,14,7,0,2,8,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step445235 : Forces 13 101 17 [1,4,0,12,6,9,14,7,16,2,8,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step434250 : Forces 13 101 16 [1,4,0,12,6,9,14,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step445233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409012 : Forces 13 101 15 [1,4,0,12,6,9,14,7,0,2,8,3] [] Required := by
  refine advance 4 6 ?_ step434250
  decide +kernel

theorem step409013 : Forces 13 101 15 [1,4,0,12,6,9,0,7,14,2,8,3] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step359009 : Forces 13 101 14 [1,4,0,12,6,9,0,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step409010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409012⟩, True.intro⟩, step409013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270470 : Forces 13 101 13 [1,4,0,12,6,9,0,7,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359009
  decide +kernel

theorem step409014 : Forces 13 101 15 [1,4,0,0,6,9,12,7,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step409015 : Forces 13 101 15 [1,4,14,0,6,9,12,7,0,2,8,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step445236 : Forces 13 101 17 [1,4,0,14,6,9,12,7,0,2,8,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445237 : Forces 13 101 17 [1,4,16,14,6,9,12,7,0,2,8,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step445238 : Forces 13 101 17 [1,4,0,14,6,9,12,7,16,2,8,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step434251 : Forces 13 101 16 [1,4,0,14,6,9,12,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step445236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409016 : Forces 13 101 15 [1,4,0,14,6,9,12,7,0,2,8,3] [] Required := by
  refine advance 4 6 ?_ step434251
  decide +kernel

theorem step409017 : Forces 13 101 15 [1,4,0,0,6,9,12,7,14,2,8,3] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step359010 : Forces 13 101 14 [1,4,0,0,6,9,12,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step409014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409015⟩, step409016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270471 : Forces 13 101 13 [1,4,0,0,6,9,12,7,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359010
  decide +kernel

theorem step270472 : Forces 13 101 13 [1,4,0,0,6,9,0,7,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step182714 : Forces 13 101 12 [1,4,0,0,6,9,0,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step270468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270469⟩, step270470⟩, True.intro⟩, True.intro⟩, step270471⟩, True.intro⟩, step270472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114556 : Forces 13 101 11 [1,4,0,0,6,9,0,7,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182714
  decide +kernel

theorem step61808 : Forces 13 101 10 [1,4,0,0,6,9,0,7,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114556
  decide +kernel

theorem step270473 : Forces 13 101 13 [1,4,0,0,6,0,9,7,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step270474 : Forces 13 101 13 [1,4,12,0,6,0,9,7,0,2,8,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step409018 : Forces 13 101 15 [1,4,0,12,6,0,9,7,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step409019 : Forces 13 101 15 [1,4,14,12,6,0,9,7,0,2,8,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step434252 : Forces 13 101 16 [1,4,0,12,6,14,9,7,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434253 : Forces 13 101 16 [1,4,15,12,6,14,9,7,0,2,8,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step434254 : Forces 13 101 16 [1,4,0,12,6,14,9,7,15,2,8,3] [] Required := by
  refine collision 3 6 7 11 32 ?_
  decide +kernel

theorem step409020 : Forces 13 101 15 [1,4,0,12,6,14,9,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step434252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409021 : Forces 13 101 15 [1,4,0,12,6,0,9,7,14,2,8,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step359011 : Forces 13 101 14 [1,4,0,12,6,0,9,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step409018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409019⟩, True.intro⟩, True.intro⟩, step409020⟩, True.intro⟩, True.intro⟩, step409021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270475 : Forces 13 101 13 [1,4,0,12,6,0,9,7,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359011
  decide +kernel

theorem step409022 : Forces 13 101 15 [1,4,0,0,6,12,9,7,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step409023 : Forces 13 101 15 [1,4,14,0,6,12,9,7,0,2,8,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step434255 : Forces 13 101 16 [1,4,0,14,6,12,9,7,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434256 : Forces 13 101 16 [1,4,15,14,6,12,9,7,0,2,8,3] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step434257 : Forces 13 101 16 [1,4,0,14,6,12,9,7,15,2,8,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step409024 : Forces 13 101 15 [1,4,0,14,6,12,9,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step434255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409025 : Forces 13 101 15 [1,4,0,0,6,12,9,7,14,2,8,3] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step359012 : Forces 13 101 14 [1,4,0,0,6,12,9,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step409022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409023⟩, step409024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270476 : Forces 13 101 13 [1,4,0,0,6,12,9,7,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359012
  decide +kernel

theorem step270477 : Forces 13 101 13 [1,4,0,0,6,0,9,7,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step182715 : Forces 13 101 12 [1,4,0,0,6,0,9,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step270473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270474⟩, step270475⟩, True.intro⟩, step270476⟩, True.intro⟩, True.intro⟩, step270477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114557 : Forces 13 101 11 [1,4,0,0,6,0,9,7,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182715
  decide +kernel

theorem step61809 : Forces 13 101 10 [1,4,0,0,6,0,9,7,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114557
  decide +kernel

theorem step61810 : Forces 13 101 10 [1,4,0,0,6,0,0,7,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29077 : Forces 13 101 9 [1,4,0,0,6,0,0,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step61805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61806⟩, step61807⟩, True.intro⟩, step61808⟩, step61809⟩, True.intro⟩, step61810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13350 : Forces 13 101 8 [1,4,0,0,6,0,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step29071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29072⟩, step29073⟩, True.intro⟩, step29074⟩, step29075⟩, True.intro⟩, step29076⟩, True.intro⟩, step29077⟩, True.intro⟩
  decide +kernel

theorem step13351 : Forces 13 101 8 [1,4,0,0,6,0,0,0,7,2,0,3] [] Required := by
  refine priced 9998 [(103,p 0xc98b50c5a4caea92628f34618830c2),(103,p 0xc98b50c5a4caaa92628f34618830c2),(103,p 0xc98b50c5a4caaa92628f34518828c2),(516,p 0xc98b50c5a4aa678e628d2c418820c2),(412,p 0xc98b50c5a4aa678e628d24318818c2),(309,p 0xc98b50c5a4aa278e628b24318818c2)] ?_
  decide +kernel

theorem step13352 : Forces 13 101 8 [1,4,0,0,6,0,0,0,0,2,7,3] [] Required := by
  refine priced 10000 [(3333,p 0x2a8a268c628b1c318818c2),(1667,p 0x5513c63182108),(1667,p 0x113c63182108)] ?_
  decide +kernel

theorem step13353 : Forces 13 101 8 [1,4,0,0,0,6,0,0,0,2,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step29078 : Forces 13 101 9 [1,4,7,0,0,6,0,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step29079 : Forces 13 101 9 [1,4,7,8,0,6,0,0,0,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb2b94731320a41051862883142),(104,p 0x64c5a8cb2b9473131ca40e51862883142),(48,p 0x64c5a8cb2b9473111ca40e51862883142),(19,p 0x64c5a8cb2b9073111ca40e51852882942),(200,p 0x64c5a8cb2b90731118a40c51852882942),(200,p 0x64c5a8cb2a90731118a40c51852882942),(19,p 0x64c5a8caea90731118a40c51852882942),(19,p 0x64c5a8cae890730f18a40a51852882942),(57,p 0x19316a32ba241cc3c52902946),(38,p 0x19316a32aa241cc3c52902946),(19,p 0x19316a2aaa241cc3452902946),(915,p 0x3262d4551447398314a)] ?_
  decide +kernel

theorem step29080 : Forces 13 101 9 [1,4,7,0,8,6,0,0,0,2,0,3] [] Required := by
  refine priced 9998 [(571,p 0x64c5a8cb2a94730839478c41862083102),(143,p 0x64c5a8caa890730739468c41852082902),(715,p 0x3262d45514473982108),(428,p 0x3262d45513c73982108)] ?_
  decide +kernel

theorem step29081 : Forces 13 101 9 [1,4,7,0,0,6,8,0,0,2,0,3] [] Required := by
  refine priced 10001 [(385,p 0x64c5a8cb2520e29062278c41862083102),(384,p 0x64c5a8caa520e21062268a41842082102),(1154,p 0xc98b51544841c6922106)] ?_
  decide +kernel

theorem step61811 : Forces 13 101 10 [1,4,7,0,0,6,0,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step61812 : Forces 13 101 10 [1,4,7,9,0,6,0,8,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step61813 : Forces 13 101 10 [1,4,7,0,9,6,0,8,0,2,0,3] [] Required := by
  refine priced 10004 [(541,p 0x3262d464c4a0a94730839478c41862083102),(270,p 0x3262d45ca4a0890730739468a41842082102),(540,p 0x64c5a852524473982108),(541,p 0x64c5a852523c73982108)] ?_
  decide +kernel

theorem step61814 : Forces 13 101 10 [1,4,7,0,0,6,9,8,0,2,0,3] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e58841842082102),(833,p 0x3262d454a4a07922106)] ?_
  decide +kernel

theorem step61815 : Forces 13 101 10 [1,4,7,0,0,6,0,8,9,2,0,3] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step61816 : Forces 13 101 10 [1,4,7,0,0,6,0,8,0,2,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step29082 : Forces 13 101 9 [1,4,7,0,0,6,0,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step61811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61812⟩, step61813⟩, True.intro⟩, step61814⟩, True.intro⟩, step61815⟩, True.intro⟩, step61816⟩, True.intro⟩
  decide +kernel

theorem step29083 : Forces 13 101 9 [1,4,7,0,0,6,0,0,8,2,0,3] [] Required := by
  refine priced 10000 [(357,p 0x64c5a862d265528e62278c41862083102),(536,p 0x64c5a862d255520e61e68a41842082102),(178,p 0x64c5a862d255120e61e58841842082102),(715,p 0x3262d444f1ce61a2108)] ?_
  decide +kernel

theorem step29084 : Forces 13 101 9 [1,4,7,0,0,6,0,0,0,2,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step13354 : Forces 13 101 8 [1,4,7,0,0,6,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29079⟩, step29080⟩, True.intro⟩, step29081⟩, step29082⟩, step29083⟩, True.intro⟩, step29084⟩, True.intro⟩
  decide +kernel

theorem step29085 : Forces 13 101 9 [1,4,0,7,0,6,0,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step29086 : Forces 13 101 9 [1,4,8,7,0,6,0,0,0,2,0,3] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb2b96731320a40e51862883142),(128,p 0x64c5a8cb2b96731120a40c51862883142),(45,p 0x64c5a8cb2a9473111ca40c51862883142),(21,p 0x19316a32ca241cc4472903146),(12,p 0xc98b51965120e6223148),(145,p 0xc98b51965120e61e3148),(160,p 0xc98b51955120e61e3148),(780,p 0xc98b51755120e61e3148),(20,p 0xc98b5174d120e61e3148),(140,p 0xc98b51745120e61e3148),(66,p 0x3262d44d1448398314a),(140,p 0x3262d44d13c7398314a)] ?_
  decide +kernel

theorem step61817 : Forces 13 101 10 [1,4,0,7,8,6,0,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step61818 : Forces 13 101 10 [1,4,9,7,8,6,0,0,0,2,0,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step61819 : Forces 13 101 10 [1,4,0,7,8,6,9,0,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step61820 : Forces 13 101 10 [1,4,0,7,8,6,0,9,0,2,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step61821 : Forces 13 101 10 [1,4,0,7,8,6,0,0,9,2,0,3] [] Required := by
  refine priced 10003 [(345,p 0x3262d4316932a94730839439c834518828c2),(345,p 0x3262d431692aa90730739439c82c418820c2),(230,p 0x19316a18b49544739839ca2c418820c2),(632,p 0x19316a18b49544739839ca24318818c2)] ?_
  decide +kernel

theorem step61822 : Forces 13 101 10 [1,4,0,7,8,6,0,0,0,2,9,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step29087 : Forces 13 101 9 [1,4,0,7,8,6,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step61817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61819⟩, step61820⟩, step61821⟩, True.intro⟩, step61822⟩, True.intro⟩
  decide +kernel

theorem step61823 : Forces 13 101 10 [1,4,0,7,0,6,8,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step61824 : Forces 13 101 10 [1,4,9,7,0,6,8,0,0,2,0,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step114558 : Forces 13 101 11 [1,4,0,7,9,6,8,0,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step114559 : Forces 13 101 11 [1,4,10,7,9,6,8,0,0,2,0,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step114560 : Forces 13 101 11 [1,4,0,7,9,6,8,10,0,2,0,3] [] Required := by
  refine priced 28 [(1,p 0xc98b519312818938a498524a3c718838c2),(1,p 0x64c5a8c98940a49c524c3c618830c2)] ?_
  decide +kernel

theorem step114561 : Forces 13 101 11 [1,4,0,7,9,6,8,0,10,2,0,3] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c420c2c418820c2)] ?_
  decide +kernel

theorem step114562 : Forces 13 101 11 [1,4,0,7,9,6,8,0,0,2,10,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step61825 : Forces 13 101 10 [1,4,0,7,9,6,8,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step114558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114560⟩, step114561⟩, True.intro⟩, step114562⟩, True.intro⟩
  decide +kernel

theorem step114563 : Forces 13 101 11 [1,4,0,7,0,6,8,9,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114564 : Forces 13 101 11 [1,4,10,7,0,6,8,9,0,2,0,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step114565 : Forces 13 101 11 [1,4,0,7,10,6,8,9,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step114566 : Forces 13 101 11 [1,4,0,7,0,6,8,9,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step182716 : Forces 13 101 12 [1,4,0,7,0,6,8,9,0,2,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step182717 : Forces 13 101 12 [1,4,11,7,0,6,8,9,0,2,10,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step182718 : Forces 13 101 12 [1,4,0,7,11,6,8,9,0,2,10,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step182719 : Forces 13 101 12 [1,4,0,7,0,6,8,9,11,2,10,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step114567 : Forces 13 101 11 [1,4,0,7,0,6,8,9,0,2,10,3] [] Required := by
  refine splitGap ?_ step182716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182717⟩, True.intro⟩, step182718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61826 : Forces 13 101 10 [1,4,0,7,0,6,8,9,0,2,0,3] [] Required := by
  refine splitGap ?_ step114563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114564⟩, True.intro⟩, step114565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114566⟩, True.intro⟩, step114567⟩, True.intro⟩
  decide +kernel

theorem step61827 : Forces 13 101 10 [1,4,0,7,0,6,8,0,9,2,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e21061e394824418820c2),(834,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step61828 : Forces 13 101 10 [1,4,0,7,0,6,8,0,0,2,9,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step29088 : Forces 13 101 9 [1,4,0,7,0,6,8,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step61823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61824⟩, True.intro⟩, step61825⟩, True.intro⟩, True.intro⟩, step61826⟩, step61827⟩, True.intro⟩, step61828⟩, True.intro⟩
  decide +kernel

theorem step61829 : Forces 13 101 10 [1,4,0,7,0,6,0,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step61830 : Forces 13 101 10 [1,4,9,7,0,6,0,8,0,2,0,3] [] Required := by
  refine priced 10000 [(588,p 0x19316a32625054839888e520528c2944),(588,p 0x64c5a8b94941120e61e3148),(589,p 0x19316a1494911ce61a2948)] ?_
  decide +kernel

theorem step61831 : Forces 13 101 10 [1,4,0,7,9,6,0,8,0,2,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step114568 : Forces 13 101 11 [1,4,0,7,0,6,9,8,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114569 : Forces 13 101 11 [1,4,10,7,0,6,9,8,0,2,0,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step114570 : Forces 13 101 11 [1,4,0,7,10,6,9,8,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step114571 : Forces 13 101 11 [1,4,0,7,0,6,9,8,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114572 : Forces 13 101 11 [1,4,0,7,0,6,9,8,0,2,10,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step61832 : Forces 13 101 10 [1,4,0,7,0,6,9,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step114568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114569⟩, True.intro⟩, step114570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114571⟩, True.intro⟩, step114572⟩, True.intro⟩
  decide +kernel

theorem step61833 : Forces 13 101 10 [1,4,0,7,0,6,0,8,9,2,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step114573 : Forces 13 101 11 [1,4,0,7,0,6,0,8,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step114574 : Forces 13 101 11 [1,4,10,7,0,6,0,8,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step359013 : Forces 13 101 14 [1,4,0,7,10,6,0,8,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359014 : Forces 13 101 14 [1,4,13,7,10,6,0,8,0,2,9,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step434258 : Forces 13 101 16 [1,4,0,7,10,6,13,8,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434259 : Forces 13 101 16 [1,4,15,7,10,6,13,8,0,2,9,3] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step434260 : Forces 13 101 16 [1,4,0,7,10,6,13,8,15,2,9,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step409026 : Forces 13 101 15 [1,4,0,7,10,6,13,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step434258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359015 : Forces 13 101 14 [1,4,0,7,10,6,13,8,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409026
  decide +kernel

theorem step359016 : Forces 13 101 14 [1,4,0,7,10,6,0,8,13,2,9,3] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step270478 : Forces 13 101 13 [1,4,0,7,10,6,0,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step359013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359015⟩, True.intro⟩, step359016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182720 : Forces 13 101 12 [1,4,0,7,10,6,0,8,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270478
  decide +kernel

theorem step114575 : Forces 13 101 11 [1,4,0,7,10,6,0,8,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182720
  decide +kernel

theorem step359017 : Forces 13 101 14 [1,4,0,7,0,6,10,8,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359018 : Forces 13 101 14 [1,4,13,7,0,6,10,8,0,2,9,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step434261 : Forces 13 101 16 [1,4,0,7,13,6,10,8,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434262 : Forces 13 101 16 [1,4,15,7,13,6,10,8,0,2,9,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step434263 : Forces 13 101 16 [1,4,0,7,13,6,10,8,15,2,9,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step409027 : Forces 13 101 15 [1,4,0,7,13,6,10,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step434261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359019 : Forces 13 101 14 [1,4,0,7,13,6,10,8,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409027
  decide +kernel

theorem step359020 : Forces 13 101 14 [1,4,0,7,0,6,10,8,13,2,9,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step270479 : Forces 13 101 13 [1,4,0,7,0,6,10,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step359017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359018⟩, True.intro⟩, step359019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182721 : Forces 13 101 12 [1,4,0,7,0,6,10,8,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270479
  decide +kernel

theorem step114576 : Forces 13 101 11 [1,4,0,7,0,6,10,8,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182721
  decide +kernel

theorem step114577 : Forces 13 101 11 [1,4,0,7,0,6,0,8,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61834 : Forces 13 101 10 [1,4,0,7,0,6,0,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step114573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114574⟩, True.intro⟩, step114575⟩, True.intro⟩, step114576⟩, True.intro⟩, step114577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29089 : Forces 13 101 9 [1,4,0,7,0,6,0,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step61829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61830⟩, True.intro⟩, step61831⟩, True.intro⟩, step61832⟩, True.intro⟩, step61833⟩, True.intro⟩, step61834⟩, True.intro⟩
  decide +kernel

theorem step29090 : Forces 13 101 9 [1,4,0,7,0,6,0,0,8,2,0,3] [] Required := by
  refine priced 10002 [(253,p 0x64c5a862d265528e622394834618830c2),(443,p 0x64c5a862d25d524e61e394824418820c2),(718,p 0x64c5a862d25511ce61e314824418820c2),(105,p 0x3262d444f1ce61a2948),(148,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step29091 : Forces 13 101 9 [1,4,0,7,0,6,0,0,0,2,8,3] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step13355 : Forces 13 101 8 [1,4,0,7,0,6,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29086⟩, True.intro⟩, step29087⟩, True.intro⟩, step29088⟩, step29089⟩, step29090⟩, True.intro⟩, step29091⟩, True.intro⟩
  decide +kernel

end Pure13L101
