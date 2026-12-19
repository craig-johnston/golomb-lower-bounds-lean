import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29155 : Forces 13 101 9 [1,4,0,0,7,0,0,6,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step62009 : Forces 13 101 10 [1,4,8,0,7,0,0,6,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step62010 : Forces 13 101 10 [1,4,8,9,7,0,0,6,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step114766 : Forces 13 101 11 [1,4,8,0,7,9,0,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step114767 : Forces 13 101 11 [1,4,8,10,7,9,0,6,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step114768 : Forces 13 101 11 [1,4,8,0,7,9,10,6,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step114769 : Forces 13 101 11 [1,4,8,0,7,9,0,6,10,2,0,3] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step114770 : Forces 13 101 11 [1,4,8,0,7,9,0,6,0,2,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step62011 : Forces 13 101 10 [1,4,8,0,7,9,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114767⟩, True.intro⟩, True.intro⟩, step114768⟩, True.intro⟩, step114769⟩, True.intro⟩, step114770⟩, True.intro⟩
  decide +kernel

theorem step114771 : Forces 13 101 11 [1,4,8,0,7,0,9,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step114772 : Forces 13 101 11 [1,4,8,10,7,0,9,6,0,2,0,3] [] Required := by
  refine priced 10000 [(385,p 0x3262d464c4a0524e4c83143188),(1153,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step182785 : Forces 13 101 12 [1,4,8,0,7,10,9,6,0,2,0,3] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step182786 : Forces 13 101 12 [1,4,8,11,7,10,9,6,0,2,0,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step182787 : Forces 13 101 12 [1,4,8,0,7,10,9,6,11,2,0,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step182788 : Forces 13 101 12 [1,4,8,0,7,10,9,6,0,2,11,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step114773 : Forces 13 101 11 [1,4,8,0,7,10,9,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step182785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182787⟩, True.intro⟩, step182788⟩, True.intro⟩
  decide +kernel

theorem step114774 : Forces 13 101 11 [1,4,8,0,7,0,9,6,10,2,0,3] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step114775 : Forces 13 101 11 [1,4,8,0,7,0,9,6,0,2,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step62012 : Forces 13 101 10 [1,4,8,0,7,0,9,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114772⟩, True.intro⟩, step114773⟩, True.intro⟩, True.intro⟩, step114774⟩, True.intro⟩, step114775⟩, True.intro⟩
  decide +kernel

theorem step62013 : Forces 13 101 10 [1,4,8,0,7,0,0,6,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b4134c831478a41852082902),(1,p 0x19316a18b49344731468841842082102),(1,p 0xc98b5113c63142908)] ?_
  decide +kernel

theorem step62014 : Forces 13 101 10 [1,4,8,0,7,0,0,6,0,2,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step29156 : Forces 13 101 9 [1,4,8,0,7,0,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step62009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62010⟩, True.intro⟩, step62011⟩, step62012⟩, True.intro⟩, step62013⟩, True.intro⟩, step62014⟩, True.intro⟩
  decide +kernel

theorem step62015 : Forces 13 101 10 [1,4,0,8,7,0,0,6,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step62016 : Forces 13 101 10 [1,4,9,8,7,0,0,6,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step62017 : Forces 13 101 10 [1,4,0,8,7,9,0,6,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step62018 : Forces 13 101 10 [1,4,0,8,7,0,9,6,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step62019 : Forces 13 101 10 [1,4,0,8,7,0,0,6,9,2,0,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step114776 : Forces 13 101 11 [1,4,0,8,7,0,0,6,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step114777 : Forces 13 101 11 [1,4,10,8,7,0,0,6,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step359070 : Forces 13 101 14 [1,4,0,8,7,10,0,6,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359071 : Forces 13 101 14 [1,4,13,8,7,10,0,6,0,2,9,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step445271 : Forces 13 101 17 [1,4,0,8,7,10,13,6,0,2,9,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445272 : Forces 13 101 17 [1,4,16,8,7,10,13,6,0,2,9,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step445273 : Forces 13 101 17 [1,4,0,8,7,10,13,6,16,2,9,3] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step434318 : Forces 13 101 16 [1,4,0,8,7,10,13,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step445271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409095 : Forces 13 101 15 [1,4,0,8,7,10,13,6,0,2,9,3] [] Required := by
  refine advance 3 5 ?_ step434318
  decide +kernel

theorem step359072 : Forces 13 101 14 [1,4,0,8,7,10,13,6,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409095
  decide +kernel

theorem step359073 : Forces 13 101 14 [1,4,0,8,7,10,0,6,13,2,9,3] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step270535 : Forces 13 101 13 [1,4,0,8,7,10,0,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step359070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359072⟩, True.intro⟩, step359073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182789 : Forces 13 101 12 [1,4,0,8,7,10,0,6,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270535
  decide +kernel

theorem step114778 : Forces 13 101 11 [1,4,0,8,7,10,0,6,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182789
  decide +kernel

theorem step114779 : Forces 13 101 11 [1,4,0,8,7,0,10,6,0,2,9,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e44831441882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step114780 : Forces 13 101 11 [1,4,0,8,7,0,0,6,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62020 : Forces 13 101 10 [1,4,0,8,7,0,0,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step114776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114777⟩, True.intro⟩, True.intro⟩, step114778⟩, step114779⟩, True.intro⟩, step114780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29157 : Forces 13 101 9 [1,4,0,8,7,0,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step62015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62016⟩, True.intro⟩, True.intro⟩, step62017⟩, step62018⟩, True.intro⟩, step62019⟩, True.intro⟩, step62020⟩, True.intro⟩
  decide +kernel

theorem step62021 : Forces 13 101 10 [1,4,0,0,7,8,0,6,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step114781 : Forces 13 101 11 [1,4,9,0,7,8,0,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step114782 : Forces 13 101 11 [1,4,9,10,7,8,0,6,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step114783 : Forces 13 101 11 [1,4,9,0,7,8,10,6,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d454a4a068a41842082102),(3,p 0xc98b5152928162106)] ?_
  decide +kernel

theorem step114784 : Forces 13 101 11 [1,4,9,0,7,8,0,6,10,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x19316a18b48c5a0b94730939489041862083102),(104,p 0x19316a18b48c5a0b94730939478e41862083102),(48,p 0x19316a18b48c5a0b94730839478e41862083102),(19,p 0x19316a18b48c5a0b90730839478e41852082902),(200,p 0x19316a18b48c5a0b90730839468c41852082902),(200,p 0x19316a18b48c5a0a90730839468c41852082902),(19,p 0x19316a18b48b5a0a90730839468c41852082902),(19,p 0x19316a18b48b5a0890730739468a41852082902),(57,p 0x19316a18b48b5a0890730739458a41842082102),(38,p 0xc98b50c5a4890730739458a41842082102),(19,p 0x3262d444839858a41842082102),(915,p 0xc98b5111ce6122106)] ?_
  decide +kernel

theorem step114785 : Forces 13 101 11 [1,4,9,0,7,8,0,6,0,2,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step62022 : Forces 13 101 10 [1,4,9,0,7,8,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114782⟩, True.intro⟩, True.intro⟩, step114783⟩, True.intro⟩, step114784⟩, True.intro⟩, step114785⟩, True.intro⟩
  decide +kernel

theorem step114786 : Forces 13 101 11 [1,4,0,9,7,8,0,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114787 : Forces 13 101 11 [1,4,10,9,7,8,0,6,0,2,0,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step114788 : Forces 13 101 11 [1,4,0,9,7,8,10,6,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step114789 : Forces 13 101 11 [1,4,0,9,7,8,0,6,10,2,0,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step114790 : Forces 13 101 11 [1,4,0,9,7,8,0,6,0,2,10,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step62023 : Forces 13 101 10 [1,4,0,9,7,8,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114788⟩, True.intro⟩, step114789⟩, True.intro⟩, step114790⟩, True.intro⟩
  decide +kernel

theorem step62024 : Forces 13 101 10 [1,4,0,0,7,8,9,6,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step62025 : Forces 13 101 10 [1,4,0,0,7,8,0,6,9,2,0,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step114791 : Forces 13 101 11 [1,4,0,0,7,8,0,6,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step114792 : Forces 13 101 11 [1,4,10,0,7,8,0,6,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step359074 : Forces 13 101 14 [1,4,0,10,7,8,0,6,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359075 : Forces 13 101 14 [1,4,13,10,7,8,0,6,0,2,9,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step445274 : Forces 13 101 17 [1,4,0,10,7,8,13,6,0,2,9,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445275 : Forces 13 101 17 [1,4,16,10,7,8,13,6,0,2,9,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step445276 : Forces 13 101 17 [1,4,0,10,7,8,13,6,16,2,9,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step434319 : Forces 13 101 16 [1,4,0,10,7,8,13,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step445274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409096 : Forces 13 101 15 [1,4,0,10,7,8,13,6,0,2,9,3] [] Required := by
  refine advance 4 6 ?_ step434319
  decide +kernel

theorem step359076 : Forces 13 101 14 [1,4,0,10,7,8,13,6,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409096
  decide +kernel

theorem step359077 : Forces 13 101 14 [1,4,0,10,7,8,0,6,13,2,9,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step270536 : Forces 13 101 13 [1,4,0,10,7,8,0,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step359074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359076⟩, True.intro⟩, step359077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182790 : Forces 13 101 12 [1,4,0,10,7,8,0,6,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270536
  decide +kernel

theorem step114793 : Forces 13 101 11 [1,4,0,10,7,8,0,6,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182790
  decide +kernel

theorem step359078 : Forces 13 101 14 [1,4,0,0,7,8,10,6,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step359079 : Forces 13 101 14 [1,4,13,0,7,8,10,6,0,2,9,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step449444 : Forces 13 101 18 [1,4,0,13,7,8,10,6,0,2,9,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450901 : Forces 13 101 20 [1,4,17,13,7,8,10,6,0,2,9,3] [19] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450902 : Forces 13 101 20 [1,4,17,13,7,8,10,6,19,2,9,3] [] Required := by
  refine collision 2 4 8 11 30 ?_
  decide +kernel

theorem step450545 : Forces 13 101 19 [1,4,17,13,7,8,10,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step450901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449445 : Forces 13 101 18 [1,4,17,13,7,8,10,6,0,2,9,3] [] Required := by
  refine advance 5 7 ?_ step450545
  decide +kernel

theorem step449446 : Forces 13 101 18 [1,4,0,13,7,8,10,6,17,2,9,3] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step445277 : Forces 13 101 17 [1,4,0,13,7,8,10,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step449444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434320 : Forces 13 101 16 [1,4,0,13,7,8,10,6,0,2,9,3] [] Required := by
  refine advance 6 8 ?_ step445277
  decide +kernel

theorem step409097 : Forces 13 101 15 [1,4,0,13,7,8,10,6,0,2,9,3] [] Required := by
  refine advance 4 6 ?_ step434320
  decide +kernel

theorem step359080 : Forces 13 101 14 [1,4,0,13,7,8,10,6,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409097
  decide +kernel

theorem step359081 : Forces 13 101 14 [1,4,0,0,7,8,10,6,13,2,9,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step270537 : Forces 13 101 13 [1,4,0,0,7,8,10,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step359078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359079⟩, step359080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182791 : Forces 13 101 12 [1,4,0,0,7,8,10,6,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270537
  decide +kernel

theorem step114794 : Forces 13 101 11 [1,4,0,0,7,8,10,6,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182791
  decide +kernel

theorem step114795 : Forces 13 101 11 [1,4,0,0,7,8,0,6,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62026 : Forces 13 101 10 [1,4,0,0,7,8,0,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step114791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114792⟩, step114793⟩, True.intro⟩, True.intro⟩, step114794⟩, True.intro⟩, step114795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29158 : Forces 13 101 9 [1,4,0,0,7,8,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step62021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62022⟩, step62023⟩, True.intro⟩, True.intro⟩, step62024⟩, True.intro⟩, step62025⟩, True.intro⟩, step62026⟩, True.intro⟩
  decide +kernel

theorem step62027 : Forces 13 101 10 [1,4,0,0,7,0,8,6,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step62028 : Forces 13 101 10 [1,4,9,0,7,0,8,6,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step114796 : Forces 13 101 11 [1,4,0,9,7,0,8,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114797 : Forces 13 101 11 [1,4,10,9,7,0,8,6,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step114798 : Forces 13 101 11 [1,4,0,9,7,10,8,6,0,2,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e2c518828c2)] ?_
  decide +kernel

theorem step114799 : Forces 13 101 11 [1,4,0,9,7,0,8,6,10,2,0,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step182792 : Forces 13 101 12 [1,4,0,9,7,0,8,6,0,2,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step182793 : Forces 13 101 12 [1,4,11,9,7,0,8,6,0,2,10,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step449447 : Forces 13 101 18 [1,4,0,9,7,11,8,6,0,2,10,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449448 : Forces 13 101 18 [1,4,17,9,7,11,8,6,0,2,10,3] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step449449 : Forces 13 101 18 [1,4,0,9,7,11,8,6,17,2,10,3] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step445278 : Forces 13 101 17 [1,4,0,9,7,11,8,6,0,2,10,3] [] Required := by
  refine splitGap ?_ step449447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434321 : Forces 13 101 16 [1,4,0,9,7,11,8,6,0,2,10,3] [] Required := by
  refine advance 3 5 ?_ step445278
  decide +kernel

theorem step409098 : Forces 13 101 15 [1,4,0,9,7,11,8,6,0,2,10,3] [] Required := by
  refine advance 9 12 ?_ step434321
  decide +kernel

theorem step359082 : Forces 13 101 14 [1,4,0,9,7,11,8,6,0,2,10,3] [] Required := by
  refine advance 6 8 ?_ step409098
  decide +kernel

theorem step270538 : Forces 13 101 13 [1,4,0,9,7,11,8,6,0,2,10,3] [] Required := by
  refine advance 10 12 ?_ step359082
  decide +kernel

theorem step182794 : Forces 13 101 12 [1,4,0,9,7,11,8,6,0,2,10,3] [] Required := by
  refine advance 9 11 ?_ step270538
  decide +kernel

theorem step182795 : Forces 13 101 12 [1,4,0,9,7,0,8,6,11,2,10,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step114800 : Forces 13 101 11 [1,4,0,9,7,0,8,6,0,2,10,3] [] Required := by
  refine splitGap ?_ step182792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182793⟩, True.intro⟩, True.intro⟩, step182794⟩, True.intro⟩, True.intro⟩, step182795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62029 : Forces 13 101 10 [1,4,0,9,7,0,8,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114797⟩, True.intro⟩, True.intro⟩, step114798⟩, True.intro⟩, True.intro⟩, step114799⟩, True.intro⟩, step114800⟩, True.intro⟩
  decide +kernel

theorem step114801 : Forces 13 101 11 [1,4,0,0,7,9,8,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step114802 : Forces 13 101 11 [1,4,10,0,7,9,8,6,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step114803 : Forces 13 101 11 [1,4,0,10,7,9,8,6,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step114804 : Forces 13 101 11 [1,4,0,0,7,9,8,6,10,2,0,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step182796 : Forces 13 101 12 [1,4,0,0,7,9,8,6,0,2,10,3] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step182797 : Forces 13 101 12 [1,4,11,0,7,9,8,6,0,2,10,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450903 : Forces 13 101 20 [1,4,0,11,7,9,8,6,0,2,10,3] [19] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450904 : Forces 13 101 20 [1,4,19,11,7,9,8,6,0,2,10,3] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step450905 : Forces 13 101 20 [1,4,0,11,7,9,8,6,19,2,10,3] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step450546 : Forces 13 101 19 [1,4,0,11,7,9,8,6,0,2,10,3] [] Required := by
  refine splitGap ?_ step450903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449450 : Forces 13 101 18 [1,4,0,11,7,9,8,6,0,2,10,3] [] Required := by
  refine advance 3 5 ?_ step450546
  decide +kernel

theorem step445279 : Forces 13 101 17 [1,4,0,11,7,9,8,6,0,2,10,3] [] Required := by
  refine advance 5 7 ?_ step449450
  decide +kernel

theorem step434322 : Forces 13 101 16 [1,4,0,11,7,9,8,6,0,2,10,3] [] Required := by
  refine advance 4 6 ?_ step445279
  decide +kernel

theorem step409099 : Forces 13 101 15 [1,4,0,11,7,9,8,6,0,2,10,3] [] Required := by
  refine advance 9 12 ?_ step434322
  decide +kernel

theorem step359083 : Forces 13 101 14 [1,4,0,11,7,9,8,6,0,2,10,3] [] Required := by
  refine advance 6 8 ?_ step409099
  decide +kernel

theorem step270539 : Forces 13 101 13 [1,4,0,11,7,9,8,6,0,2,10,3] [] Required := by
  refine advance 10 12 ?_ step359083
  decide +kernel

theorem step182798 : Forces 13 101 12 [1,4,0,11,7,9,8,6,0,2,10,3] [] Required := by
  refine advance 9 11 ?_ step270539
  decide +kernel

theorem step182799 : Forces 13 101 12 [1,4,0,0,7,9,8,6,11,2,10,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step114805 : Forces 13 101 11 [1,4,0,0,7,9,8,6,0,2,10,3] [] Required := by
  refine splitGap ?_ step182796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182797⟩, step182798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62030 : Forces 13 101 10 [1,4,0,0,7,9,8,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114802⟩, step114803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114804⟩, True.intro⟩, step114805⟩, True.intro⟩
  decide +kernel

theorem step62031 : Forces 13 101 10 [1,4,0,0,7,0,8,6,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step62032 : Forces 13 101 10 [1,4,0,0,7,0,8,6,0,2,9,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step29159 : Forces 13 101 9 [1,4,0,0,7,0,8,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step62027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62028⟩, step62029⟩, True.intro⟩, step62030⟩, True.intro⟩, True.intro⟩, step62031⟩, True.intro⟩, step62032⟩, True.intro⟩
  decide +kernel

theorem step29160 : Forces 13 101 9 [1,4,0,0,7,0,0,6,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step62033 : Forces 13 101 10 [1,4,0,0,7,0,0,6,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step62034 : Forces 13 101 10 [1,4,9,0,7,0,0,6,0,2,8,3] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step270540 : Forces 13 101 13 [1,4,0,9,7,0,0,6,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step270541 : Forces 13 101 13 [1,4,12,9,7,0,0,6,0,2,8,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step409100 : Forces 13 101 15 [1,4,0,9,7,12,0,6,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step409101 : Forces 13 101 15 [1,4,14,9,7,12,0,6,0,2,8,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step434323 : Forces 13 101 16 [1,4,0,9,7,12,14,6,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434324 : Forces 13 101 16 [1,4,15,9,7,12,14,6,0,2,8,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step434325 : Forces 13 101 16 [1,4,0,9,7,12,14,6,15,2,8,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step409102 : Forces 13 101 15 [1,4,0,9,7,12,14,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step434323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409103 : Forces 13 101 15 [1,4,0,9,7,12,0,6,14,2,8,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step359084 : Forces 13 101 14 [1,4,0,9,7,12,0,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step409100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409102⟩, True.intro⟩, step409103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270542 : Forces 13 101 13 [1,4,0,9,7,12,0,6,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359084
  decide +kernel

theorem step270543 : Forces 13 101 13 [1,4,0,9,7,0,12,6,0,2,8,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e44831439882c518828c2),(1,p 0x631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step270544 : Forces 13 101 13 [1,4,0,9,7,0,0,6,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step182800 : Forces 13 101 12 [1,4,0,9,7,0,0,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step270540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270541⟩, True.intro⟩, True.intro⟩, step270542⟩, step270543⟩, True.intro⟩, step270544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114806 : Forces 13 101 11 [1,4,0,9,7,0,0,6,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182800
  decide +kernel

theorem step62035 : Forces 13 101 10 [1,4,0,9,7,0,0,6,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114806
  decide +kernel

theorem step270545 : Forces 13 101 13 [1,4,0,0,7,9,0,6,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step270546 : Forces 13 101 13 [1,4,12,0,7,9,0,6,0,2,8,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step409104 : Forces 13 101 15 [1,4,0,12,7,9,0,6,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step409105 : Forces 13 101 15 [1,4,14,12,7,9,0,6,0,2,8,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step434326 : Forces 13 101 16 [1,4,0,12,7,9,14,6,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434327 : Forces 13 101 16 [1,4,15,12,7,9,14,6,0,2,8,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step434328 : Forces 13 101 16 [1,4,0,12,7,9,14,6,15,2,8,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step409106 : Forces 13 101 15 [1,4,0,12,7,9,14,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step434326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409107 : Forces 13 101 15 [1,4,0,12,7,9,0,6,14,2,8,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step359085 : Forces 13 101 14 [1,4,0,12,7,9,0,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step409104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409106⟩, True.intro⟩, step409107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270547 : Forces 13 101 13 [1,4,0,12,7,9,0,6,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359085
  decide +kernel

theorem step409108 : Forces 13 101 15 [1,4,0,0,7,9,12,6,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step409109 : Forces 13 101 15 [1,4,14,0,7,9,12,6,0,2,8,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step409110 : Forces 13 101 15 [1,4,0,14,7,9,12,6,0,2,8,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step409111 : Forces 13 101 15 [1,4,0,0,7,9,12,6,14,2,8,3] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step359086 : Forces 13 101 14 [1,4,0,0,7,9,12,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step409108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409109⟩, step409110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270548 : Forces 13 101 13 [1,4,0,0,7,9,12,6,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359086
  decide +kernel

theorem step270549 : Forces 13 101 13 [1,4,0,0,7,9,0,6,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step182801 : Forces 13 101 12 [1,4,0,0,7,9,0,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step270545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270546⟩, step270547⟩, True.intro⟩, True.intro⟩, step270548⟩, True.intro⟩, step270549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114807 : Forces 13 101 11 [1,4,0,0,7,9,0,6,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182801
  decide +kernel

theorem step62036 : Forces 13 101 10 [1,4,0,0,7,9,0,6,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114807
  decide +kernel

theorem step270550 : Forces 13 101 13 [1,4,0,0,7,0,9,6,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step270551 : Forces 13 101 13 [1,4,12,0,7,0,9,6,0,2,8,3] [] Required := by
  refine priced 2 [(1,p 0x52523463142908)] ?_
  decide +kernel

theorem step409112 : Forces 13 101 15 [1,4,0,12,7,0,9,6,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step409113 : Forces 13 101 15 [1,4,14,12,7,0,9,6,0,2,8,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step445280 : Forces 13 101 17 [1,4,0,12,7,14,9,6,0,2,8,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445281 : Forces 13 101 17 [1,4,16,12,7,14,9,6,0,2,8,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step445282 : Forces 13 101 17 [1,4,0,12,7,14,9,6,16,2,8,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step434329 : Forces 13 101 16 [1,4,0,12,7,14,9,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step445280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409114 : Forces 13 101 15 [1,4,0,12,7,14,9,6,0,2,8,3] [] Required := by
  refine advance 6 8 ?_ step434329
  decide +kernel

theorem step409115 : Forces 13 101 15 [1,4,0,12,7,0,9,6,14,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step359087 : Forces 13 101 14 [1,4,0,12,7,0,9,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step409112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409113⟩, True.intro⟩, True.intro⟩, step409114⟩, True.intro⟩, True.intro⟩, step409115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270552 : Forces 13 101 13 [1,4,0,12,7,0,9,6,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359087
  decide +kernel

theorem step409116 : Forces 13 101 15 [1,4,0,0,7,12,9,6,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step409117 : Forces 13 101 15 [1,4,14,0,7,12,9,6,0,2,8,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step409118 : Forces 13 101 15 [1,4,0,14,7,12,9,6,0,2,8,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step409119 : Forces 13 101 15 [1,4,0,0,7,12,9,6,14,2,8,3] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step359088 : Forces 13 101 14 [1,4,0,0,7,12,9,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step409116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409117⟩, step409118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270553 : Forces 13 101 13 [1,4,0,0,7,12,9,6,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359088
  decide +kernel

theorem step270554 : Forces 13 101 13 [1,4,0,0,7,0,9,6,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step182802 : Forces 13 101 12 [1,4,0,0,7,0,9,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step270550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270551⟩, step270552⟩, True.intro⟩, step270553⟩, True.intro⟩, True.intro⟩, step270554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114808 : Forces 13 101 11 [1,4,0,0,7,0,9,6,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182802
  decide +kernel

theorem step62037 : Forces 13 101 10 [1,4,0,0,7,0,9,6,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114808
  decide +kernel

theorem step62038 : Forces 13 101 10 [1,4,0,0,7,0,0,6,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29161 : Forces 13 101 9 [1,4,0,0,7,0,0,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step62033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62034⟩, step62035⟩, True.intro⟩, step62036⟩, step62037⟩, True.intro⟩, step62038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13372 : Forces 13 101 8 [1,4,0,0,7,0,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step29155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29156⟩, step29157⟩, True.intro⟩, step29158⟩, step29159⟩, True.intro⟩, step29160⟩, True.intro⟩, step29161⟩, True.intro⟩
  decide +kernel

end Pure13L101
