import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25453 : Forces 13 101 9 [1,5,0,2,0,0,0,0,0,4,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step25454 : Forces 13 101 9 [1,5,8,2,0,0,0,0,0,4,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step25455 : Forces 13 101 9 [1,5,0,2,8,0,0,0,0,4,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step56316 : Forces 13 101 10 [1,5,0,2,0,8,0,0,0,4,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56317 : Forces 13 101 10 [1,5,9,2,0,8,0,0,0,4,7,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step56318 : Forces 13 101 10 [1,5,0,2,9,8,0,0,0,4,7,3] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step56319 : Forces 13 101 10 [1,5,0,2,0,8,9,0,0,4,7,3] [] Required := by
  refine priced 10002 [(1667,p 0xcaa420e21061e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step262762 : Forces 13 101 13 [1,5,0,2,0,8,0,9,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262763 : Forces 13 101 13 [1,5,12,2,0,8,0,9,0,4,7,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step262764 : Forces 13 101 13 [1,5,0,2,12,8,0,9,0,4,7,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step353252 : Forces 13 101 14 [1,5,0,2,0,8,12,9,0,4,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353253 : Forces 13 101 14 [1,5,13,2,0,8,12,9,0,4,7,3] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step353254 : Forces 13 101 14 [1,5,0,2,13,8,12,9,0,4,7,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step353255 : Forces 13 101 14 [1,5,0,2,0,8,12,9,13,4,7,3] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step262765 : Forces 13 101 13 [1,5,0,2,0,8,12,9,0,4,7,3] [] Required := by
  refine splitGap ?_ step353252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353253⟩, True.intro⟩, step353254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262766 : Forces 13 101 13 [1,5,0,2,0,8,0,9,12,4,7,3] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step174702 : Forces 13 101 12 [1,5,0,2,0,8,0,9,0,4,7,3] [] Required := by
  refine splitGap ?_ step262762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262763⟩, True.intro⟩, step262764⟩, True.intro⟩, step262765⟩, True.intro⟩, step262766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108269 : Forces 13 101 11 [1,5,0,2,0,8,0,9,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step174702
  decide +kernel

theorem step56320 : Forces 13 101 10 [1,5,0,2,0,8,0,9,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step108269
  decide +kernel

theorem step56321 : Forces 13 101 10 [1,5,0,2,0,8,0,0,9,4,7,3] [] Required := by
  refine priced 7 [(1,p 0x5d320e61e39482c418820c2)] ?_
  decide +kernel

theorem step25456 : Forces 13 101 9 [1,5,0,2,0,8,0,0,0,4,7,3] [] Required := by
  refine splitGap ?_ step56316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56317⟩, True.intro⟩, step56318⟩, True.intro⟩, step56319⟩, step56320⟩, step56321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56322 : Forces 13 101 10 [1,5,0,2,0,0,8,0,0,4,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step56323 : Forces 13 101 10 [1,5,9,2,0,0,8,0,0,4,7,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step56324 : Forces 13 101 10 [1,5,0,2,9,0,8,0,0,4,7,3] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step262767 : Forces 13 101 13 [1,5,0,2,0,9,8,0,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step262768 : Forces 13 101 13 [1,5,12,2,0,9,8,0,0,4,7,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step262769 : Forces 13 101 13 [1,5,0,2,12,9,8,0,0,4,7,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step353256 : Forces 13 101 14 [1,5,0,2,0,9,8,12,0,4,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353257 : Forces 13 101 14 [1,5,13,2,0,9,8,12,0,4,7,3] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step444781 : Forces 13 101 17 [1,5,0,2,13,9,8,12,0,4,7,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444782 : Forces 13 101 17 [1,5,16,2,13,9,8,12,0,4,7,3] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step444783 : Forces 13 101 17 [1,5,0,2,13,9,8,12,16,4,7,3] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step433035 : Forces 13 101 16 [1,5,0,2,13,9,8,12,0,4,7,3] [] Required := by
  refine splitGap ?_ step444781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405968 : Forces 13 101 15 [1,5,0,2,13,9,8,12,0,4,7,3] [] Required := by
  refine advance 3 5 ?_ step433035
  decide +kernel

theorem step353258 : Forces 13 101 14 [1,5,0,2,13,9,8,12,0,4,7,3] [] Required := by
  refine advance 9 12 ?_ step405968
  decide +kernel

theorem step353259 : Forces 13 101 14 [1,5,0,2,0,9,8,12,13,4,7,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step262770 : Forces 13 101 13 [1,5,0,2,0,9,8,12,0,4,7,3] [] Required := by
  refine splitGap ?_ step353256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353257⟩, True.intro⟩, step353258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262771 : Forces 13 101 13 [1,5,0,2,0,9,8,0,12,4,7,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step174703 : Forces 13 101 12 [1,5,0,2,0,9,8,0,0,4,7,3] [] Required := by
  refine splitGap ?_ step262767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262768⟩, True.intro⟩, step262769⟩, True.intro⟩, True.intro⟩, step262770⟩, step262771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108270 : Forces 13 101 11 [1,5,0,2,0,9,8,0,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step174703
  decide +kernel

theorem step56325 : Forces 13 101 10 [1,5,0,2,0,9,8,0,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step108270
  decide +kernel

theorem step262772 : Forces 13 101 13 [1,5,0,2,0,0,8,9,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step262773 : Forces 13 101 13 [1,5,12,2,0,0,8,9,0,4,7,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step262774 : Forces 13 101 13 [1,5,0,2,12,0,8,9,0,4,7,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step353260 : Forces 13 101 14 [1,5,0,2,0,12,8,9,0,4,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353261 : Forces 13 101 14 [1,5,13,2,0,12,8,9,0,4,7,3] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step444784 : Forces 13 101 17 [1,5,0,2,13,12,8,9,0,4,7,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444785 : Forces 13 101 17 [1,5,16,2,13,12,8,9,0,4,7,3] [] Required := by
  refine priced 10000 [(5000,p 0x5252)] ?_
  decide +kernel

theorem step444786 : Forces 13 101 17 [1,5,0,2,13,12,8,9,16,4,7,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step433036 : Forces 13 101 16 [1,5,0,2,13,12,8,9,0,4,7,3] [] Required := by
  refine splitGap ?_ step444784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405969 : Forces 13 101 15 [1,5,0,2,13,12,8,9,0,4,7,3] [] Required := by
  refine advance 3 5 ?_ step433036
  decide +kernel

theorem step353262 : Forces 13 101 14 [1,5,0,2,13,12,8,9,0,4,7,3] [] Required := by
  refine advance 9 12 ?_ step405969
  decide +kernel

theorem step353263 : Forces 13 101 14 [1,5,0,2,0,12,8,9,13,4,7,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step262775 : Forces 13 101 13 [1,5,0,2,0,12,8,9,0,4,7,3] [] Required := by
  refine splitGap ?_ step353260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353261⟩, True.intro⟩, step353262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262776 : Forces 13 101 13 [1,5,0,2,0,0,8,9,12,4,7,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step174704 : Forces 13 101 12 [1,5,0,2,0,0,8,9,0,4,7,3] [] Required := by
  refine splitGap ?_ step262772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262773⟩, True.intro⟩, step262774⟩, step262775⟩, True.intro⟩, True.intro⟩, step262776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108271 : Forces 13 101 11 [1,5,0,2,0,0,8,9,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step174704
  decide +kernel

theorem step56326 : Forces 13 101 10 [1,5,0,2,0,0,8,9,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step108271
  decide +kernel

theorem step56327 : Forces 13 101 10 [1,5,0,2,0,0,8,0,9,4,7,3] [] Required := by
  refine priced 80 [(2,p 0x64b41c99e39482c518828c2),(1,p 0x64a41c99e39482c418820c2),(7,p 0x54941c89e39482c418820c2),(1,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step25457 : Forces 13 101 9 [1,5,0,2,0,0,8,0,0,4,7,3] [] Required := by
  refine splitGap ?_ step56322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56323⟩, True.intro⟩, step56324⟩, step56325⟩, True.intro⟩, step56326⟩, step56327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56328 : Forces 13 101 10 [1,5,0,2,0,0,0,8,0,4,7,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step56329 : Forces 13 101 10 [1,5,9,2,0,0,0,8,0,4,7,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step56330 : Forces 13 101 10 [1,5,0,2,9,0,0,8,0,4,7,3] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step262777 : Forces 13 101 13 [1,5,0,2,0,9,0,8,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262778 : Forces 13 101 13 [1,5,12,2,0,9,0,8,0,4,7,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step262779 : Forces 13 101 13 [1,5,0,2,12,9,0,8,0,4,7,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step353264 : Forces 13 101 14 [1,5,0,2,0,9,12,8,0,4,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353265 : Forces 13 101 14 [1,5,13,2,0,9,12,8,0,4,7,3] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step444787 : Forces 13 101 17 [1,5,0,2,13,9,12,8,0,4,7,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444788 : Forces 13 101 17 [1,5,16,2,13,9,12,8,0,4,7,3] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step444789 : Forces 13 101 17 [1,5,0,2,13,9,12,8,16,4,7,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step433037 : Forces 13 101 16 [1,5,0,2,13,9,12,8,0,4,7,3] [] Required := by
  refine splitGap ?_ step444787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405970 : Forces 13 101 15 [1,5,0,2,13,9,12,8,0,4,7,3] [] Required := by
  refine advance 3 5 ?_ step433037
  decide +kernel

theorem step353266 : Forces 13 101 14 [1,5,0,2,13,9,12,8,0,4,7,3] [] Required := by
  refine advance 9 12 ?_ step405970
  decide +kernel

theorem step353267 : Forces 13 101 14 [1,5,0,2,0,9,12,8,13,4,7,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step262780 : Forces 13 101 13 [1,5,0,2,0,9,12,8,0,4,7,3] [] Required := by
  refine splitGap ?_ step353264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353265⟩, True.intro⟩, step353266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262781 : Forces 13 101 13 [1,5,0,2,0,9,0,8,12,4,7,3] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step174705 : Forces 13 101 12 [1,5,0,2,0,9,0,8,0,4,7,3] [] Required := by
  refine splitGap ?_ step262777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262778⟩, True.intro⟩, step262779⟩, True.intro⟩, step262780⟩, True.intro⟩, step262781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108272 : Forces 13 101 11 [1,5,0,2,0,9,0,8,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step174705
  decide +kernel

theorem step56331 : Forces 13 101 10 [1,5,0,2,0,9,0,8,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step108272
  decide +kernel

theorem step262782 : Forces 13 101 13 [1,5,0,2,0,0,9,8,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step262783 : Forces 13 101 13 [1,5,12,2,0,0,9,8,0,4,7,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step262784 : Forces 13 101 13 [1,5,0,2,12,0,9,8,0,4,7,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step353268 : Forces 13 101 14 [1,5,0,2,0,12,9,8,0,4,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353269 : Forces 13 101 14 [1,5,13,2,0,12,9,8,0,4,7,3] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step444790 : Forces 13 101 17 [1,5,0,2,13,12,9,8,0,4,7,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444791 : Forces 13 101 17 [1,5,16,2,13,12,9,8,0,4,7,3] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step444792 : Forces 13 101 17 [1,5,0,2,13,12,9,8,16,4,7,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step433038 : Forces 13 101 16 [1,5,0,2,13,12,9,8,0,4,7,3] [] Required := by
  refine splitGap ?_ step444790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405971 : Forces 13 101 15 [1,5,0,2,13,12,9,8,0,4,7,3] [] Required := by
  refine advance 3 5 ?_ step433038
  decide +kernel

theorem step353270 : Forces 13 101 14 [1,5,0,2,13,12,9,8,0,4,7,3] [] Required := by
  refine advance 9 12 ?_ step405971
  decide +kernel

theorem step353271 : Forces 13 101 14 [1,5,0,2,0,12,9,8,13,4,7,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step262785 : Forces 13 101 13 [1,5,0,2,0,12,9,8,0,4,7,3] [] Required := by
  refine splitGap ?_ step353268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353269⟩, True.intro⟩, step353270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262786 : Forces 13 101 13 [1,5,0,2,0,0,9,8,12,4,7,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step174706 : Forces 13 101 12 [1,5,0,2,0,0,9,8,0,4,7,3] [] Required := by
  refine splitGap ?_ step262782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262783⟩, True.intro⟩, step262784⟩, step262785⟩, True.intro⟩, True.intro⟩, step262786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108273 : Forces 13 101 11 [1,5,0,2,0,0,9,8,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step174706
  decide +kernel

theorem step56332 : Forces 13 101 10 [1,5,0,2,0,0,9,8,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step108273
  decide +kernel

theorem step56333 : Forces 13 101 10 [1,5,0,2,0,0,0,8,9,4,7,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step25458 : Forces 13 101 9 [1,5,0,2,0,0,0,8,0,4,7,3] [] Required := by
  refine splitGap ?_ step56328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56329⟩, True.intro⟩, step56330⟩, step56331⟩, step56332⟩, True.intro⟩, step56333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25459 : Forces 13 101 9 [1,5,0,2,0,0,0,0,8,4,7,3] [] Required := by
  refine priced 7 [(1,p 0xba689e39482c418820c2)] ?_
  decide +kernel

theorem step11540 : Forces 13 101 8 [1,5,0,2,0,0,0,0,0,4,7,3] [] Required := by
  refine splitGap ?_ step25453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25454⟩, True.intro⟩, step25455⟩, step25456⟩, step25457⟩, step25458⟩, step25459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1705 : Forces 13 101 6 [1,0,5,2,0,0,0,0,0,4,0,3] [] Required := by
  refine priced 10001 [(96,p 0x19316a32caa8a2414818a3162882),(192,p 0x19316a32caa8a2414814a3162882),(97,p 0x19316a32caa89e394814a3162882),(673,p 0x19316a32aa689e394814a3122082),(288,p 0xc98b51755144d18a4122082),(481,p 0x325ad444f18c60a1082)] ?_
  decide +kernel

theorem step1706 : Forces 13 101 6 [1,0,0,2,5,0,0,0,0,4,0,3] [] Required := by
  refine priced 10001 [(96,p 0x19316a32caa89062883106962882),(192,p 0x19316a32caa89062883105962882),(97,p 0x19316a32caa88e62873105962882),(673,p 0x19316a32aa688e62873105922082),(288,p 0x19316a2eaa288c62863104922082),(481,p 0x325ad444f18c60a1082)] ?_
  decide +kernel

theorem step4742 : Forces 13 101 7 [1,0,0,2,0,5,0,0,0,4,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc4472905962882),(1,p 0x19316a329a641cc3c62904922082),(1,p 0x19316a269a239cc34529038e1882)] ?_
  decide +kernel

theorem step4743 : Forces 13 101 7 [1,6,0,2,0,5,0,0,0,4,0,3] [] Required := by
  refine priced 4999 [(96,p 0xc98b51965528e622414834518828c2),(481,p 0xc98b51955120e61e394824418820c2),(192,p 0xc98b51755120e61e314824418820c2),(385,p 0xb5ac4210)] ?_
  decide +kernel

theorem step4744 : Forces 13 101 7 [1,0,6,2,0,5,0,0,0,4,0,3] [] Required := by
  refine priced 10003 [(198,p 0xc98b5196592ce622414820a31a3082),(39,p 0xc98b51965724e61e39481ca3162882),(237,p 0xc98b5195d520e61e314818a3162882),(40,p 0xc98b5195d320e61e314818a3122082),(277,p 0xc98b5194d320e61e314814a3122082),(39,p 0xc98b5194d320e61a314814a3122082),(296,p 0xc98b5154d120e61a294814a3122082),(317,p 0x64c5a8aa6890730d14a4122082)] ?_
  decide +kernel

theorem step4745 : Forces 13 101 7 [1,0,0,2,6,5,0,0,0,4,0,3] [] Required := by
  refine priced 10001 [(364,p 0xc98b51965324e610728839079a3082),(181,p 0xc98b51965324e61072873905962882),(364,p 0xc98b51955320e61072873905962882),(182,p 0xc98b5174511ce60e728739048a1082),(364,p 0x3262d45d11ce70a1082),(181,p 0x3262d45511ce70a1082)] ?_
  decide +kernel

theorem step4746 : Forces 13 101 7 [1,0,0,2,0,5,6,0,0,4,0,3] [] Required := by
  refine priced 10001 [(164,p 0xc98b51964c41c5a0c44829079a3082),(656,p 0xc98b51954941c420c3c72904922082),(328,p 0xc98b5194c941c420c3c72904922082),(327,p 0xc98b5154c841c420c3c62904922082),(246,p 0xc96b51121070a1082)] ?_
  decide +kernel

theorem step4747 : Forces 13 101 7 [1,0,0,2,0,5,0,6,0,4,0,3] [] Required := by
  refine priced 16 [(1,p 0xc98b51931282a49cc4482906962882),(1,p 0xc98b51729282241cc3462904922082),(1,p 0x325ad41ce70a1082)] ?_
  decide +kernel

theorem step4748 : Forces 13 101 7 [1,0,0,2,0,5,0,0,6,4,0,3] [] Required := by
  refine priced 5001 [(204,p 0xc98b50c5a4caa49cc3c72906962882),(31,p 0xc98b50c5a4caa49cc3c72905922082),(204,p 0xc98b50c5a4ba641cc3c72905922082),(94,p 0xc98b50c5a4aa641cc3c62904922082),(94,p 0xc98b50c5a49a641cc3c62904922082),(94,p 0xc98b50c5a499e39cc34629048a1082)] ?_
  decide +kernel

theorem step11541 : Forces 13 101 8 [1,0,0,2,0,5,0,0,0,4,6,3] [7] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step11542 : Forces 13 101 8 [1,7,0,2,0,5,0,0,0,4,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step11543 : Forces 13 101 8 [1,0,7,2,0,5,0,0,0,4,6,3] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step11544 : Forces 13 101 8 [1,0,0,2,7,5,0,0,0,4,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11545 : Forces 13 101 8 [1,0,0,2,0,5,7,0,0,4,6,3] [] Required := by
  refine priced 9999 [(1296,p 0x1954941c420c3c72904922082),(185,p 0x1544841c420c3c72904922082),(556,p 0x1344841c420c2c529048a1082)] ?_
  decide +kernel

theorem step25460 : Forces 13 101 9 [1,0,0,2,0,5,0,7,0,4,6,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step25461 : Forces 13 101 9 [1,8,0,2,0,5,0,7,0,4,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step25462 : Forces 13 101 9 [1,0,8,2,0,5,0,7,0,4,6,3] [] Required := by
  refine collision 2 4 9 11 10 ?_
  decide +kernel

theorem step25463 : Forces 13 101 9 [1,0,0,2,8,5,0,7,0,4,6,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step25464 : Forces 13 101 9 [1,0,0,2,0,5,8,7,0,4,6,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step25465 : Forces 13 101 9 [1,0,0,2,0,5,0,7,8,4,6,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step11546 : Forces 13 101 8 [1,0,0,2,0,5,0,7,0,4,6,3] [] Required := by
  refine splitGap ?_ step25460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25461⟩, step25462⟩, True.intro⟩, step25463⟩, True.intro⟩, step25464⟩, True.intro⟩, step25465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11547 : Forces 13 101 8 [1,0,0,2,0,5,0,0,7,4,6,3] [] Required := by
  refine priced 10001 [(172,p 0xcaa49cc4482906922082),(518,p 0xca641cc3c72906922082),(689,p 0x9a641cc3c62904922082),(173,p 0x99e39cc34629048a1082)] ?_
  decide +kernel

theorem step4749 : Forces 13 101 7 [1,0,0,2,0,5,0,0,0,4,6,3] [] Required := by
  refine splitGap ?_ step11541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11542⟩, step11543⟩, True.intro⟩, step11544⟩, True.intro⟩, step11545⟩, step11546⟩, step11547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1707 : Forces 13 101 6 [1,0,0,2,0,5,0,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step4742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4743⟩, step4744⟩, True.intro⟩, step4745⟩, True.intro⟩, step4746⟩, step4747⟩, step4748⟩, True.intro⟩, step4749⟩, True.intro⟩
  decide +kernel

theorem step4750 : Forces 13 101 7 [1,0,0,2,0,0,5,0,0,4,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c9283934472905962882),(1,p 0x19316a3299283913c62904922082),(1,p 0x19316a26990838f34529038e1882)] ?_
  decide +kernel

theorem step25466 : Forces 13 101 9 [1,6,0,2,0,0,5,0,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step25467 : Forces 13 101 9 [1,6,8,2,0,0,5,0,0,4,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step25468 : Forces 13 101 9 [1,6,0,2,8,0,5,0,0,4,0,3] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8cae520e4c831439882c518828c2),(555,p 0x64c5a8caa520e44831439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step25469 : Forces 13 101 9 [1,6,0,2,0,8,5,0,0,4,0,3] [] Required := by
  refine priced 10003 [(1429,p 0x64c5a8caa4a0e21061e39482c418820c2),(1428,p 0xb5ac4210)] ?_
  decide +kernel

theorem step56334 : Forces 13 101 10 [1,6,0,2,0,0,5,8,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step56335 : Forces 13 101 10 [1,6,9,2,0,0,5,8,0,4,0,3] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step56336 : Forces 13 101 10 [1,6,0,2,9,0,5,8,0,4,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step56337 : Forces 13 101 10 [1,6,0,2,0,9,5,8,0,4,0,3] [] Required := by
  refine priced 10003 [(714,p 0x19316a32525029271e39482c418820c2),(715,p 0x19316a2e525025271e39482c418820c2)] ?_
  decide +kernel

theorem step56338 : Forces 13 101 10 [1,6,0,2,0,0,5,8,9,4,0,3] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step56339 : Forces 13 101 10 [1,6,0,2,0,0,5,8,0,4,9,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step25470 : Forces 13 101 9 [1,6,0,2,0,0,5,8,0,4,0,3] [] Required := by
  refine splitGap ?_ step56334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56335⟩, True.intro⟩, step56336⟩, step56337⟩, True.intro⟩, True.intro⟩, step56338⟩, True.intro⟩, step56339⟩, True.intro⟩
  decide +kernel

theorem step25471 : Forces 13 101 9 [1,6,0,2,0,0,5,0,8,4,0,3] [] Required := by
  refine priced 9998 [(270,p 0x64c5a862d25ca41c89e39482c518828c2),(811,p 0x64c5a862d25ca41c89e39482c418820c2),(270,p 0x64c5a862d254941c79e39482c418820c2)] ?_
  decide +kernel

theorem step56340 : Forces 13 101 10 [1,6,0,2,0,0,5,0,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step56341 : Forces 13 101 10 [1,6,9,2,0,0,5,0,0,4,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step56342 : Forces 13 101 10 [1,6,0,2,9,0,5,0,0,4,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step108274 : Forces 13 101 11 [1,6,0,2,0,9,5,0,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step108275 : Forces 13 101 11 [1,6,10,2,0,9,5,0,0,4,8,3] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step108276 : Forces 13 101 11 [1,6,0,2,10,9,5,0,0,4,8,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step108277 : Forces 13 101 11 [1,6,0,2,0,9,5,10,0,4,8,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step108278 : Forces 13 101 11 [1,6,0,2,0,9,5,0,10,4,8,3] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step56343 : Forces 13 101 10 [1,6,0,2,0,9,5,0,0,4,8,3] [] Required := by
  refine splitGap ?_ step108274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108275⟩, True.intro⟩, step108276⟩, True.intro⟩, True.intro⟩, step108277⟩, step108278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108279 : Forces 13 101 11 [1,6,0,2,0,0,5,9,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step108280 : Forces 13 101 11 [1,6,10,2,0,0,5,9,0,4,8,3] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step108281 : Forces 13 101 11 [1,6,0,2,10,0,5,9,0,4,8,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step108282 : Forces 13 101 11 [1,6,0,2,0,10,5,9,0,4,8,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step108283 : Forces 13 101 11 [1,6,0,2,0,0,5,9,10,4,8,3] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step56344 : Forces 13 101 10 [1,6,0,2,0,0,5,9,0,4,8,3] [] Required := by
  refine splitGap ?_ step108279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108280⟩, True.intro⟩, step108281⟩, step108282⟩, True.intro⟩, True.intro⟩, step108283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56345 : Forces 13 101 10 [1,6,0,2,0,0,5,0,9,4,8,3] [] Required := by
  refine priced 80 [(2,p 0x64b41c99e39482c518828c2),(1,p 0x64a41c99e39482c418820c2),(7,p 0x54941c89e39482c418820c2),(1,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step25472 : Forces 13 101 9 [1,6,0,2,0,0,5,0,0,4,8,3] [] Required := by
  refine splitGap ?_ step56340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56341⟩, True.intro⟩, step56342⟩, step56343⟩, True.intro⟩, step56344⟩, step56345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11548 : Forces 13 101 8 [1,6,0,2,0,0,5,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step25466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25467⟩, True.intro⟩, step25468⟩, step25469⟩, True.intro⟩, step25470⟩, step25471⟩, True.intro⟩, step25472⟩, True.intro⟩
  decide +kernel

theorem step4751 : Forces 13 101 7 [1,6,0,2,0,0,5,0,0,4,0,3] [] Required := by
  refine advance 0 2 ?_ step11548
  decide +kernel

theorem step4752 : Forces 13 101 7 [1,0,6,2,0,0,5,0,0,4,0,3] [] Required := by
  refine priced 10004 [(198,p 0xc98b51964c41cba2414820a31a3082),(39,p 0xc98b51964b41c99e39481ca3162882),(237,p 0xc98b5195ca41c89e314818a3162882),(40,p 0xc98b5195c941c89e314818a3122082),(277,p 0xc98b5194c941c89e314814a3122082),(39,p 0xc98b5194c941c89a314814a3122082),(296,p 0xc98b5154c841c89a294814a3122082),(317,p 0x64c5a8aa6420e44d14a4122082)] ?_
  decide +kernel

theorem step4753 : Forces 13 101 7 [1,0,0,2,6,0,5,0,0,4,0,3] [] Required := by
  refine priced 10003 [(526,p 0xc98b51964b41c89062883106962882),(527,p 0xc98b51954a41c88e62873105962882),(701,p 0x325ad418c60a1082)] ?_
  decide +kernel

theorem step4754 : Forces 13 101 7 [1,0,0,2,0,6,5,0,0,4,0,3] [] Required := by
  refine priced 10001 [(164,p 0xc98b51964c41c5a0c44829079a3082),(656,p 0xc98b51954941c420c3c72904922082),(328,p 0xc98b5194c941c420c3c72904922082),(327,p 0xc98b5154c841c420c3c62904922082),(246,p 0xc96b51121070a1082)] ?_
  decide +kernel

theorem step4755 : Forces 13 101 7 [1,0,0,2,0,0,5,6,0,4,0,3] [] Required := by
  refine priced 9998 [(286,p 0xc98b51931281893954482906962882),(412,p 0xc98b51931281693934482906962882),(159,p 0xc98b51529281293913452904922082),(95,p 0x19316a1294913452904922082),(159,p 0x19316a1294912c52904922082),(270,p 0xc98b50f2c529048a1082),(698,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4756 : Forces 13 101 7 [1,0,0,2,0,0,5,0,6,4,0,3] [] Required := by
  refine priced 10003 [(1429,p 0xc98b50c5a4a9483913c72905922082),(714,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4757 : Forces 13 101 7 [1,0,0,2,0,0,5,0,0,4,6,3] [] Required := by
  refine priced 10000 [(556,p 0x32b9483913c72905922082),(555,p 0x32a9283913c72905922082),(1111,p 0x26890838f2c529048a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step1708 : Forces 13 101 6 [1,0,0,2,0,0,5,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step4750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4751⟩, step4752⟩, True.intro⟩, step4753⟩, step4754⟩, True.intro⟩, step4755⟩, step4756⟩, True.intro⟩, step4757⟩, True.intro⟩
  decide +kernel

theorem step4758 : Forces 13 101 7 [1,0,0,2,0,0,0,5,0,4,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d34472905962882),(1,p 0x19316a324a504d13c62904922082),(1,p 0x19316a264a5044f34529038e1882)] ?_
  decide +kernel

theorem step25473 : Forces 13 101 9 [1,6,0,2,0,0,0,5,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step25474 : Forces 13 101 9 [1,6,8,2,0,0,0,5,0,4,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c98941755320a41051862883142),(104,p 0x64c5a8c9894175531ca40e51862883142),(48,p 0x64c5a8c9894175511ca40e51862883142),(19,p 0x64c5a8c9894174511ca40e51852882942),(200,p 0x64c5a8c98941745118a40c51852882942),(200,p 0x64c5a8c98941545118a40c51852882942),(19,p 0x64c5a8c96941545118a40c51852882942),(19,p 0x64c5a8c96941144f18a40a51852882942),(57,p 0x19316a325a504513c52902946),(38,p 0x19316a3252504513c52902946),(19,p 0x19316a2a52504513452902946),(915,p 0xc98b50a4a489e314a)] ?_
  decide +kernel

theorem step25475 : Forces 13 101 9 [1,6,0,2,8,0,0,5,0,4,0,3] [] Required := by
  refine priced 10002 [(256,p 0x64c5a8c9894154c8314418834618830c2),(513,p 0x64c5a8c98941544831441882c518828c2),(257,p 0x64c5a8c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step25476 : Forces 13 101 9 [1,6,0,2,0,8,0,5,0,4,0,3] [] Required := by
  refine priced 10000 [(208,p 0x64c5a8c98941928e622414834518828c2),(417,p 0x64c5a8c98941524e622414834518828c2),(625,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step25477 : Forces 13 101 9 [1,6,0,2,0,0,8,5,0,4,0,3] [] Required := by
  refine priced 10002 [(135,p 0x64c5a8c98940c49caa2414834518828c2),(541,p 0x64c5a8c98940a49c9a2414834518828c2),(270,p 0x3262d454a4a089a314824418820c2),(270,p 0x3262d454a4a089a294824418820c2)] ?_
  decide +kernel

theorem step25478 : Forces 13 101 9 [1,6,0,2,0,0,0,5,8,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step56346 : Forces 13 101 10 [1,6,0,2,0,0,0,5,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step56347 : Forces 13 101 10 [1,6,9,2,0,0,0,5,0,4,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step56348 : Forces 13 101 10 [1,6,0,2,9,0,0,5,0,4,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step108284 : Forces 13 101 11 [1,6,0,2,0,9,0,5,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108285 : Forces 13 101 11 [1,6,10,2,0,9,0,5,0,4,8,3] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step108286 : Forces 13 101 11 [1,6,0,2,10,9,0,5,0,4,8,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step108287 : Forces 13 101 11 [1,6,0,2,0,9,10,5,0,4,8,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step108288 : Forces 13 101 11 [1,6,0,2,0,9,0,5,10,4,8,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step56349 : Forces 13 101 10 [1,6,0,2,0,9,0,5,0,4,8,3] [] Required := by
  refine splitGap ?_ step108284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108285⟩, True.intro⟩, step108286⟩, True.intro⟩, step108287⟩, True.intro⟩, step108288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108289 : Forces 13 101 11 [1,6,0,2,0,0,9,5,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step108290 : Forces 13 101 11 [1,6,10,2,0,0,9,5,0,4,8,3] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step108291 : Forces 13 101 11 [1,6,0,2,10,0,9,5,0,4,8,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step353272 : Forces 13 101 14 [1,6,0,2,0,10,9,5,0,4,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353273 : Forces 13 101 14 [1,6,13,2,0,10,9,5,0,4,8,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353274 : Forces 13 101 14 [1,6,0,2,13,10,9,5,0,4,8,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353275 : Forces 13 101 14 [1,6,0,2,0,10,9,5,13,4,8,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step262787 : Forces 13 101 13 [1,6,0,2,0,10,9,5,0,4,8,3] [] Required := by
  refine splitGap ?_ step353272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353273⟩, True.intro⟩, step353274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174707 : Forces 13 101 12 [1,6,0,2,0,10,9,5,0,4,8,3] [] Required := by
  refine advance 9 11 ?_ step262787
  decide +kernel

theorem step108292 : Forces 13 101 11 [1,6,0,2,0,10,9,5,0,4,8,3] [] Required := by
  refine advance 10 12 ?_ step174707
  decide +kernel

theorem step108293 : Forces 13 101 11 [1,6,0,2,0,0,9,5,10,4,8,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step56350 : Forces 13 101 10 [1,6,0,2,0,0,9,5,0,4,8,3] [] Required := by
  refine splitGap ?_ step108289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108290⟩, True.intro⟩, step108291⟩, step108292⟩, True.intro⟩, True.intro⟩, step108293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56351 : Forces 13 101 10 [1,6,0,2,0,0,0,5,9,4,8,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step25479 : Forces 13 101 9 [1,6,0,2,0,0,0,5,0,4,8,3] [] Required := by
  refine splitGap ?_ step56346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56347⟩, True.intro⟩, step56348⟩, step56349⟩, step56350⟩, True.intro⟩, step56351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11549 : Forces 13 101 8 [1,6,0,2,0,0,0,5,0,4,0,3] [] Required := by
  refine splitGap ?_ step25473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25474⟩, True.intro⟩, step25475⟩, step25476⟩, step25477⟩, True.intro⟩, step25478⟩, True.intro⟩, step25479⟩, True.intro⟩
  decide +kernel

theorem step4759 : Forces 13 101 7 [1,6,0,2,0,0,0,5,0,4,0,3] [] Required := by
  refine advance 0 2 ?_ step11549
  decide +kernel

theorem step4760 : Forces 13 101 7 [1,0,6,2,0,0,0,5,0,4,0,3] [] Required := by
  refine priced 10004 [(198,p 0xc98b519312832ba2414820a31a3082),(39,p 0xc98b51931282e99e39481ca3162882),(237,p 0xc98b5192d282a89e314818a3162882),(40,p 0xc98b5192d282689e314818a3122082),(277,p 0xc98b51925282689e314814a3122082),(39,p 0xc98b51925282689a314814a3122082),(296,p 0xc98b51525282289a294814a3122082),(317,p 0x64c5a8a92941144d14a4122082)] ?_
  decide +kernel

theorem step4761 : Forces 13 101 7 [1,0,0,2,6,0,0,5,0,4,0,3] [] Required := by
  refine priced 10003 [(526,p 0xc98b51931282a99062883106962882),(527,p 0xc98b5192d282689062873105962882)] ?_
  decide +kernel

theorem step4762 : Forces 13 101 7 [1,0,0,2,0,6,0,5,0,4,0,3] [] Required := by
  refine priced 16 [(1,p 0xc98b51931282a49cc4482906962882),(1,p 0xc98b51729282241cc3462904922082),(1,p 0x325ad41ce70a1082)] ?_
  decide +kernel

theorem step4763 : Forces 13 101 7 [1,0,0,2,0,0,6,5,0,4,0,3] [] Required := by
  refine priced 9998 [(286,p 0xc98b51931281893954482906962882),(412,p 0xc98b51931281693934482906962882),(159,p 0xc98b51529281293913452904922082),(95,p 0x19316a1294913452904922082),(159,p 0x19316a1294912c52904922082),(270,p 0xc98b50f2c529048a1082),(698,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4764 : Forces 13 101 7 [1,0,0,2,0,0,0,5,6,4,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d34472905962882),(1,p 0x64c5a862d24d13c62904922082),(1,p 0x3262d444f34529038e1882)] ?_
  decide +kernel

theorem step11550 : Forces 13 101 8 [1,0,0,2,0,0,0,5,0,4,6,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step174708 : Forces 13 101 12 [1,7,0,2,0,0,0,5,0,4,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step174709 : Forces 13 101 12 [1,7,11,2,0,0,0,5,0,4,6,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step174710 : Forces 13 101 12 [1,7,0,2,11,0,0,5,0,4,6,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step174711 : Forces 13 101 12 [1,7,0,2,0,11,0,5,0,4,6,3] [] Required := by
  refine priced 10003 [(1429,p 0xc96941120e61a31482c418820c2),(2857,p 0x739c294a)] ?_
  decide +kernel

theorem step262788 : Forces 13 101 13 [1,7,0,2,0,0,11,5,0,4,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step262789 : Forces 13 101 13 [1,7,12,2,0,0,11,5,0,4,6,3] [] Required := by
  refine priced 20 [(1,p 0x1931281493913462902946),(5,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step262790 : Forces 13 101 13 [1,7,0,2,12,0,11,5,0,4,6,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step405972 : Forces 13 101 15 [1,7,0,2,0,12,11,5,0,4,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step405973 : Forces 13 101 15 [1,7,14,2,0,12,11,5,0,4,6,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step405974 : Forces 13 101 15 [1,7,0,2,14,12,11,5,0,4,6,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step405975 : Forces 13 101 15 [1,7,0,2,0,12,11,5,14,4,6,3] [] Required := by
  refine collision 5 7 7 10 23 ?_
  decide +kernel

theorem step353276 : Forces 13 101 14 [1,7,0,2,0,12,11,5,0,4,6,3] [] Required := by
  refine splitGap ?_ step405972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405973⟩, True.intro⟩, step405974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262791 : Forces 13 101 13 [1,7,0,2,0,12,11,5,0,4,6,3] [] Required := by
  refine advance 9 12 ?_ step353276
  decide +kernel

theorem step262792 : Forces 13 101 13 [1,7,0,2,0,0,11,5,12,4,6,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step174712 : Forces 13 101 12 [1,7,0,2,0,0,11,5,0,4,6,3] [] Required := by
  refine splitGap ?_ step262788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262789⟩, True.intro⟩, step262790⟩, step262791⟩, True.intro⟩, True.intro⟩, step262792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174713 : Forces 13 101 12 [1,7,0,2,0,0,0,5,11,4,6,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step108294 : Forces 13 101 11 [1,7,0,2,0,0,0,5,0,4,6,3] [] Required := by
  refine splitGap ?_ step174708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174709⟩, True.intro⟩, step174710⟩, step174711⟩, step174712⟩, True.intro⟩, step174713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56352 : Forces 13 101 10 [1,7,0,2,0,0,0,5,0,4,6,3] [] Required := by
  refine advance 9 11 ?_ step108294
  decide +kernel

theorem step25480 : Forces 13 101 9 [1,7,0,2,0,0,0,5,0,4,6,3] [] Required := by
  refine advance 10 12 ?_ step56352
  decide +kernel

theorem step11551 : Forces 13 101 8 [1,7,0,2,0,0,0,5,0,4,6,3] [] Required := by
  refine advance 0 2 ?_ step25480
  decide +kernel

theorem step11552 : Forces 13 101 8 [1,0,7,2,0,0,0,5,0,4,6,3] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step11553 : Forces 13 101 8 [1,0,0,2,7,0,0,5,0,4,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11554 : Forces 13 101 8 [1,0,0,2,0,7,0,5,0,4,6,3] [] Required := by
  refine priced 16 [(1,p 0x1931282a49cc4482906962882),(1,p 0x1729282241cc3462904922082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step11555 : Forces 13 101 8 [1,0,0,2,0,0,7,5,0,4,6,3] [] Required := by
  refine priced 9998 [(476,p 0x1931281693934482906962882),(476,p 0x192d281493913462904922082),(1191,p 0xf2c529048a1082)] ?_
  decide +kernel

theorem step11556 : Forces 13 101 8 [1,0,0,2,0,0,0,5,7,4,6,3] [] Required := by
  refine priced 18 [(1,p 0x4d34472905962882),(1,p 0x4d13c62904922082),(1,p 0x44f34529038e1882)] ?_
  decide +kernel

theorem step4765 : Forces 13 101 7 [1,0,0,2,0,0,0,5,0,4,6,3] [] Required := by
  refine splitGap ?_ step11550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11551⟩, step11552⟩, True.intro⟩, step11553⟩, step11554⟩, step11555⟩, True.intro⟩, step11556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1709 : Forces 13 101 6 [1,0,0,2,0,0,0,5,0,4,0,3] [] Required := by
  refine splitGap ?_ step4758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4759⟩, step4760⟩, True.intro⟩, step4761⟩, step4762⟩, step4763⟩, True.intro⟩, step4764⟩, True.intro⟩, step4765⟩, True.intro⟩
  decide +kernel

theorem step1710 : Forces 13 101 6 [1,0,0,2,0,0,0,0,5,4,0,3] [] Required := by
  refine priced 10001 [(96,p 0x19316a18b4995514482906962882),(192,p 0x19316a18b4995514482905962882),(97,p 0x19316a18b4995513c72905962882),(673,p 0x19316a18b4954d13c72905922082),(288,p 0x19316a16b4954513462904922082),(481,p 0x325ad444f18c60a1082)] ?_
  decide +kernel

end Pure13L101
