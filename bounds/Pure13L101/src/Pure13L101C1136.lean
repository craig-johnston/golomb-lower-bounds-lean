import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35664 : Forces 13 101 9 [1,4,0,0,3,0,0,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step35665 : Forces 13 101 9 [1,4,8,0,3,0,0,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step135777 : Forces 13 101 11 [1,4,0,8,3,0,0,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step135778 : Forces 13 101 11 [1,4,10,8,3,0,0,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step135779 : Forces 13 101 11 [1,4,0,8,3,10,0,0,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step305063 : Forces 13 101 13 [1,4,0,8,3,0,10,0,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305064 : Forces 13 101 13 [1,4,12,8,3,0,10,0,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step305065 : Forces 13 101 13 [1,4,0,8,3,12,10,0,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step418837 : Forces 13 101 15 [1,4,0,8,3,0,10,12,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step418838 : Forces 13 101 15 [1,4,14,8,3,0,10,12,0,6,7,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step418839 : Forces 13 101 15 [1,4,0,8,3,14,10,12,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step446787 : Forces 13 101 17 [1,4,0,8,3,0,10,12,14,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step446788 : Forces 13 101 17 [1,4,16,8,3,0,10,12,14,6,7,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step446789 : Forces 13 101 17 [1,4,0,8,3,16,10,12,14,6,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step438728 : Forces 13 101 16 [1,4,0,8,3,0,10,12,14,6,7,2] [] Required := by
  refine splitGap ?_ step446787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446788⟩, True.intro⟩, True.intro⟩, step446789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418840 : Forces 13 101 15 [1,4,0,8,3,0,10,12,14,6,7,2] [] Required := by
  refine advance 9 12 ?_ step438728
  decide +kernel

theorem step378075 : Forces 13 101 14 [1,4,0,8,3,0,10,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step418837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418838⟩, True.intro⟩, True.intro⟩, step418839⟩, True.intro⟩, True.intro⟩, step418840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305066 : Forces 13 101 13 [1,4,0,8,3,0,10,12,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step378075
  decide +kernel

theorem step305067 : Forces 13 101 13 [1,4,0,8,3,0,10,0,12,6,7,2] [] Required := by
  refine priced 9999 [(769,p 0x2a4a0e3c731431882c518828c2),(3077,p 0x421034631418c6),(3077,p 0x4210)] ?_
  decide +kernel

theorem step212443 : Forces 13 101 12 [1,4,0,8,3,0,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step305063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305064⟩, True.intro⟩, True.intro⟩, step305065⟩, True.intro⟩, step305066⟩, step305067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135780 : Forces 13 101 11 [1,4,0,8,3,0,10,0,0,6,7,2] [] Required := by
  refine advance 3 5 ?_ step212443
  decide +kernel

theorem step305068 : Forces 13 101 13 [1,4,0,8,3,0,0,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step305069 : Forces 13 101 13 [1,4,12,8,3,0,0,10,0,6,7,2] [] Required := by
  refine priced 9999 [(588,p 0xc9894154483143988),(588,p 0xb9494114473143188),(589,p 0xa4a489e318a)] ?_
  decide +kernel

theorem step305070 : Forces 13 101 13 [1,4,0,8,3,12,0,10,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step418841 : Forces 13 101 15 [1,4,0,8,3,0,12,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step418842 : Forces 13 101 15 [1,4,14,8,3,0,12,10,0,6,7,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step418843 : Forces 13 101 15 [1,4,0,8,3,14,12,10,0,6,7,2] [] Required := by
  refine priced 9997 [(833,p 0x64c4a04a4e34518828c2),(1667,p 0x94a418c6)] ?_
  decide +kernel

theorem step418844 : Forces 13 101 15 [1,4,0,8,3,0,12,10,14,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step378076 : Forces 13 101 14 [1,4,0,8,3,0,12,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step418841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418842⟩, True.intro⟩, True.intro⟩, step418843⟩, True.intro⟩, True.intro⟩, step418844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305071 : Forces 13 101 13 [1,4,0,8,3,0,12,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step378076
  decide +kernel

theorem step305072 : Forces 13 101 13 [1,4,0,8,3,0,0,10,12,6,7,2] [] Required := by
  refine priced 11 [(1,p 0x1344731439882c518828c2),(2,p 0xf34631418c6)] ?_
  decide +kernel

theorem step212444 : Forces 13 101 12 [1,4,0,8,3,0,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step305068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305069⟩, True.intro⟩, True.intro⟩, step305070⟩, step305071⟩, True.intro⟩, step305072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135781 : Forces 13 101 11 [1,4,0,8,3,0,0,10,0,6,7,2] [] Required := by
  refine advance 3 5 ?_ step212444
  decide +kernel

theorem step135782 : Forces 13 101 11 [1,4,0,8,3,0,0,0,10,6,7,2] [] Required := by
  refine priced 10001 [(702,p 0x65544831439882c518828c2),(526,p 0x5513c731431882c418820c2),(877,p 0x2279a318a)] ?_
  decide +kernel

theorem step75825 : Forces 13 101 10 [1,4,0,8,3,0,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step135777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135778⟩, True.intro⟩, True.intro⟩, step135779⟩, step135780⟩, step135781⟩, step135782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35666 : Forces 13 101 9 [1,4,0,8,3,0,0,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step75825
  decide +kernel

theorem step135783 : Forces 13 101 11 [1,4,0,0,3,8,0,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step135784 : Forces 13 101 11 [1,4,10,0,3,8,0,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step135785 : Forces 13 101 11 [1,4,0,10,3,8,0,0,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step135786 : Forces 13 101 11 [1,4,0,0,3,8,10,0,0,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xa90840b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step305073 : Forces 13 101 13 [1,4,0,0,3,8,0,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step305074 : Forces 13 101 13 [1,4,12,0,3,8,0,10,0,6,7,2] [] Required := by
  refine priced 2 [(1,p 0x14948739c2908)] ?_
  decide +kernel

theorem step305075 : Forces 13 101 13 [1,4,0,12,3,8,0,10,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step418845 : Forces 13 101 15 [1,4,0,0,3,8,12,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step418846 : Forces 13 101 15 [1,4,14,0,3,8,12,10,0,6,7,2] [] Required := by
  refine priced 4 [(1,p 0x5494a02908),(1,p 0x94a42908)] ?_
  decide +kernel

theorem step418847 : Forces 13 101 15 [1,4,0,14,3,8,12,10,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step418848 : Forces 13 101 15 [1,4,0,0,3,8,12,10,14,6,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step378077 : Forces 13 101 14 [1,4,0,0,3,8,12,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step418845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418846⟩, step418847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305076 : Forces 13 101 13 [1,4,0,0,3,8,12,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step378077
  decide +kernel

theorem step305077 : Forces 13 101 13 [1,4,0,0,3,8,0,10,12,6,7,2] [] Required := by
  refine priced 10 [(2,p 0x111ce60e728d1c318818c2),(1,p 0xe738b1c318818c2),(1,p 0x1ce71618c6)] ?_
  decide +kernel

theorem step212445 : Forces 13 101 12 [1,4,0,0,3,8,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step305073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305074⟩, step305075⟩, True.intro⟩, True.intro⟩, step305076⟩, True.intro⟩, step305077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135787 : Forces 13 101 11 [1,4,0,0,3,8,0,10,0,6,7,2] [] Required := by
  refine advance 4 6 ?_ step212445
  decide +kernel

theorem step135788 : Forces 13 101 11 [1,4,0,0,3,8,0,0,10,6,7,2] [] Required := by
  refine priced 10000 [(2000,p 0x4d11ce60e728d1c318818c2),(1333,p 0x98e738b1c318818c2),(667,p 0x4c739c2908)] ?_
  decide +kernel

theorem step75826 : Forces 13 101 10 [1,4,0,0,3,8,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step135783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135784⟩, step135785⟩, True.intro⟩, True.intro⟩, step135786⟩, step135787⟩, step135788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35667 : Forces 13 101 9 [1,4,0,0,3,8,0,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step75826
  decide +kernel

theorem step135789 : Forces 13 101 11 [1,4,0,0,3,0,8,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step135790 : Forces 13 101 11 [1,4,10,0,3,0,8,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step135791 : Forces 13 101 11 [1,4,0,10,3,0,8,0,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step135792 : Forces 13 101 11 [1,4,0,0,3,10,8,0,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step212446 : Forces 13 101 12 [1,4,0,0,3,0,8,10,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step212447 : Forces 13 101 12 [1,4,11,0,3,0,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step305078 : Forces 13 101 13 [1,4,0,11,3,0,8,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step305079 : Forces 13 101 13 [1,4,12,11,3,0,8,10,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step305080 : Forces 13 101 13 [1,4,0,11,3,12,8,10,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step305081 : Forces 13 101 13 [1,4,0,11,3,0,8,10,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step212448 : Forces 13 101 12 [1,4,0,11,3,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step305078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305079⟩, True.intro⟩, True.intro⟩, step305080⟩, True.intro⟩, True.intro⟩, step305081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305082 : Forces 13 101 13 [1,4,0,0,3,11,8,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step305083 : Forces 13 101 13 [1,4,12,0,3,11,8,10,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step305084 : Forces 13 101 13 [1,4,0,12,3,11,8,10,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step305085 : Forces 13 101 13 [1,4,0,0,3,11,8,10,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step212449 : Forces 13 101 12 [1,4,0,0,3,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step305082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305083⟩, step305084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305086 : Forces 13 101 13 [1,4,0,0,3,0,8,10,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step305087 : Forces 13 101 13 [1,4,12,0,3,0,8,10,11,6,7,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step305088 : Forces 13 101 13 [1,4,0,12,3,0,8,10,11,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step305089 : Forces 13 101 13 [1,4,0,0,3,12,8,10,11,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step212450 : Forces 13 101 12 [1,4,0,0,3,0,8,10,11,6,7,2] [] Required := by
  refine splitGap ?_ step305086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305087⟩, step305088⟩, True.intro⟩, step305089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135793 : Forces 13 101 11 [1,4,0,0,3,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step212446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212447⟩, step212448⟩, True.intro⟩, step212449⟩, True.intro⟩, True.intro⟩, step212450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212451 : Forces 13 101 12 [1,4,0,0,3,0,8,0,10,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212452 : Forces 13 101 12 [1,4,11,0,3,0,8,0,10,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step305090 : Forces 13 101 13 [1,4,0,11,3,0,8,0,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305091 : Forces 13 101 13 [1,4,12,11,3,0,8,0,10,6,7,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step305092 : Forces 13 101 13 [1,4,0,11,3,12,8,0,10,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step305093 : Forces 13 101 13 [1,4,0,11,3,0,8,12,10,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step212453 : Forces 13 101 12 [1,4,0,11,3,0,8,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step305090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305091⟩, True.intro⟩, True.intro⟩, step305092⟩, True.intro⟩, step305093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212454 : Forces 13 101 12 [1,4,0,0,3,11,8,0,10,6,7,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step305094 : Forces 13 101 13 [1,4,0,0,3,0,8,11,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step305095 : Forces 13 101 13 [1,4,12,0,3,0,8,11,10,6,7,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step305096 : Forces 13 101 13 [1,4,0,12,3,0,8,11,10,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step305097 : Forces 13 101 13 [1,4,0,0,3,12,8,11,10,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step212455 : Forces 13 101 12 [1,4,0,0,3,0,8,11,10,6,7,2] [] Required := by
  refine splitGap ?_ step305094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305095⟩, step305096⟩, True.intro⟩, step305097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135794 : Forces 13 101 11 [1,4,0,0,3,0,8,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step212451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212452⟩, step212453⟩, True.intro⟩, step212454⟩, True.intro⟩, step212455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75827 : Forces 13 101 10 [1,4,0,0,3,0,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step135789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135790⟩, step135791⟩, True.intro⟩, step135792⟩, True.intro⟩, step135793⟩, step135794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35668 : Forces 13 101 9 [1,4,0,0,3,0,8,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step75827
  decide +kernel

theorem step135795 : Forces 13 101 11 [1,4,0,0,3,0,0,8,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step135796 : Forces 13 101 11 [1,4,10,0,3,0,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step135797 : Forces 13 101 11 [1,4,0,10,3,0,0,8,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step135798 : Forces 13 101 11 [1,4,0,0,3,10,0,8,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step212456 : Forces 13 101 12 [1,4,0,0,3,0,10,8,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step212457 : Forces 13 101 12 [1,4,11,0,3,0,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step305098 : Forces 13 101 13 [1,4,0,11,3,0,10,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step305099 : Forces 13 101 13 [1,4,12,11,3,0,10,8,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step305100 : Forces 13 101 13 [1,4,0,11,3,12,10,8,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step305101 : Forces 13 101 13 [1,4,0,11,3,0,10,8,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step212458 : Forces 13 101 12 [1,4,0,11,3,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step305098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305099⟩, True.intro⟩, True.intro⟩, step305100⟩, True.intro⟩, True.intro⟩, step305101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305102 : Forces 13 101 13 [1,4,0,0,3,11,10,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step305103 : Forces 13 101 13 [1,4,12,0,3,11,10,8,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step305104 : Forces 13 101 13 [1,4,0,12,3,11,10,8,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step305105 : Forces 13 101 13 [1,4,0,0,3,11,10,8,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step212459 : Forces 13 101 12 [1,4,0,0,3,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step305102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305103⟩, step305104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212460 : Forces 13 101 12 [1,4,0,0,3,0,10,8,11,6,7,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step135799 : Forces 13 101 11 [1,4,0,0,3,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step212456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212457⟩, step212458⟩, True.intro⟩, step212459⟩, True.intro⟩, True.intro⟩, step212460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135800 : Forces 13 101 11 [1,4,0,0,3,0,0,8,10,6,7,2] [] Required := by
  refine priced 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6)] ?_
  decide +kernel

theorem step75828 : Forces 13 101 10 [1,4,0,0,3,0,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step135795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135796⟩, step135797⟩, True.intro⟩, step135798⟩, step135799⟩, True.intro⟩, step135800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35669 : Forces 13 101 9 [1,4,0,0,3,0,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step75828
  decide +kernel

theorem step35670 : Forces 13 101 9 [1,4,0,0,3,0,0,0,8,6,7,2] [] Required := by
  refine priced 10001 [(2308,p 0x9a278c628b1c318818c2),(769,p 0x99e68c628b1c318818c2),(769,p 0x113cd18c51618c6),(769,p 0x44739c2908),(770,p 0x739c2108)] ?_
  decide +kernel

theorem step15879 : Forces 13 101 8 [1,4,0,0,3,0,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step35664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35665⟩, step35666⟩, True.intro⟩, step35667⟩, step35668⟩, step35669⟩, step35670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15880 : Forces 13 101 8 [1,4,0,0,3,0,0,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step75829 : Forces 13 101 10 [1,4,7,0,3,0,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831478a41852082902),(1,p 0x6594d344731468841842082102),(1,p 0x6534d13c63142908)] ?_
  decide +kernel

theorem step75830 : Forces 13 101 10 [1,4,7,9,3,0,0,0,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75831 : Forces 13 101 10 [1,4,7,0,3,9,0,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step135801 : Forces 13 101 11 [1,4,7,0,3,0,9,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step135802 : Forces 13 101 11 [1,4,7,10,3,0,9,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step135803 : Forces 13 101 11 [1,4,7,0,3,10,9,0,0,0,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x174d12107162106),(3334,p 0xaa64210)] ?_
  decide +kernel

theorem step378078 : Forces 13 101 14 [1,4,7,0,3,0,9,10,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step378079 : Forces 13 101 14 [1,4,7,13,3,0,9,10,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step378080 : Forces 13 101 14 [1,4,7,0,3,13,9,10,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step418849 : Forces 13 101 15 [1,4,7,0,3,0,9,10,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step418850 : Forces 13 101 15 [1,4,7,14,3,0,9,10,13,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19314922398a),(1,p 0x19294922398a)] ?_
  decide +kernel

theorem step418851 : Forces 13 101 15 [1,4,7,0,3,14,9,10,13,0,6,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step438729 : Forces 13 101 16 [1,4,7,0,3,0,9,10,13,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438730 : Forces 13 101 16 [1,4,7,15,3,0,9,10,13,14,6,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step438731 : Forces 13 101 16 [1,4,7,0,3,15,9,10,13,14,6,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step418852 : Forces 13 101 15 [1,4,7,0,3,0,9,10,13,14,6,2] [] Required := by
  refine splitGap ?_ step438729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438730⟩, True.intro⟩, step438731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378081 : Forces 13 101 14 [1,4,7,0,3,0,9,10,13,0,6,2] [] Required := by
  refine splitGap ?_ step418849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418850⟩, True.intro⟩, step418851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378082 : Forces 13 101 14 [1,4,7,0,3,0,9,10,0,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step305106 : Forces 13 101 13 [1,4,7,0,3,0,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step378078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378079⟩, True.intro⟩, step378080⟩, True.intro⟩, True.intro⟩, step378081⟩, step378082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212461 : Forces 13 101 12 [1,4,7,0,3,0,9,10,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step305106
  decide +kernel

theorem step135804 : Forces 13 101 11 [1,4,7,0,3,0,9,10,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step212461
  decide +kernel

theorem step135805 : Forces 13 101 11 [1,4,7,0,3,0,9,0,10,0,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x193149264a0e3c731468a41852082902),(3333,p 0x14a508420318c),(1112,p 0x8420318c),(1111,p 0x4210)] ?_
  decide +kernel

theorem step135806 : Forces 13 101 11 [1,4,7,0,3,0,9,0,0,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x2642103463142908),(1,p 0x264210)] ?_
  decide +kernel

theorem step75832 : Forces 13 101 10 [1,4,7,0,3,0,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step135801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135802⟩, True.intro⟩, step135803⟩, True.intro⟩, step135804⟩, step135805⟩, step135806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135807 : Forces 13 101 11 [1,4,7,0,3,0,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step135808 : Forces 13 101 11 [1,4,7,10,3,0,0,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step135809 : Forces 13 101 11 [1,4,7,0,3,10,0,9,0,0,6,2] [] Required := by
  refine priced 9999 [(769,p 0x1964a4a0990730839468c41852082902),(2308,p 0xb92948739c2108),(2308,p 0x94a439ce)] ?_
  decide +kernel

theorem step378083 : Forces 13 101 14 [1,4,7,0,3,0,10,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step378084 : Forces 13 101 14 [1,4,7,13,3,0,10,9,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step378085 : Forces 13 101 14 [1,4,7,0,3,13,10,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step418853 : Forces 13 101 15 [1,4,7,0,3,0,10,9,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step418854 : Forces 13 101 15 [1,4,7,14,3,0,10,9,13,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19314922398a),(1,p 0x19294922398a)] ?_
  decide +kernel

theorem step438732 : Forces 13 101 16 [1,4,7,0,3,14,10,9,13,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438733 : Forces 13 101 16 [1,4,7,15,3,14,10,9,13,0,6,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step438734 : Forces 13 101 16 [1,4,7,0,3,14,10,9,13,15,6,2] [] Required := by
  refine collision 4 8 8 12 36 ?_
  decide +kernel

theorem step418855 : Forces 13 101 15 [1,4,7,0,3,14,10,9,13,0,6,2] [] Required := by
  refine splitGap ?_ step438732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418856 : Forces 13 101 15 [1,4,7,0,3,0,10,9,13,14,6,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step378086 : Forces 13 101 14 [1,4,7,0,3,0,10,9,13,0,6,2] [] Required := by
  refine splitGap ?_ step418853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418854⟩, True.intro⟩, step418855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378087 : Forces 13 101 14 [1,4,7,0,3,0,10,9,0,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step305107 : Forces 13 101 13 [1,4,7,0,3,0,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step378083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378084⟩, True.intro⟩, step378085⟩, True.intro⟩, True.intro⟩, step378086⟩, step378087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212462 : Forces 13 101 12 [1,4,7,0,3,0,10,9,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step305107
  decide +kernel

theorem step135810 : Forces 13 101 11 [1,4,7,0,3,0,10,9,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step212462
  decide +kernel

theorem step378088 : Forces 13 101 14 [1,4,7,0,3,0,0,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step378089 : Forces 13 101 14 [1,4,7,13,3,0,0,9,10,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step378090 : Forces 13 101 14 [1,4,7,0,3,13,0,9,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step418857 : Forces 13 101 15 [1,4,7,0,3,0,13,9,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step418858 : Forces 13 101 15 [1,4,7,14,3,0,13,9,10,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904473143188)] ?_
  decide +kernel

theorem step438735 : Forces 13 101 16 [1,4,7,0,3,14,13,9,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438736 : Forces 13 101 16 [1,4,7,15,3,14,13,9,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step446790 : Forces 13 101 17 [1,4,7,0,3,14,13,9,10,15,6,2] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step446791 : Forces 13 101 17 [1,4,7,16,3,14,13,9,10,15,6,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step438737 : Forces 13 101 16 [1,4,7,0,3,14,13,9,10,15,6,2] [] Required := by
  refine splitGap ?_ step446790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418859 : Forces 13 101 15 [1,4,7,0,3,14,13,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step438735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418860 : Forces 13 101 15 [1,4,7,0,3,0,13,9,10,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step378091 : Forces 13 101 14 [1,4,7,0,3,0,13,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step418857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418858⟩, True.intro⟩, step418859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378092 : Forces 13 101 14 [1,4,7,0,3,0,0,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step305108 : Forces 13 101 13 [1,4,7,0,3,0,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step378088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378089⟩, True.intro⟩, step378090⟩, step378091⟩, True.intro⟩, True.intro⟩, step378092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212463 : Forces 13 101 12 [1,4,7,0,3,0,0,9,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step305108
  decide +kernel

theorem step135811 : Forces 13 101 11 [1,4,7,0,3,0,0,9,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step212463
  decide +kernel

theorem step135812 : Forces 13 101 11 [1,4,7,0,3,0,0,9,0,10,6,2] [] Required := by
  refine priced 9999 [(769,p 0xc9494113c731468a41852082902),(3077,p 0x12948f3463142108),(2308,p 0x94a439ce)] ?_
  decide +kernel

theorem step75833 : Forces 13 101 10 [1,4,7,0,3,0,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step135807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135808⟩, True.intro⟩, step135809⟩, step135810⟩, True.intro⟩, step135811⟩, step135812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75834 : Forces 13 101 10 [1,4,7,0,3,0,0,0,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32629255344731468a41852082902),(2,p 0xa52889e318c),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step75835 : Forces 13 101 10 [1,4,7,0,3,0,0,0,0,9,6,2] [] Required := by
  refine priced 2 [(1,p 0x1544f3463142908),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step35671 : Forces 13 101 9 [1,4,7,0,3,0,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step75829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75830⟩, True.intro⟩, step75831⟩, step75832⟩, step75833⟩, step75834⟩, step75835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15881 : Forces 13 101 8 [1,4,7,0,3,0,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step35671
  decide +kernel

end Pure13L101
