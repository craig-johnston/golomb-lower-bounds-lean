import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31751 : Forces 13 101 9 [1,3,0,5,0,0,6,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step31752 : Forces 13 101 9 [1,3,8,5,0,0,6,7,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step31753 : Forces 13 101 9 [1,3,0,5,8,0,6,7,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step67287 : Forces 13 101 10 [1,3,0,5,0,8,6,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step67288 : Forces 13 101 10 [1,3,9,5,0,8,6,7,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step67289 : Forces 13 101 10 [1,3,0,5,9,8,6,7,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step123084 : Forces 13 101 11 [1,3,0,5,0,8,6,7,9,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step123085 : Forces 13 101 11 [1,3,10,5,0,8,6,7,9,0,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step123086 : Forces 13 101 11 [1,3,0,5,10,8,6,7,9,0,0,2] [] Required := by
  refine priced 10002 [(247,p 0x32c98a48c520628e34618830c2),(123,p 0x1964c524629034618830c2),(247,p 0x1964c524629034518828c2),(618,p 0xcb262922c318818c2)] ?_
  decide +kernel

theorem step123087 : Forces 13 101 11 [1,3,0,5,0,8,6,7,9,10,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step196671 : Forces 13 101 12 [1,3,0,5,0,8,6,7,9,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step196672 : Forces 13 101 12 [1,3,11,5,0,8,6,7,9,0,10,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step196673 : Forces 13 101 12 [1,3,0,5,11,8,6,7,9,0,10,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step196674 : Forces 13 101 12 [1,3,0,5,0,8,6,7,9,11,10,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step123088 : Forces 13 101 11 [1,3,0,5,0,8,6,7,9,0,10,2] [] Required := by
  refine splitGap ?_ step196671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196672⟩, True.intro⟩, step196673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67290 : Forces 13 101 10 [1,3,0,5,0,8,6,7,9,0,0,2] [] Required := by
  refine splitGap ?_ step123084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123085⟩, True.intro⟩, step123086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123087⟩, step123088⟩, True.intro⟩
  decide +kernel

theorem step123089 : Forces 13 101 11 [1,3,0,5,0,8,6,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step123090 : Forces 13 101 11 [1,3,10,5,0,8,6,7,0,9,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step123091 : Forces 13 101 11 [1,3,0,5,10,8,6,7,0,9,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b519312814938a4984a4a3c618830c2),(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step123092 : Forces 13 101 11 [1,3,0,5,0,8,6,7,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step123093 : Forces 13 101 11 [1,3,0,5,0,8,6,7,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step67291 : Forces 13 101 10 [1,3,0,5,0,8,6,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step123089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123090⟩, True.intro⟩, step123091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123092⟩, True.intro⟩, step123093⟩, True.intro⟩
  decide +kernel

theorem step123094 : Forces 13 101 11 [1,3,0,5,0,8,6,7,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step123095 : Forces 13 101 11 [1,3,10,5,0,8,6,7,0,0,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step123096 : Forces 13 101 11 [1,3,0,5,10,8,6,7,0,0,9,2] [] Required := by
  refine priced 25 [(1,p 0xcb2625031271493094944a483c718838c2),(1,p 0x32c94940a49c4a4c34518828c2),(4,p 0x5294)] ?_
  decide +kernel

theorem step286015 : Forces 13 101 13 [1,3,0,5,0,8,6,7,10,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286016 : Forces 13 101 13 [1,3,12,5,0,8,6,7,10,0,9,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step286017 : Forces 13 101 13 [1,3,0,5,12,8,6,7,10,0,9,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step286018 : Forces 13 101 13 [1,3,0,5,0,8,6,7,10,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step196675 : Forces 13 101 12 [1,3,0,5,0,8,6,7,10,0,9,2] [] Required := by
  refine splitGap ?_ step286015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286016⟩, True.intro⟩, step286017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123097 : Forces 13 101 11 [1,3,0,5,0,8,6,7,10,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196675
  decide +kernel

theorem step123098 : Forces 13 101 11 [1,3,0,5,0,8,6,7,0,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step67292 : Forces 13 101 10 [1,3,0,5,0,8,6,7,0,0,9,2] [] Required := by
  refine splitGap ?_ step123094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123095⟩, True.intro⟩, step123096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123097⟩, step123098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31754 : Forces 13 101 9 [1,3,0,5,0,8,6,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step67287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67288⟩, True.intro⟩, step67289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67290⟩, step67291⟩, step67292⟩, True.intro⟩
  decide +kernel

theorem step67293 : Forces 13 101 10 [1,3,0,5,0,0,6,7,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step67294 : Forces 13 101 10 [1,3,9,5,0,0,6,7,8,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step67295 : Forces 13 101 10 [1,3,0,5,9,0,6,7,8,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step67296 : Forces 13 101 10 [1,3,0,5,0,9,6,7,8,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step67297 : Forces 13 101 10 [1,3,0,5,0,0,6,7,8,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x19316a18b48c5a09a239482c518828c2),(666,p 0xc98b50c5a489e314824418820c2)] ?_
  decide +kernel

theorem step123099 : Forces 13 101 11 [1,3,0,5,0,0,6,7,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step123100 : Forces 13 101 11 [1,3,10,5,0,0,6,7,8,0,9,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step123101 : Forces 13 101 11 [1,3,0,5,10,0,6,7,8,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step286019 : Forces 13 101 13 [1,3,0,5,0,10,6,7,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286020 : Forces 13 101 13 [1,3,12,5,0,10,6,7,8,0,9,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step286021 : Forces 13 101 13 [1,3,0,5,12,10,6,7,8,0,9,2] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c44618830c2)] ?_
  decide +kernel

theorem step286022 : Forces 13 101 13 [1,3,0,5,0,10,6,7,8,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step196676 : Forces 13 101 12 [1,3,0,5,0,10,6,7,8,0,9,2] [] Required := by
  refine splitGap ?_ step286019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286020⟩, True.intro⟩, step286021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123102 : Forces 13 101 11 [1,3,0,5,0,10,6,7,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196676
  decide +kernel

theorem step123103 : Forces 13 101 11 [1,3,0,5,0,0,6,7,8,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step67298 : Forces 13 101 10 [1,3,0,5,0,0,6,7,8,0,9,2] [] Required := by
  refine splitGap ?_ step123099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123100⟩, True.intro⟩, step123101⟩, step123102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31755 : Forces 13 101 9 [1,3,0,5,0,0,6,7,8,0,0,2] [] Required := by
  refine splitGap ?_ step67293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67294⟩, True.intro⟩, step67295⟩, step67296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67297⟩, step67298⟩, True.intro⟩
  decide +kernel

theorem step67299 : Forces 13 101 10 [1,3,0,5,0,0,6,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step67300 : Forces 13 101 10 [1,3,9,5,0,0,6,7,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step123104 : Forces 13 101 11 [1,3,0,5,9,0,6,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123105 : Forces 13 101 11 [1,3,10,5,9,0,6,7,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step123106 : Forces 13 101 11 [1,3,0,5,9,10,6,7,0,8,0,2] [] Required := by
  refine priced 9996 [(345,p 0x64c5a8c98940a49c4a4c34518828c2),(345,p 0x64c5a8c94940a49c4a4c34518828c2),(344,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step123107 : Forces 13 101 11 [1,3,0,5,9,0,6,7,10,8,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step196677 : Forces 13 101 12 [1,3,0,5,9,0,6,7,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step196678 : Forces 13 101 12 [1,3,11,5,9,0,6,7,0,8,10,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step196679 : Forces 13 101 12 [1,3,0,5,9,11,6,7,0,8,10,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step196680 : Forces 13 101 12 [1,3,0,5,9,0,6,7,11,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step123108 : Forces 13 101 11 [1,3,0,5,9,0,6,7,0,8,10,2] [] Required := by
  refine splitGap ?_ step196677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196678⟩, True.intro⟩, True.intro⟩, step196679⟩, True.intro⟩, True.intro⟩, step196680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67301 : Forces 13 101 10 [1,3,0,5,9,0,6,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step123104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123105⟩, True.intro⟩, True.intro⟩, step123106⟩, True.intro⟩, True.intro⟩, step123107⟩, True.intro⟩, step123108⟩, True.intro⟩
  decide +kernel

theorem step123109 : Forces 13 101 11 [1,3,0,5,0,9,6,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step123110 : Forces 13 101 11 [1,3,10,5,0,9,6,7,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step123111 : Forces 13 101 11 [1,3,0,5,10,9,6,7,0,8,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step123112 : Forces 13 101 11 [1,3,0,5,0,9,6,7,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step196681 : Forces 13 101 12 [1,3,0,5,0,9,6,7,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step196682 : Forces 13 101 12 [1,3,11,5,0,9,6,7,0,8,10,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step196683 : Forces 13 101 12 [1,3,0,5,11,9,6,7,0,8,10,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step196684 : Forces 13 101 12 [1,3,0,5,0,9,6,7,11,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step123113 : Forces 13 101 11 [1,3,0,5,0,9,6,7,0,8,10,2] [] Required := by
  refine splitGap ?_ step196681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196682⟩, True.intro⟩, step196683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67302 : Forces 13 101 10 [1,3,0,5,0,9,6,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step123109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123110⟩, True.intro⟩, step123111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123112⟩, True.intro⟩, step123113⟩, True.intro⟩
  decide +kernel

theorem step67303 : Forces 13 101 10 [1,3,0,5,0,0,6,7,9,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x19316a18b48c5a09a239482c518828c2),(666,p 0xc98b50c5a489e314824418820c2)] ?_
  decide +kernel

theorem step123114 : Forces 13 101 11 [1,3,0,5,0,0,6,7,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step123115 : Forces 13 101 11 [1,3,10,5,0,0,6,7,0,8,9,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step286023 : Forces 13 101 13 [1,3,0,5,10,0,6,7,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step286024 : Forces 13 101 13 [1,3,12,5,10,0,6,7,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step413073 : Forces 13 101 15 [1,3,0,5,10,12,6,7,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413074 : Forces 13 101 15 [1,3,14,5,10,12,6,7,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413075 : Forces 13 101 15 [1,3,0,5,10,12,6,7,14,8,9,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step366885 : Forces 13 101 14 [1,3,0,5,10,12,6,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step413073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286025 : Forces 13 101 13 [1,3,0,5,10,12,6,7,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step366885
  decide +kernel

theorem step286026 : Forces 13 101 13 [1,3,0,5,10,0,6,7,12,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step196685 : Forces 13 101 12 [1,3,0,5,10,0,6,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step286023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286024⟩, True.intro⟩, True.intro⟩, step286025⟩, True.intro⟩, True.intro⟩, step286026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123116 : Forces 13 101 11 [1,3,0,5,10,0,6,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step196685
  decide +kernel

theorem step286027 : Forces 13 101 13 [1,3,0,5,0,10,6,7,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step286028 : Forces 13 101 13 [1,3,12,5,0,10,6,7,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step286029 : Forces 13 101 13 [1,3,0,5,12,10,6,7,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step286030 : Forces 13 101 13 [1,3,0,5,0,10,6,7,12,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step196686 : Forces 13 101 12 [1,3,0,5,0,10,6,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step286027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286028⟩, True.intro⟩, step286029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123117 : Forces 13 101 11 [1,3,0,5,0,10,6,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step196686
  decide +kernel

theorem step123118 : Forces 13 101 11 [1,3,0,5,0,0,6,7,10,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step67304 : Forces 13 101 10 [1,3,0,5,0,0,6,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step123114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123115⟩, True.intro⟩, step123116⟩, step123117⟩, True.intro⟩, True.intro⟩, step123118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31756 : Forces 13 101 9 [1,3,0,5,0,0,6,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step67299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67300⟩, True.intro⟩, step67301⟩, step67302⟩, True.intro⟩, True.intro⟩, step67303⟩, True.intro⟩, step67304⟩, True.intro⟩
  decide +kernel

theorem step67305 : Forces 13 101 10 [1,3,0,5,0,0,6,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step67306 : Forces 13 101 10 [1,3,9,5,0,0,6,7,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step196687 : Forces 13 101 12 [1,3,0,5,9,0,6,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step196688 : Forces 13 101 12 [1,3,11,5,9,0,6,7,0,0,8,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step286031 : Forces 13 101 13 [1,3,0,5,9,11,6,7,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step286032 : Forces 13 101 13 [1,3,12,5,9,11,6,7,0,0,8,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step286033 : Forces 13 101 13 [1,3,0,5,9,11,6,7,12,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step286034 : Forces 13 101 13 [1,3,0,5,9,11,6,7,0,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step196689 : Forces 13 101 12 [1,3,0,5,9,11,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step286031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286033⟩, step286034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286035 : Forces 13 101 13 [1,3,0,5,9,0,6,7,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286036 : Forces 13 101 13 [1,3,12,5,9,0,6,7,11,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x19314922398a),(1,p 0x19294922398a)] ?_
  decide +kernel

theorem step286037 : Forces 13 101 13 [1,3,0,5,9,12,6,7,11,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step286038 : Forces 13 101 13 [1,3,0,5,9,0,6,7,11,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step196690 : Forces 13 101 12 [1,3,0,5,9,0,6,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step286035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286036⟩, True.intro⟩, True.intro⟩, step286037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286039 : Forces 13 101 13 [1,3,0,5,9,0,6,7,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step286040 : Forces 13 101 13 [1,3,12,5,9,0,6,7,0,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286041 : Forces 13 101 13 [1,3,0,5,9,12,6,7,0,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step286042 : Forces 13 101 13 [1,3,0,5,9,0,6,7,12,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step196691 : Forces 13 101 12 [1,3,0,5,9,0,6,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step286039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286040⟩, True.intro⟩, True.intro⟩, step286041⟩, True.intro⟩, True.intro⟩, step286042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123119 : Forces 13 101 11 [1,3,0,5,9,0,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step196687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196688⟩, True.intro⟩, True.intro⟩, step196689⟩, True.intro⟩, True.intro⟩, step196690⟩, step196691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67307 : Forces 13 101 10 [1,3,0,5,9,0,6,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123119
  decide +kernel

theorem step196692 : Forces 13 101 12 [1,3,0,5,0,9,6,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step196693 : Forces 13 101 12 [1,3,11,5,0,9,6,7,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step286043 : Forces 13 101 13 [1,3,0,5,11,9,6,7,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step286044 : Forces 13 101 13 [1,3,12,5,11,9,6,7,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step286045 : Forces 13 101 13 [1,3,0,5,11,9,6,7,12,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step286046 : Forces 13 101 13 [1,3,0,5,11,9,6,7,0,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step196694 : Forces 13 101 12 [1,3,0,5,11,9,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step286043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286045⟩, step286046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286047 : Forces 13 101 13 [1,3,0,5,0,9,6,7,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286048 : Forces 13 101 13 [1,3,12,5,0,9,6,7,11,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step286049 : Forces 13 101 13 [1,3,0,5,12,9,6,7,11,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step286050 : Forces 13 101 13 [1,3,0,5,0,9,6,7,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step196695 : Forces 13 101 12 [1,3,0,5,0,9,6,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step286047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286048⟩, True.intro⟩, step286049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286051 : Forces 13 101 13 [1,3,0,5,0,9,6,7,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step286052 : Forces 13 101 13 [1,3,12,5,0,9,6,7,0,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286053 : Forces 13 101 13 [1,3,0,5,12,9,6,7,0,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step286054 : Forces 13 101 13 [1,3,0,5,0,9,6,7,12,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step196696 : Forces 13 101 12 [1,3,0,5,0,9,6,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step286051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286052⟩, True.intro⟩, step286053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123120 : Forces 13 101 11 [1,3,0,5,0,9,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step196692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196693⟩, True.intro⟩, step196694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196695⟩, step196696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67308 : Forces 13 101 10 [1,3,0,5,0,9,6,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123120
  decide +kernel

theorem step196697 : Forces 13 101 12 [1,3,0,5,0,0,6,7,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step196698 : Forces 13 101 12 [1,3,11,5,0,0,6,7,9,0,8,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step196699 : Forces 13 101 12 [1,3,0,5,11,0,6,7,9,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step286055 : Forces 13 101 13 [1,3,0,5,0,11,6,7,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286056 : Forces 13 101 13 [1,3,12,5,0,11,6,7,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step286057 : Forces 13 101 13 [1,3,0,5,12,11,6,7,9,0,8,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step286058 : Forces 13 101 13 [1,3,0,5,0,11,6,7,9,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step196700 : Forces 13 101 12 [1,3,0,5,0,11,6,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step286055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286056⟩, True.intro⟩, step286057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196701 : Forces 13 101 12 [1,3,0,5,0,0,6,7,9,11,8,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step123121 : Forces 13 101 11 [1,3,0,5,0,0,6,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step196697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196698⟩, True.intro⟩, step196699⟩, step196700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67309 : Forces 13 101 10 [1,3,0,5,0,0,6,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123121
  decide +kernel

theorem step196702 : Forces 13 101 12 [1,3,0,5,0,0,6,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step196703 : Forces 13 101 12 [1,3,11,5,0,0,6,7,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step286059 : Forces 13 101 13 [1,3,0,5,11,0,6,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step286060 : Forces 13 101 13 [1,3,12,5,11,0,6,7,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step413076 : Forces 13 101 15 [1,3,0,5,11,12,6,7,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413077 : Forces 13 101 15 [1,3,14,5,11,12,6,7,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413078 : Forces 13 101 15 [1,3,0,5,11,12,6,7,14,9,8,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step366886 : Forces 13 101 14 [1,3,0,5,11,12,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step413076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286061 : Forces 13 101 13 [1,3,0,5,11,12,6,7,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step366886
  decide +kernel

theorem step286062 : Forces 13 101 13 [1,3,0,5,11,0,6,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step196704 : Forces 13 101 12 [1,3,0,5,11,0,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step286059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286060⟩, True.intro⟩, True.intro⟩, step286061⟩, True.intro⟩, True.intro⟩, step286062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196705 : Forces 13 101 12 [1,3,0,5,0,11,6,7,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step196706 : Forces 13 101 12 [1,3,0,5,0,0,6,7,11,9,8,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step123122 : Forces 13 101 11 [1,3,0,5,0,0,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step196702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196703⟩, True.intro⟩, step196704⟩, step196705⟩, True.intro⟩, True.intro⟩, step196706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67310 : Forces 13 101 10 [1,3,0,5,0,0,6,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step123122
  decide +kernel

theorem step31757 : Forces 13 101 9 [1,3,0,5,0,0,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step67305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67306⟩, True.intro⟩, step67307⟩, step67308⟩, True.intro⟩, True.intro⟩, step67309⟩, step67310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14351 : Forces 13 101 8 [1,3,0,5,0,0,6,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step31751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31752⟩, True.intro⟩, step31753⟩, step31754⟩, True.intro⟩, True.intro⟩, step31755⟩, step31756⟩, step31757⟩, True.intro⟩
  decide +kernel

end Pure13L101
