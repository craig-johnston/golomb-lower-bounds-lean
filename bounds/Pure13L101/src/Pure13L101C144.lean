import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24034 : Forces 13 101 9 [1,2,0,7,0,0,0,5,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step24035 : Forces 13 101 9 [1,2,8,7,0,0,0,5,0,6,0,4] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c98941755320a41051862883142),(104,p 0x64c5a8c9894175531ca40e51862883142),(48,p 0x64c5a8c9894175511ca40e51862883142),(19,p 0x64c5a8c9894174511ca40e51852882942),(200,p 0x64c5a8c98941745118a40c51852882942),(200,p 0x64c5a8c98941545118a40c51852882942),(19,p 0x64c5a8c96941545118a40c51852882942),(19,p 0x64c5a8c96941144f18a40a51852882942),(57,p 0x19316a325a504513c52902946),(38,p 0x19316a3252504513c52902946),(19,p 0x19316a2a52504513452902946),(915,p 0xc98b50a4a489e314a)] ?_
  decide +kernel

theorem step24036 : Forces 13 101 9 [1,2,0,7,8,0,0,5,0,6,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c9894154c8314418834618830c2),(334,p 0x64c5a8c98941544831439882c518828c2),(333,p 0x64c5a8c96941544831439882c518828c2),(333,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step53778 : Forces 13 101 10 [1,2,0,7,0,8,0,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step53779 : Forces 13 101 10 [1,2,9,7,0,8,0,5,0,6,0,4] [] Required := by
  refine priced 9999 [(526,p 0x3262d464c4a0a9473111ca40c51862883142),(527,p 0x64c5a8a94941320e61a2948),(526,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step53780 : Forces 13 101 10 [1,2,0,7,9,8,0,5,0,6,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step104758 : Forces 13 101 11 [1,2,0,7,0,8,9,5,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step104759 : Forces 13 101 11 [1,2,10,7,0,8,9,5,0,6,0,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step104760 : Forces 13 101 11 [1,2,0,7,10,8,9,5,0,6,0,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step104761 : Forces 13 101 11 [1,2,0,7,0,8,9,5,10,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step104762 : Forces 13 101 11 [1,2,0,7,0,8,9,5,0,6,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step53781 : Forces 13 101 10 [1,2,0,7,0,8,9,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step104758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104759⟩, True.intro⟩, step104760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104761⟩, True.intro⟩, step104762⟩, True.intro⟩
  decide +kernel

theorem step53782 : Forces 13 101 10 [1,2,0,7,0,8,0,5,9,6,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step104763 : Forces 13 101 11 [1,2,0,7,0,8,0,5,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104764 : Forces 13 101 11 [1,2,10,7,0,8,0,5,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104765 : Forces 13 101 11 [1,2,0,7,10,8,0,5,0,6,9,4] [] Required := by
  refine priced 33 [(2,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step104766 : Forces 13 101 11 [1,2,0,7,0,8,10,5,0,6,9,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step104767 : Forces 13 101 11 [1,2,0,7,0,8,0,5,10,6,9,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step53783 : Forces 13 101 10 [1,2,0,7,0,8,0,5,0,6,9,4] [] Required := by
  refine splitGap ?_ step104763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104764⟩, True.intro⟩, step104765⟩, True.intro⟩, step104766⟩, True.intro⟩, step104767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24037 : Forces 13 101 9 [1,2,0,7,0,8,0,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step53778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53779⟩, True.intro⟩, step53780⟩, True.intro⟩, step53781⟩, True.intro⟩, step53782⟩, True.intro⟩, step53783⟩, True.intro⟩
  decide +kernel

theorem step53784 : Forces 13 101 10 [1,2,0,7,0,0,8,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step53785 : Forces 13 101 10 [1,2,9,7,0,0,8,5,0,6,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step53786 : Forces 13 101 10 [1,2,0,7,9,0,8,5,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step104768 : Forces 13 101 11 [1,2,0,7,0,9,8,5,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step104769 : Forces 13 101 11 [1,2,10,7,0,9,8,5,0,6,0,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step104770 : Forces 13 101 11 [1,2,0,7,10,9,8,5,0,6,0,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step104771 : Forces 13 101 11 [1,2,0,7,0,9,8,5,10,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step170229 : Forces 13 101 12 [1,2,0,7,0,9,8,5,0,6,10,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step170230 : Forces 13 101 12 [1,2,11,7,0,9,8,5,0,6,10,4] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step170231 : Forces 13 101 12 [1,2,0,7,11,9,8,5,0,6,10,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step170232 : Forces 13 101 12 [1,2,0,7,0,9,8,5,11,6,10,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step104772 : Forces 13 101 11 [1,2,0,7,0,9,8,5,0,6,10,4] [] Required := by
  refine splitGap ?_ step170229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170230⟩, True.intro⟩, step170231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53787 : Forces 13 101 10 [1,2,0,7,0,9,8,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step104768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104769⟩, True.intro⟩, step104770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104771⟩, True.intro⟩, step104772⟩, True.intro⟩
  decide +kernel

theorem step53788 : Forces 13 101 10 [1,2,0,7,0,0,8,5,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step53789 : Forces 13 101 10 [1,2,0,7,0,0,8,5,0,6,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step24038 : Forces 13 101 9 [1,2,0,7,0,0,8,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step53784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53785⟩, True.intro⟩, step53786⟩, step53787⟩, True.intro⟩, True.intro⟩, step53788⟩, True.intro⟩, step53789⟩, True.intro⟩
  decide +kernel

theorem step24039 : Forces 13 101 9 [1,2,0,7,0,0,0,5,8,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step53790 : Forces 13 101 10 [1,2,0,7,0,0,0,5,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step53791 : Forces 13 101 10 [1,2,9,7,0,0,0,5,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step104773 : Forces 13 101 11 [1,2,0,7,9,0,0,5,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step104774 : Forces 13 101 11 [1,2,10,7,9,0,0,5,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step170233 : Forces 13 101 12 [1,2,0,7,9,10,0,5,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step170234 : Forces 13 101 12 [1,2,11,7,9,10,0,5,0,6,8,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step170235 : Forces 13 101 12 [1,2,0,7,9,10,11,5,0,6,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step170236 : Forces 13 101 12 [1,2,0,7,9,10,0,5,11,6,8,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step104775 : Forces 13 101 11 [1,2,0,7,9,10,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step170233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170235⟩, True.intro⟩, step170236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170237 : Forces 13 101 12 [1,2,0,7,9,0,10,5,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170238 : Forces 13 101 12 [1,2,11,7,9,0,10,5,0,6,8,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step350812 : Forces 13 101 14 [1,2,0,7,9,11,10,5,0,6,8,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350813 : Forces 13 101 14 [1,2,13,7,9,11,10,5,0,6,8,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step350814 : Forces 13 101 14 [1,2,0,7,9,11,10,5,13,6,8,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step257905 : Forces 13 101 13 [1,2,0,7,9,11,10,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step350812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170239 : Forces 13 101 12 [1,2,0,7,9,11,10,5,0,6,8,4] [] Required := by
  refine advance 10 12 ?_ step257905
  decide +kernel

theorem step170240 : Forces 13 101 12 [1,2,0,7,9,0,10,5,11,6,8,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step104776 : Forces 13 101 11 [1,2,0,7,9,0,10,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step170237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170238⟩, True.intro⟩, True.intro⟩, step170239⟩, True.intro⟩, True.intro⟩, step170240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104777 : Forces 13 101 11 [1,2,0,7,9,0,0,5,10,6,8,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step53792 : Forces 13 101 10 [1,2,0,7,9,0,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step104773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104774⟩, True.intro⟩, True.intro⟩, step104775⟩, step104776⟩, True.intro⟩, step104777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104778 : Forces 13 101 11 [1,2,0,7,0,9,0,5,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104779 : Forces 13 101 11 [1,2,10,7,0,9,0,5,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step170241 : Forces 13 101 12 [1,2,0,7,10,9,0,5,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step170242 : Forces 13 101 12 [1,2,11,7,10,9,0,5,0,6,8,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step350815 : Forces 13 101 14 [1,2,0,7,10,9,11,5,0,6,8,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350816 : Forces 13 101 14 [1,2,13,7,10,9,11,5,0,6,8,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step350817 : Forces 13 101 14 [1,2,0,7,10,9,11,5,13,6,8,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step257906 : Forces 13 101 13 [1,2,0,7,10,9,11,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step350815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170243 : Forces 13 101 12 [1,2,0,7,10,9,11,5,0,6,8,4] [] Required := by
  refine advance 10 12 ?_ step257906
  decide +kernel

theorem step170244 : Forces 13 101 12 [1,2,0,7,10,9,0,5,11,6,8,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step104780 : Forces 13 101 11 [1,2,0,7,10,9,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step170241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170243⟩, True.intro⟩, step170244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170245 : Forces 13 101 12 [1,2,0,7,0,9,10,5,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step170246 : Forces 13 101 12 [1,2,11,7,0,9,10,5,0,6,8,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step170247 : Forces 13 101 12 [1,2,0,7,11,9,10,5,0,6,8,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step170248 : Forces 13 101 12 [1,2,0,7,0,9,10,5,11,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step104781 : Forces 13 101 11 [1,2,0,7,0,9,10,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step170245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170246⟩, True.intro⟩, step170247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104782 : Forces 13 101 11 [1,2,0,7,0,9,0,5,10,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step53793 : Forces 13 101 10 [1,2,0,7,0,9,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step104778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104779⟩, True.intro⟩, step104780⟩, True.intro⟩, step104781⟩, True.intro⟩, step104782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53794 : Forces 13 101 10 [1,2,0,7,0,0,9,5,0,6,8,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step53795 : Forces 13 101 10 [1,2,0,7,0,0,0,5,9,6,8,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step24040 : Forces 13 101 9 [1,2,0,7,0,0,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step53790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53791⟩, True.intro⟩, step53792⟩, step53793⟩, step53794⟩, True.intro⟩, step53795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10927 : Forces 13 101 8 [1,2,0,7,0,0,0,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step24034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24035⟩, True.intro⟩, step24036⟩, step24037⟩, step24038⟩, True.intro⟩, step24039⟩, True.intro⟩, step24040⟩, True.intro⟩
  decide +kernel

theorem step24041 : Forces 13 101 9 [1,2,0,0,7,0,0,5,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step24042 : Forces 13 101 9 [1,2,8,0,7,0,0,5,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c96941544831468a41852082902),(1,p 0x2d6b1e318c),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step24043 : Forces 13 101 9 [1,2,0,8,7,0,0,5,0,6,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c9894154c8314418834618830c2),(334,p 0x64c5a8c98941544831439882c518828c2),(333,p 0x64c5a8c96941544831439882c518828c2),(333,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step53796 : Forces 13 101 10 [1,2,0,0,7,8,0,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step104783 : Forces 13 101 11 [1,2,9,0,7,8,0,5,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step104784 : Forces 13 101 11 [1,2,9,10,7,8,0,5,0,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step104785 : Forces 13 101 11 [1,2,9,0,7,8,10,5,0,6,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step104786 : Forces 13 101 11 [1,2,9,0,7,8,0,5,10,6,0,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step350818 : Forces 13 101 14 [1,2,9,0,7,8,0,5,0,6,10,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step350819 : Forces 13 101 14 [1,2,9,13,7,8,0,5,0,6,10,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step350820 : Forces 13 101 14 [1,2,9,0,7,8,13,5,0,6,10,4] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step350821 : Forces 13 101 14 [1,2,9,0,7,8,0,5,13,6,10,4] [] Required := by
  refine priced 9998 [(714,p 0x992730839468c41862082902),(2143,p 0x839c2108)] ?_
  decide +kernel

theorem step257907 : Forces 13 101 13 [1,2,9,0,7,8,0,5,0,6,10,4] [] Required := by
  refine splitGap ?_ step350818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step350819⟩, True.intro⟩, True.intro⟩, step350820⟩, True.intro⟩, step350821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170249 : Forces 13 101 12 [1,2,9,0,7,8,0,5,0,6,10,4] [] Required := by
  refine advance 0 3 ?_ step257907
  decide +kernel

theorem step104787 : Forces 13 101 11 [1,2,9,0,7,8,0,5,0,6,10,4] [] Required := by
  refine advance 1 3 ?_ step170249
  decide +kernel

theorem step53797 : Forces 13 101 10 [1,2,9,0,7,8,0,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step104783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104784⟩, True.intro⟩, True.intro⟩, step104785⟩, True.intro⟩, step104786⟩, True.intro⟩, step104787⟩, True.intro⟩
  decide +kernel

theorem step53798 : Forces 13 101 10 [1,2,0,9,7,8,0,5,0,6,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step104788 : Forces 13 101 11 [1,2,0,0,7,8,9,5,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step104789 : Forces 13 101 11 [1,2,10,0,7,8,9,5,0,6,0,4] [] Required := by
  refine priced 10001 [(769,p 0x64c5a8b94940a49c68a41852082902),(1539,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step104790 : Forces 13 101 11 [1,2,0,10,7,8,9,5,0,6,0,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step104791 : Forces 13 101 11 [1,2,0,0,7,8,9,5,10,6,0,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step104792 : Forces 13 101 11 [1,2,0,0,7,8,9,5,0,6,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step53799 : Forces 13 101 10 [1,2,0,0,7,8,9,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step104788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104789⟩, step104790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104791⟩, True.intro⟩, step104792⟩, True.intro⟩
  decide +kernel

theorem step53800 : Forces 13 101 10 [1,2,0,0,7,8,0,5,9,6,0,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step53801 : Forces 13 101 10 [1,2,0,0,7,8,0,5,0,6,9,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step24044 : Forces 13 101 9 [1,2,0,0,7,8,0,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step53796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53797⟩, step53798⟩, True.intro⟩, True.intro⟩, step53799⟩, True.intro⟩, step53800⟩, True.intro⟩, step53801⟩, True.intro⟩
  decide +kernel

theorem step53802 : Forces 13 101 10 [1,2,0,0,7,0,8,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step53803 : Forces 13 101 10 [1,2,9,0,7,0,8,5,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831468a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53804 : Forces 13 101 10 [1,2,0,9,7,0,8,5,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step104793 : Forces 13 101 11 [1,2,0,0,7,9,8,5,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step104794 : Forces 13 101 11 [1,2,10,0,7,9,8,5,0,6,0,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step104795 : Forces 13 101 11 [1,2,0,10,7,9,8,5,0,6,0,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step104796 : Forces 13 101 11 [1,2,0,0,7,9,8,5,10,6,0,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step104797 : Forces 13 101 11 [1,2,0,0,7,9,8,5,0,6,10,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step53805 : Forces 13 101 10 [1,2,0,0,7,9,8,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step104793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104794⟩, step104795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104796⟩, True.intro⟩, step104797⟩, True.intro⟩
  decide +kernel

theorem step53806 : Forces 13 101 10 [1,2,0,0,7,0,8,5,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step53807 : Forces 13 101 10 [1,2,0,0,7,0,8,5,0,6,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step24045 : Forces 13 101 9 [1,2,0,0,7,0,8,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step53802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53803⟩, step53804⟩, True.intro⟩, step53805⟩, True.intro⟩, True.intro⟩, step53806⟩, True.intro⟩, step53807⟩, True.intro⟩
  decide +kernel

theorem step24046 : Forces 13 101 9 [1,2,0,0,7,0,0,5,8,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step53808 : Forces 13 101 10 [1,2,0,0,7,0,0,5,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step53809 : Forces 13 101 10 [1,2,9,0,7,0,0,5,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step104798 : Forces 13 101 11 [1,2,0,9,7,0,0,5,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step104799 : Forces 13 101 11 [1,2,10,9,7,0,0,5,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step170250 : Forces 13 101 12 [1,2,0,9,7,10,0,5,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step170251 : Forces 13 101 12 [1,2,11,9,7,10,0,5,0,6,8,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step170252 : Forces 13 101 12 [1,2,0,9,7,10,11,5,0,6,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step170253 : Forces 13 101 12 [1,2,0,9,7,10,0,5,11,6,8,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step104800 : Forces 13 101 11 [1,2,0,9,7,10,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step170250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170252⟩, True.intro⟩, step170253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170254 : Forces 13 101 12 [1,2,0,9,7,0,10,5,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170255 : Forces 13 101 12 [1,2,11,9,7,0,10,5,0,6,8,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step170256 : Forces 13 101 12 [1,2,0,9,7,11,10,5,0,6,8,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step170257 : Forces 13 101 12 [1,2,0,9,7,0,10,5,11,6,8,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step104801 : Forces 13 101 11 [1,2,0,9,7,0,10,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step170254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170255⟩, True.intro⟩, True.intro⟩, step170256⟩, True.intro⟩, True.intro⟩, step170257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104802 : Forces 13 101 11 [1,2,0,9,7,0,0,5,10,6,8,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step53810 : Forces 13 101 10 [1,2,0,9,7,0,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step104798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104799⟩, True.intro⟩, True.intro⟩, step104800⟩, step104801⟩, True.intro⟩, step104802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104803 : Forces 13 101 11 [1,2,0,0,7,9,0,5,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step104804 : Forces 13 101 11 [1,2,10,0,7,9,0,5,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step170258 : Forces 13 101 12 [1,2,0,10,7,9,0,5,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step170259 : Forces 13 101 12 [1,2,11,10,7,9,0,5,0,6,8,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step170260 : Forces 13 101 12 [1,2,0,10,7,9,11,5,0,6,8,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step170261 : Forces 13 101 12 [1,2,0,10,7,9,0,5,11,6,8,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step104805 : Forces 13 101 11 [1,2,0,10,7,9,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step170258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170260⟩, True.intro⟩, step170261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170262 : Forces 13 101 12 [1,2,0,0,7,9,10,5,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step170263 : Forces 13 101 12 [1,2,11,0,7,9,10,5,0,6,8,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step170264 : Forces 13 101 12 [1,2,0,11,7,9,10,5,0,6,8,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step170265 : Forces 13 101 12 [1,2,0,0,7,9,10,5,11,6,8,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step104806 : Forces 13 101 11 [1,2,0,0,7,9,10,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step170262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170263⟩, step170264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104807 : Forces 13 101 11 [1,2,0,0,7,9,0,5,10,6,8,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step53811 : Forces 13 101 10 [1,2,0,0,7,9,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step104803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104804⟩, step104805⟩, True.intro⟩, True.intro⟩, step104806⟩, True.intro⟩, step104807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53812 : Forces 13 101 10 [1,2,0,0,7,0,9,5,0,6,8,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step53813 : Forces 13 101 10 [1,2,0,0,7,0,0,5,9,6,8,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step24047 : Forces 13 101 9 [1,2,0,0,7,0,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step53808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53809⟩, step53810⟩, True.intro⟩, step53811⟩, step53812⟩, True.intro⟩, step53813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10928 : Forces 13 101 8 [1,2,0,0,7,0,0,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step24041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24042⟩, step24043⟩, True.intro⟩, step24044⟩, step24045⟩, True.intro⟩, step24046⟩, True.intro⟩, step24047⟩, True.intro⟩
  decide +kernel

theorem step24048 : Forces 13 101 9 [1,2,0,0,0,7,0,5,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24049 : Forces 13 101 9 [1,2,8,0,0,7,0,5,0,6,0,4] [] Required := by
  refine priced 10000 [(381,p 0x64c5a8c98941524e62268c41862083102),(762,p 0x64c5a8a94941120e61e58841842082102),(190,p 0x64c5a8a94941120e61a58841842082102),(667,p 0x64c5a8a9294111ce61a2108),(476,p 0xb5ac294a)] ?_
  decide +kernel

theorem step53814 : Forces 13 101 10 [1,2,0,8,0,7,0,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step53815 : Forces 13 101 10 [1,2,9,8,0,7,0,5,0,6,0,4] [] Required := by
  refine priced 9999 [(526,p 0x3262d464c4a0a9473111ca40c51862883142),(527,p 0x64c5a8a94941320e61a2948),(526,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step53816 : Forces 13 101 10 [1,2,0,8,9,7,0,5,0,6,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step104808 : Forces 13 101 11 [1,2,0,8,0,7,9,5,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step104809 : Forces 13 101 11 [1,2,10,8,0,7,9,5,0,6,0,4] [] Required := by
  refine collision 0 4 5 8 21 ?_
  decide +kernel

theorem step104810 : Forces 13 101 11 [1,2,0,8,10,7,9,5,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step104811 : Forces 13 101 11 [1,2,0,8,0,7,9,5,10,6,0,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step104812 : Forces 13 101 11 [1,2,0,8,0,7,9,5,0,6,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step53817 : Forces 13 101 10 [1,2,0,8,0,7,9,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step104808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104809⟩, True.intro⟩, step104810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104811⟩, True.intro⟩, step104812⟩, True.intro⟩
  decide +kernel

theorem step53818 : Forces 13 101 10 [1,2,0,8,0,7,0,5,9,6,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step104813 : Forces 13 101 11 [1,2,0,8,0,7,0,5,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104814 : Forces 13 101 11 [1,2,10,8,0,7,0,5,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104815 : Forces 13 101 11 [1,2,0,8,10,7,0,5,0,6,9,4] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step104816 : Forces 13 101 11 [1,2,0,8,0,7,10,5,0,6,9,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step104817 : Forces 13 101 11 [1,2,0,8,0,7,0,5,10,6,9,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step53819 : Forces 13 101 10 [1,2,0,8,0,7,0,5,0,6,9,4] [] Required := by
  refine splitGap ?_ step104813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104814⟩, True.intro⟩, step104815⟩, True.intro⟩, step104816⟩, True.intro⟩, step104817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24050 : Forces 13 101 9 [1,2,0,8,0,7,0,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step53814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53815⟩, True.intro⟩, step53816⟩, True.intro⟩, step53817⟩, True.intro⟩, step53818⟩, True.intro⟩, step53819⟩, True.intro⟩
  decide +kernel

theorem step53820 : Forces 13 101 10 [1,2,0,0,8,7,0,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step104818 : Forces 13 101 11 [1,2,9,0,8,7,0,5,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step104819 : Forces 13 101 11 [1,2,9,10,8,7,0,5,0,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step104820 : Forces 13 101 11 [1,2,9,0,8,7,10,5,0,6,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step104821 : Forces 13 101 11 [1,2,9,0,8,7,0,5,10,6,0,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step350822 : Forces 13 101 14 [1,2,9,0,8,7,0,5,0,6,10,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step350823 : Forces 13 101 14 [1,2,9,13,8,7,0,5,0,6,10,4] [] Required := by
  refine priced 8 [(1,p 0x1729282241cc),(1,p 0x1525282241cc)] ?_
  decide +kernel

theorem step350824 : Forces 13 101 14 [1,2,9,0,8,7,13,5,0,6,10,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step350825 : Forces 13 101 14 [1,2,9,0,8,7,0,5,13,6,10,4] [] Required := by
  refine priced 9998 [(714,p 0x992730839468c41862082902),(2143,p 0x839c2108)] ?_
  decide +kernel

theorem step257908 : Forces 13 101 13 [1,2,9,0,8,7,0,5,0,6,10,4] [] Required := by
  refine splitGap ?_ step350822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step350823⟩, True.intro⟩, True.intro⟩, step350824⟩, True.intro⟩, step350825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170266 : Forces 13 101 12 [1,2,9,0,8,7,0,5,0,6,10,4] [] Required := by
  refine advance 0 3 ?_ step257908
  decide +kernel

theorem step104822 : Forces 13 101 11 [1,2,9,0,8,7,0,5,0,6,10,4] [] Required := by
  refine advance 1 3 ?_ step170266
  decide +kernel

theorem step53821 : Forces 13 101 10 [1,2,9,0,8,7,0,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step104818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104819⟩, True.intro⟩, True.intro⟩, step104820⟩, True.intro⟩, step104821⟩, True.intro⟩, step104822⟩, True.intro⟩
  decide +kernel

theorem step53822 : Forces 13 101 10 [1,2,0,9,8,7,0,5,0,6,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step53823 : Forces 13 101 10 [1,2,0,0,8,7,9,5,0,6,0,4] [] Required := by
  refine priced 10006 [(556,p 0x19316a326250292714931134618830c2),(1111,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step53824 : Forces 13 101 10 [1,2,0,0,8,7,0,5,9,6,0,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step53825 : Forces 13 101 10 [1,2,0,0,8,7,0,5,0,6,9,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step24051 : Forces 13 101 9 [1,2,0,0,8,7,0,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step53820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53821⟩, step53822⟩, True.intro⟩, True.intro⟩, step53823⟩, True.intro⟩, step53824⟩, True.intro⟩, step53825⟩, True.intro⟩
  decide +kernel

theorem step53826 : Forces 13 101 10 [1,2,0,0,0,7,8,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step53827 : Forces 13 101 10 [1,2,9,0,0,7,8,5,0,6,0,4] [] Required := by
  refine priced 10001 [(1667,p 0x19316a2a525025271e58841842082102),(833,p 0xc98b51325281a2908)] ?_
  decide +kernel

theorem step104823 : Forces 13 101 11 [1,2,0,9,0,7,8,5,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step104824 : Forces 13 101 11 [1,2,10,9,0,7,8,5,0,6,0,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step104825 : Forces 13 101 11 [1,2,0,9,10,7,8,5,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step104826 : Forces 13 101 11 [1,2,0,9,0,7,8,5,10,6,0,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step104827 : Forces 13 101 11 [1,2,0,9,0,7,8,5,0,6,10,4] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step53828 : Forces 13 101 10 [1,2,0,9,0,7,8,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step104823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104824⟩, True.intro⟩, step104825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104826⟩, True.intro⟩, step104827⟩, True.intro⟩
  decide +kernel

theorem step53829 : Forces 13 101 10 [1,2,0,0,9,7,8,5,0,6,0,4] [] Required := by
  refine priced 10006 [(556,p 0x19316a326250292714931134618830c2),(1111,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step53830 : Forces 13 101 10 [1,2,0,0,0,7,8,5,9,6,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step53831 : Forces 13 101 10 [1,2,0,0,0,7,8,5,0,6,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step24052 : Forces 13 101 9 [1,2,0,0,0,7,8,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step53826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53827⟩, step53828⟩, step53829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53830⟩, True.intro⟩, step53831⟩, True.intro⟩
  decide +kernel

theorem step24053 : Forces 13 101 9 [1,2,0,0,0,7,0,5,8,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step53832 : Forces 13 101 10 [1,2,0,0,0,7,0,5,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step53833 : Forces 13 101 10 [1,2,9,0,0,7,0,5,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step104828 : Forces 13 101 11 [1,2,0,9,0,7,0,5,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104829 : Forces 13 101 11 [1,2,10,9,0,7,0,5,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step170267 : Forces 13 101 12 [1,2,0,9,10,7,0,5,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step170268 : Forces 13 101 12 [1,2,11,9,10,7,0,5,0,6,8,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step170269 : Forces 13 101 12 [1,2,0,9,10,7,11,5,0,6,8,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step170270 : Forces 13 101 12 [1,2,0,9,10,7,0,5,11,6,8,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step104830 : Forces 13 101 11 [1,2,0,9,10,7,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step170267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170269⟩, True.intro⟩, step170270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170271 : Forces 13 101 12 [1,2,0,9,0,7,10,5,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step170272 : Forces 13 101 12 [1,2,11,9,0,7,10,5,0,6,8,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step170273 : Forces 13 101 12 [1,2,0,9,11,7,10,5,0,6,8,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step170274 : Forces 13 101 12 [1,2,0,9,0,7,10,5,11,6,8,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step104831 : Forces 13 101 11 [1,2,0,9,0,7,10,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step170271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170272⟩, True.intro⟩, step170273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104832 : Forces 13 101 11 [1,2,0,9,0,7,0,5,10,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step53834 : Forces 13 101 10 [1,2,0,9,0,7,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step104828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104829⟩, True.intro⟩, step104830⟩, True.intro⟩, step104831⟩, True.intro⟩, step104832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104833 : Forces 13 101 11 [1,2,0,0,9,7,0,5,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step104834 : Forces 13 101 11 [1,2,10,0,9,7,0,5,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step170275 : Forces 13 101 12 [1,2,0,10,9,7,0,5,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step170276 : Forces 13 101 12 [1,2,11,10,9,7,0,5,0,6,8,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step170277 : Forces 13 101 12 [1,2,0,10,9,7,11,5,0,6,8,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step170278 : Forces 13 101 12 [1,2,0,10,9,7,0,5,11,6,8,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step104835 : Forces 13 101 11 [1,2,0,10,9,7,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step170275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170277⟩, True.intro⟩, step170278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170279 : Forces 13 101 12 [1,2,0,0,9,7,10,5,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step170280 : Forces 13 101 12 [1,2,11,0,9,7,10,5,0,6,8,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step350826 : Forces 13 101 14 [1,2,0,11,9,7,10,5,0,6,8,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350827 : Forces 13 101 14 [1,2,13,11,9,7,10,5,0,6,8,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step350828 : Forces 13 101 14 [1,2,0,11,9,7,10,5,13,6,8,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step257909 : Forces 13 101 13 [1,2,0,11,9,7,10,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step350826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170281 : Forces 13 101 12 [1,2,0,11,9,7,10,5,0,6,8,4] [] Required := by
  refine advance 10 12 ?_ step257909
  decide +kernel

theorem step170282 : Forces 13 101 12 [1,2,0,0,9,7,10,5,11,6,8,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step104836 : Forces 13 101 11 [1,2,0,0,9,7,10,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step170279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170280⟩, step170281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104837 : Forces 13 101 11 [1,2,0,0,9,7,0,5,10,6,8,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step53835 : Forces 13 101 10 [1,2,0,0,9,7,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step104833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104834⟩, step104835⟩, True.intro⟩, True.intro⟩, step104836⟩, True.intro⟩, step104837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53836 : Forces 13 101 10 [1,2,0,0,0,7,9,5,0,6,8,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step53837 : Forces 13 101 10 [1,2,0,0,0,7,0,5,9,6,8,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step24054 : Forces 13 101 9 [1,2,0,0,0,7,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step53832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53833⟩, step53834⟩, step53835⟩, True.intro⟩, step53836⟩, True.intro⟩, step53837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10929 : Forces 13 101 8 [1,2,0,0,0,7,0,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step24048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24049⟩, step24050⟩, step24051⟩, True.intro⟩, step24052⟩, True.intro⟩, step24053⟩, True.intro⟩, step24054⟩, True.intro⟩
  decide +kernel

end Pure13L101
