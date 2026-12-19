import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33375 : Forces 13 101 9 [1,3,0,6,0,7,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step33376 : Forces 13 101 9 [1,3,8,6,0,7,0,0,0,5,0,2] [] Required := by
  refine priced 16 [(3,p 0xc98b51555120e61a3148),(1,p 0xc98b51544f1ce61a3148)] ?_
  decide +kernel

theorem step71669 : Forces 13 101 10 [1,3,0,6,8,7,0,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step71670 : Forces 13 101 10 [1,3,9,6,8,7,0,0,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step130016 : Forces 13 101 11 [1,3,0,6,8,7,9,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step130017 : Forces 13 101 11 [1,3,10,6,8,7,9,0,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step205141 : Forces 13 101 12 [1,3,0,6,8,7,9,10,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205142 : Forces 13 101 12 [1,3,11,6,8,7,9,10,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step205143 : Forces 13 101 12 [1,3,0,6,8,7,9,10,11,5,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step205144 : Forces 13 101 12 [1,3,0,6,8,7,9,10,0,5,11,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step130018 : Forces 13 101 11 [1,3,0,6,8,7,9,10,0,5,0,2] [] Required := by
  refine splitGap ?_ step205141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205143⟩, True.intro⟩, step205144⟩, True.intro⟩
  decide +kernel

theorem step130019 : Forces 13 101 11 [1,3,0,6,8,7,9,0,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step130020 : Forces 13 101 11 [1,3,0,6,8,7,9,0,0,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step71671 : Forces 13 101 10 [1,3,0,6,8,7,9,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130018⟩, step130019⟩, True.intro⟩, step130020⟩, True.intro⟩
  decide +kernel

theorem step130021 : Forces 13 101 11 [1,3,0,6,8,7,0,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130022 : Forces 13 101 11 [1,3,10,6,8,7,0,9,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step205145 : Forces 13 101 12 [1,3,0,6,8,7,10,9,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205146 : Forces 13 101 12 [1,3,11,6,8,7,10,9,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step205147 : Forces 13 101 12 [1,3,0,6,8,7,10,9,11,5,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step296290 : Forces 13 101 13 [1,3,0,6,8,7,10,9,0,5,11,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step296291 : Forces 13 101 13 [1,3,12,6,8,7,10,9,0,5,11,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step296292 : Forces 13 101 13 [1,3,0,6,8,7,10,9,12,5,11,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step205148 : Forces 13 101 12 [1,3,0,6,8,7,10,9,0,5,11,2] [] Required := by
  refine splitGap ?_ step296290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130023 : Forces 13 101 11 [1,3,0,6,8,7,10,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step205145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205147⟩, True.intro⟩, step205148⟩, True.intro⟩
  decide +kernel

theorem step130024 : Forces 13 101 11 [1,3,0,6,8,7,0,9,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step130025 : Forces 13 101 11 [1,3,0,6,8,7,0,9,0,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step71672 : Forces 13 101 10 [1,3,0,6,8,7,0,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130023⟩, True.intro⟩, step130024⟩, True.intro⟩, step130025⟩, True.intro⟩
  decide +kernel

theorem step71673 : Forces 13 101 10 [1,3,0,6,8,7,0,0,9,5,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step71674 : Forces 13 101 10 [1,3,0,6,8,7,0,0,0,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step33377 : Forces 13 101 9 [1,3,0,6,8,7,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71671⟩, step71672⟩, step71673⟩, True.intro⟩, step71674⟩, True.intro⟩
  decide +kernel

theorem step71675 : Forces 13 101 10 [1,3,0,6,0,7,8,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step71676 : Forces 13 101 10 [1,3,9,6,0,7,8,0,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step71677 : Forces 13 101 10 [1,3,0,6,9,7,8,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step130026 : Forces 13 101 11 [1,3,0,6,0,7,8,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130027 : Forces 13 101 11 [1,3,10,6,0,7,8,9,0,5,0,2] [] Required := by
  refine priced 10000 [(357,p 0x19316a32625029271493111ca40c51862883142),(714,p 0x19316a2a525025271a2948),(1072,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step130028 : Forces 13 101 11 [1,3,0,6,10,7,8,9,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step130029 : Forces 13 101 11 [1,3,0,6,0,7,8,9,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step130030 : Forces 13 101 11 [1,3,0,6,0,7,8,9,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step71678 : Forces 13 101 10 [1,3,0,6,0,7,8,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130027⟩, True.intro⟩, step130028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130029⟩, True.intro⟩, step130030⟩, True.intro⟩
  decide +kernel

theorem step71679 : Forces 13 101 10 [1,3,0,6,0,7,8,0,9,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step130031 : Forces 13 101 11 [1,3,0,6,0,7,8,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step130032 : Forces 13 101 11 [1,3,10,6,0,7,8,0,0,5,9,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step130033 : Forces 13 101 11 [1,3,0,6,10,7,8,0,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step296293 : Forces 13 101 13 [1,3,0,6,0,7,8,10,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296294 : Forces 13 101 13 [1,3,12,6,0,7,8,10,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step296295 : Forces 13 101 13 [1,3,0,6,12,7,8,10,0,5,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step296296 : Forces 13 101 13 [1,3,0,6,0,7,8,10,12,5,9,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step205149 : Forces 13 101 12 [1,3,0,6,0,7,8,10,0,5,9,2] [] Required := by
  refine splitGap ?_ step296293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296294⟩, True.intro⟩, step296295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130034 : Forces 13 101 11 [1,3,0,6,0,7,8,10,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205149
  decide +kernel

theorem step130035 : Forces 13 101 11 [1,3,0,6,0,7,8,0,10,5,9,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step71680 : Forces 13 101 10 [1,3,0,6,0,7,8,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step130031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130032⟩, True.intro⟩, step130033⟩, True.intro⟩, True.intro⟩, step130034⟩, step130035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33378 : Forces 13 101 9 [1,3,0,6,0,7,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71676⟩, True.intro⟩, step71677⟩, True.intro⟩, True.intro⟩, step71678⟩, step71679⟩, True.intro⟩, step71680⟩, True.intro⟩
  decide +kernel

theorem step71681 : Forces 13 101 10 [1,3,0,6,0,7,0,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71682 : Forces 13 101 10 [1,3,9,6,0,7,0,8,0,5,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step130036 : Forces 13 101 11 [1,3,0,6,9,7,0,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130037 : Forces 13 101 11 [1,3,10,6,9,7,0,8,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step205150 : Forces 13 101 12 [1,3,0,6,9,7,10,8,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205151 : Forces 13 101 12 [1,3,11,6,9,7,10,8,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step205152 : Forces 13 101 12 [1,3,0,6,9,7,10,8,11,5,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step205153 : Forces 13 101 12 [1,3,0,6,9,7,10,8,0,5,11,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step130038 : Forces 13 101 11 [1,3,0,6,9,7,10,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step205150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205152⟩, True.intro⟩, step205153⟩, True.intro⟩
  decide +kernel

theorem step130039 : Forces 13 101 11 [1,3,0,6,9,7,0,8,10,5,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step130040 : Forces 13 101 11 [1,3,0,6,9,7,0,8,0,5,10,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step71683 : Forces 13 101 10 [1,3,0,6,9,7,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130038⟩, True.intro⟩, step130039⟩, True.intro⟩, step130040⟩, True.intro⟩
  decide +kernel

theorem step130041 : Forces 13 101 11 [1,3,0,6,0,7,9,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130042 : Forces 13 101 11 [1,3,10,6,0,7,9,8,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step130043 : Forces 13 101 11 [1,3,0,6,10,7,9,8,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step130044 : Forces 13 101 11 [1,3,0,6,0,7,9,8,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step130045 : Forces 13 101 11 [1,3,0,6,0,7,9,8,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step71684 : Forces 13 101 10 [1,3,0,6,0,7,9,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130042⟩, True.intro⟩, step130043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130044⟩, True.intro⟩, step130045⟩, True.intro⟩
  decide +kernel

theorem step130046 : Forces 13 101 11 [1,3,0,6,0,7,0,8,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step130047 : Forces 13 101 11 [1,3,10,6,0,7,0,8,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step130048 : Forces 13 101 11 [1,3,0,6,10,7,0,8,9,5,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step130049 : Forces 13 101 11 [1,3,0,6,0,7,10,8,9,5,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step130050 : Forces 13 101 11 [1,3,0,6,0,7,0,8,9,5,10,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step71685 : Forces 13 101 10 [1,3,0,6,0,7,0,8,9,5,0,2] [] Required := by
  refine splitGap ?_ step130046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130047⟩, True.intro⟩, step130048⟩, True.intro⟩, step130049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130050⟩, True.intro⟩
  decide +kernel

theorem step130051 : Forces 13 101 11 [1,3,0,6,0,7,0,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step130052 : Forces 13 101 11 [1,3,10,6,0,7,0,8,0,5,9,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step130053 : Forces 13 101 11 [1,3,0,6,10,7,0,8,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step296297 : Forces 13 101 13 [1,3,0,6,0,7,10,8,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296298 : Forces 13 101 13 [1,3,12,6,0,7,10,8,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step296299 : Forces 13 101 13 [1,3,0,6,12,7,10,8,0,5,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step296300 : Forces 13 101 13 [1,3,0,6,0,7,10,8,12,5,9,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step205154 : Forces 13 101 12 [1,3,0,6,0,7,10,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step296297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296298⟩, True.intro⟩, step296299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130054 : Forces 13 101 11 [1,3,0,6,0,7,10,8,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205154
  decide +kernel

theorem step130055 : Forces 13 101 11 [1,3,0,6,0,7,0,8,10,5,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step71686 : Forces 13 101 10 [1,3,0,6,0,7,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step130051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130052⟩, True.intro⟩, step130053⟩, True.intro⟩, step130054⟩, True.intro⟩, step130055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33379 : Forces 13 101 9 [1,3,0,6,0,7,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step71681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71682⟩, True.intro⟩, step71683⟩, True.intro⟩, step71684⟩, True.intro⟩, step71685⟩, True.intro⟩, step71686⟩, True.intro⟩
  decide +kernel

theorem step71687 : Forces 13 101 10 [1,3,0,6,0,7,0,0,8,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71688 : Forces 13 101 10 [1,3,9,6,0,7,0,0,8,5,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step130056 : Forces 13 101 11 [1,3,0,6,9,7,0,0,8,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step130057 : Forces 13 101 11 [1,3,10,6,9,7,0,0,8,5,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step205155 : Forces 13 101 12 [1,3,0,6,9,7,10,0,8,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205156 : Forces 13 101 12 [1,3,11,6,9,7,10,0,8,5,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step205157 : Forces 13 101 12 [1,3,0,6,9,7,10,11,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step205158 : Forces 13 101 12 [1,3,0,6,9,7,10,0,8,5,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step130058 : Forces 13 101 11 [1,3,0,6,9,7,10,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step205155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205157⟩, True.intro⟩, True.intro⟩, step205158⟩, True.intro⟩
  decide +kernel

theorem step205159 : Forces 13 101 12 [1,3,0,6,9,7,0,10,8,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839439c82c518828c2),(1,p 0x64c5a862d24c839839ca24418820c2),(1,p 0x19316a2239cc1c318818c2)] ?_
  decide +kernel

theorem step205160 : Forces 13 101 12 [1,3,11,6,9,7,0,10,8,5,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step205161 : Forces 13 101 12 [1,3,0,6,9,7,11,10,8,5,0,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step205162 : Forces 13 101 12 [1,3,0,6,9,7,0,10,8,5,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step130059 : Forces 13 101 11 [1,3,0,6,9,7,0,10,8,5,0,2] [] Required := by
  refine splitGap ?_ step205159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205162⟩, True.intro⟩
  decide +kernel

theorem step130060 : Forces 13 101 11 [1,3,0,6,9,7,0,0,8,5,10,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step71689 : Forces 13 101 10 [1,3,0,6,9,7,0,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step130056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130058⟩, step130059⟩, True.intro⟩, True.intro⟩, step130060⟩, True.intro⟩
  decide +kernel

theorem step71690 : Forces 13 101 10 [1,3,0,6,0,7,9,0,8,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step71691 : Forces 13 101 10 [1,3,0,6,0,7,0,9,8,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41524e622394834518828c2),(1,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step130061 : Forces 13 101 11 [1,3,0,6,0,7,0,0,8,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step130062 : Forces 13 101 11 [1,3,10,6,0,7,0,0,8,5,9,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step130063 : Forces 13 101 11 [1,3,0,6,10,7,0,0,8,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step296301 : Forces 13 101 13 [1,3,0,6,0,7,10,0,8,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step296302 : Forces 13 101 13 [1,3,12,6,0,7,10,0,8,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step437291 : Forces 13 101 16 [1,3,0,6,12,7,10,0,8,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step437292 : Forces 13 101 16 [1,3,15,6,12,7,10,0,8,5,9,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step437293 : Forces 13 101 16 [1,3,0,6,12,7,10,15,8,5,9,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step416351 : Forces 13 101 15 [1,3,0,6,12,7,10,0,8,5,9,2] [] Required := by
  refine splitGap ?_ step437291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373557 : Forces 13 101 14 [1,3,0,6,12,7,10,0,8,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416351
  decide +kernel

theorem step296303 : Forces 13 101 13 [1,3,0,6,12,7,10,0,8,5,9,2] [] Required := by
  refine advance 8 10 ?_ step373557
  decide +kernel

theorem step296304 : Forces 13 101 13 [1,3,0,6,0,7,10,12,8,5,9,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step205163 : Forces 13 101 12 [1,3,0,6,0,7,10,0,8,5,9,2] [] Required := by
  refine splitGap ?_ step296301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296302⟩, True.intro⟩, step296303⟩, True.intro⟩, True.intro⟩, step296304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130064 : Forces 13 101 11 [1,3,0,6,0,7,10,0,8,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205163
  decide +kernel

theorem step130065 : Forces 13 101 11 [1,3,0,6,0,7,0,10,8,5,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step71692 : Forces 13 101 10 [1,3,0,6,0,7,0,0,8,5,9,2] [] Required := by
  refine splitGap ?_ step130061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130062⟩, True.intro⟩, step130063⟩, True.intro⟩, step130064⟩, step130065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33380 : Forces 13 101 9 [1,3,0,6,0,7,0,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step71687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71688⟩, True.intro⟩, step71689⟩, True.intro⟩, step71690⟩, step71691⟩, True.intro⟩, True.intro⟩, step71692⟩, True.intro⟩
  decide +kernel

theorem step71693 : Forces 13 101 10 [1,3,0,6,0,7,0,0,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71694 : Forces 13 101 10 [1,3,9,6,0,7,0,0,0,5,8,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step71695 : Forces 13 101 10 [1,3,0,6,9,7,0,0,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step205164 : Forces 13 101 12 [1,3,0,6,0,7,9,0,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step205165 : Forces 13 101 12 [1,3,11,6,0,7,9,0,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296305 : Forces 13 101 13 [1,3,0,6,11,7,9,0,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step296306 : Forces 13 101 13 [1,3,12,6,11,7,9,0,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416352 : Forces 13 101 15 [1,3,0,6,11,7,9,12,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416353 : Forces 13 101 15 [1,3,14,6,11,7,9,12,0,5,8,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step416354 : Forces 13 101 15 [1,3,0,6,11,7,9,12,14,5,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step373558 : Forces 13 101 14 [1,3,0,6,11,7,9,12,0,5,8,2] [] Required := by
  refine splitGap ?_ step416352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296307 : Forces 13 101 13 [1,3,0,6,11,7,9,12,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373558
  decide +kernel

theorem step296308 : Forces 13 101 13 [1,3,0,6,11,7,9,0,12,5,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step205166 : Forces 13 101 12 [1,3,0,6,11,7,9,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step296305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296307⟩, step296308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296309 : Forces 13 101 13 [1,3,0,6,0,7,9,11,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296310 : Forces 13 101 13 [1,3,12,6,0,7,9,11,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416355 : Forces 13 101 15 [1,3,0,6,12,7,9,11,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416356 : Forces 13 101 15 [1,3,14,6,12,7,9,11,0,5,8,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step416357 : Forces 13 101 15 [1,3,0,6,12,7,9,11,14,5,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step373559 : Forces 13 101 14 [1,3,0,6,12,7,9,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step416355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296311 : Forces 13 101 13 [1,3,0,6,12,7,9,11,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373559
  decide +kernel

theorem step296312 : Forces 13 101 13 [1,3,0,6,0,7,9,11,12,5,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step205167 : Forces 13 101 12 [1,3,0,6,0,7,9,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step296309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296310⟩, True.intro⟩, step296311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205168 : Forces 13 101 12 [1,3,0,6,0,7,9,0,11,5,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step130066 : Forces 13 101 11 [1,3,0,6,0,7,9,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step205164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205165⟩, True.intro⟩, step205166⟩, True.intro⟩, True.intro⟩, step205167⟩, step205168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71696 : Forces 13 101 10 [1,3,0,6,0,7,9,0,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step130066
  decide +kernel

theorem step205169 : Forces 13 101 12 [1,3,0,6,0,7,0,9,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step205170 : Forces 13 101 12 [1,3,11,6,0,7,0,9,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296313 : Forces 13 101 13 [1,3,0,6,11,7,0,9,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296314 : Forces 13 101 13 [1,3,12,6,11,7,0,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416358 : Forces 13 101 15 [1,3,0,6,11,7,12,9,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416359 : Forces 13 101 15 [1,3,14,6,11,7,12,9,0,5,8,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step416360 : Forces 13 101 15 [1,3,0,6,11,7,12,9,14,5,8,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step373560 : Forces 13 101 14 [1,3,0,6,11,7,12,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step416358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296315 : Forces 13 101 13 [1,3,0,6,11,7,12,9,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373560
  decide +kernel

theorem step296316 : Forces 13 101 13 [1,3,0,6,11,7,0,9,12,5,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step205171 : Forces 13 101 12 [1,3,0,6,11,7,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step296313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296315⟩, True.intro⟩, step296316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296317 : Forces 13 101 13 [1,3,0,6,0,7,11,9,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296318 : Forces 13 101 13 [1,3,12,6,0,7,11,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step296319 : Forces 13 101 13 [1,3,0,6,12,7,11,9,0,5,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step296320 : Forces 13 101 13 [1,3,0,6,0,7,11,9,12,5,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step205172 : Forces 13 101 12 [1,3,0,6,0,7,11,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step296317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296318⟩, True.intro⟩, step296319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296321 : Forces 13 101 13 [1,3,0,6,0,7,0,9,11,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step296322 : Forces 13 101 13 [1,3,12,6,0,7,0,9,11,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step296323 : Forces 13 101 13 [1,3,0,6,12,7,0,9,11,5,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step296324 : Forces 13 101 13 [1,3,0,6,0,7,12,9,11,5,8,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step205173 : Forces 13 101 12 [1,3,0,6,0,7,0,9,11,5,8,2] [] Required := by
  refine splitGap ?_ step296321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296322⟩, True.intro⟩, step296323⟩, True.intro⟩, step296324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130067 : Forces 13 101 11 [1,3,0,6,0,7,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step205169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205170⟩, True.intro⟩, step205171⟩, True.intro⟩, step205172⟩, True.intro⟩, step205173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71697 : Forces 13 101 10 [1,3,0,6,0,7,0,9,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step130067
  decide +kernel

theorem step71698 : Forces 13 101 10 [1,3,0,6,0,7,0,0,9,5,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x55120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step33381 : Forces 13 101 9 [1,3,0,6,0,7,0,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step71693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71694⟩, True.intro⟩, step71695⟩, True.intro⟩, step71696⟩, step71697⟩, step71698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14710 : Forces 13 101 8 [1,3,0,6,0,7,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step33375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33376⟩, True.intro⟩, step33377⟩, True.intro⟩, step33378⟩, step33379⟩, step33380⟩, True.intro⟩, step33381⟩, True.intro⟩
  decide +kernel

end Pure13L101
